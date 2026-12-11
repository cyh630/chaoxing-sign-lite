# -*- coding: utf-8 -*-
"""
轻签 · 超星学习通自动签到（课程活动 + 环信群聊 双通道）
- 课程：v2 activelist 检测，自动提交 普通 / 二维码；签到码/手势/位置/拍照默认跳过
- 群聊：环信漫游消息解析签到卡片，无课程群直连 /sign/stuSignajax
- 二维码：enc 来自 enc.txt，或扫描 qr/ 目录下的二维码图片自动解码（带缓存）
- 防护：只处理 status=1 且在时间窗内、未签到的活动；命中账号限制立即停止
- 缓存：已签到 / 跳过 / 过期 三类分开记录，兼容旧版纯时间戳格式
"""
import base64
import hashlib
import json
import os
import random
import re
import sys
import time
import uuid
import datetime
import concurrent.futures as cf
from urllib.parse import urlparse, parse_qs

import requests

BASE = os.path.dirname(os.path.abspath(__file__))
CFG = os.path.join(BASE, 'config.json')
DONE = os.path.join(BASE, '已签到.json')
ENC = os.path.join(BASE, 'enc.txt')
QR_DIR = os.path.join(BASE, 'qr')
LOG = os.path.join(BASE, '运行日志.txt')
DEVICE = os.path.join(BASE, 'device.json')
os.makedirs(QR_DIR, exist_ok=True)

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Linux; Android 12; SM-G9810) AppleWebKit/537.36 '
                  '(KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36',
    'Referer': 'https://mobilelearn.chaoxing.com/',
}
EM_UA = 'Easemob-SDK(Android) 4.9.0.1'
POLL_INTERVAL = 15         # 课程扫描基准间隔（秒）；实际在基准 ±JITTER 内随机
JITTER = 5                # 间隔随机抖动幅度（秒），避免固定节奏被聚类识别
GROUP_EVERY = 6            # 群聊每 6 轮扫一次（群消息变化慢，尽量压低请求量）
REQ_TIMEOUT = 12
MAX_WORKERS = 4           # 并发线程数，降低瞬时请求量
MAX_ACT_PER_COURSE = 5    # 每门课只取前 N 条活动，减少列表返回与后续详情请求

TZ = datetime.timezone(datetime.timedelta(hours=8))
SIGNED_STATUSES = {1, 2, 3, 9}          # 详情/列表里视为“已签到”的状态
AUTO_TYPES = {'0', '2'}                 # 允许自动提交：普通 / 二维码
# otherId 对照：0 普通/拍照  2 二维码  3 手势  4 位置  5 签到码
# 5 必须输入老师设置的签到码，无法盲签，故不在 AUTO_TYPES


def now():
    return datetime.datetime.now(TZ)


def now_ms():
    return int(time.time() * 1000)


def log(msg):
    line = '%s %s' % (now().strftime('%Y-%m-%d %H:%M:%S'), msg)
    print(line, flush=True)
    try:
        with open(LOG, 'a', encoding='utf-8') as f:
            f.write(line + '\n')
    except Exception:
        pass


def load_json(path, default):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except Exception:
        return default


def save_json(path, data):
    """原子写：先落临时文件再替换；占用/写盘异常只记日志，不让进程崩"""
    try:
        tmp = path + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        os.replace(tmp, path)
    except Exception as e:
        log('  缓存写入失败：%s' % e)


def is_blocked(text):
    return ('API_ACCESS_BLOCKED' in text) or ('限制访问' in text)


def safe_json(resp):
    """非 JSON 响应返回 None，避免 r.json() 直接抛异常崩掉主流程"""
    try:
        return resp.json()
    except Exception:
        return None


def to_ms(x):
    """容错时间戳转换；非纯数字返回 None，不崩主循环"""
    try:
        return int(x)
    except Exception:
        return None


def as_scalar(conf, key, default=''):
    """配置统一取值：list 取首元素，str 原样返回，缺省给默认"""
    v = conf.get(key, default)
    if isinstance(v, list):
        return v[0] if v else default
    return v


def in_window(act):
    """时间窗判断：返回 (是否在窗内, 原因)。
    取向：宁可漏签不可盲签；字段非空但时间戳解析失败，按不可签处理。
    实测：列表项用驼峰 startTime/endTime；详情用小写 starttime/endtime（另有 endTime），这里都兼容。
    时间戳单位按毫秒处理（已在旧报文核对为毫秒 epoch）。"""
    st_raw = act.get('startTime')
    if st_raw is None:
        st_raw = act.get('starttime')
    et_raw = act.get('endTime')
    if et_raw is None:
        et_raw = act.get('endtime')
    st = to_ms(st_raw)
    et = to_ms(et_raw)
    if (st_raw is not None and st is None) or (et_raw is not None and et is None):
        return False, '时间戳不可解析'
    cur = now_ms()
    if st and cur < st:
        return False, '未开始'
    if et and cur > et:
        return False, '已过期'
    return True, ''


# ---------------- 环信群消息解析 ----------------
sys.path.insert(0, os.path.join(BASE, 'im_proto'))
try:
    import easemob_pb2 as pb
except Exception:
    pb = None


class Client:
    def __init__(self, conf):
        self.conf = conf
        self.s = requests.session()
        self.cookie = {}
        self.uid = ''
        self.fid = ''
        self.name = ''
        self.im = {}
        self.em_token = ''
        self.groups = []
        self.courses = []
        self.blocked = False
        self.device_code = self._load_or_make_device_code()

    # ---------- 设备指纹 ----------
    def _load_or_make_device_code(self):
        d = load_json(DEVICE, {})
        if d.get('deviceCode'):
            return d['deviceCode']
        raw = hashlib.sha256((uuid.uuid4().hex + uuid.uuid4().hex).encode()).digest()
        code = base64.b64encode(raw + raw).decode()
        save_json(DEVICE, {'deviceCode': code})
        return code

    # ---------- 登录 ----------
    def login(self):
        u = as_scalar(self.conf, 'username')
        p = as_scalar(self.conf, 'passwd')
        r = self.s.post('https://passport2-api.chaoxing.com/v11/loginregister',
                        data={'uname': u, 'code': p}, headers=HEADERS, timeout=REQ_TIMEOUT)
        j = safe_json(r)
        if not j or not j.get('status'):
            log('登录失败：%s' % r.text[:120])
            return False
        url = j.get('url')
        if not url:
            log('登录失败：返回缺少 url 字段')
            return False
        sso = safe_json(self.s.get(url, headers=HEADERS, timeout=REQ_TIMEOUT)) or {}
        self.cookie = requests.utils.dict_from_cookiejar(self.s.cookies)
        self.uid = self.cookie.get('_uid') or self.cookie.get('UID') or ''
        self.fid = str(self.cookie.get('fid') or '')
        msg = sso.get('msg') or {}
        self.name = msg.get('name') or ''
        self.im = (msg.get('accountInfo') or {}).get('imAccount') or {}
        if not self.uid:
            log('登录失败：未获取到 UID')
            return False
        log('登录成功 uid=%s 昵称=%s' % (self.uid, self.name))
        return bool(self.uid)

    # ---------- 课程列表 ----------
    def get_courses(self):
        r = self.s.get('https://mooc1-api.chaoxing.com/mycourse/backclazzdata',
                       headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
        data = safe_json(r)
        if not data:
            log('课程列表解析失败：%s' % r.text[:120])
            return []
        out = []
        for item in data.get('channelList', []):
            c = item.get('content', {})
            if 'course' not in c:
                continue
            cd = c['course']
            if not cd.get('data'):
                continue
            d = cd['data'][0]
            out.append({'name': d.get('name'), 'courseId': str(d.get('id')), 'classId': str(c.get('id'))})
        log('课程 %d 门' % len(out))
        return out

    # ---------- 课程活动（带状态/时间窗过滤） ----------
    def course_activities(self, course):
        if self.blocked:
            return []
        url = 'https://mobilelearn.chaoxing.com/v2/apis/active/student/activelist'
        params = {'fid': 0, 'courseId': course['courseId'], 'classId': course['classId'],
                  '_': now_ms()}
        try:
            r = self.s.get(url, params=params, headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            body = r.text
            if is_blocked(body):
                self.blocked = True
                log('接口返回账号限制：%s' % body[:120])
                return []
            data = safe_json(r)
            if not data:
                return []
            data = data.get('data') or {}
            ext = json.dumps(data.get('ext') or {}, ensure_ascii=False)
            out = []
            active_list = (data.get('activeList') or [])[:MAX_ACT_PER_COURSE]
            for a in active_list:
                if str(a.get('type') or a.get('activeType')) not in ('2', '74'):
                    continue
                if str(a.get('status')) != '1':
                    continue
                if int(a.get('userStatus') or 0) in SIGNED_STATUSES:
                    continue
                in_win, reason = in_window(a)
                if not in_win:
                    continue
                out.append({
                    'source': 'course',
                    'aid': str(a.get('id')),
                    'title': a.get('nameOne') or '',
                    'otherId': str(a.get('otherId') or ''),
                    'ifphoto': a.get('ifphoto'),
                    'courseName': course['name'],
                    'courseId': course['courseId'],
                    'classId': course['classId'],
                    'startTime': a.get('startTime'),
                    'endTime': a.get('endTime'),
                    'extContent': ext,
                })
            return out
        except Exception as e:
            log('查询课程活动出错 %s：%s' % (course['name'], e))
            return []

    def course_detail(self, aid):
        try:
            r = self.s.get('https://mobilelearn.chaoxing.com/v2/apis/active/getPPTActiveInfo',
                           params={'activeId': aid}, headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            if is_blocked(r.text):
                self.blocked = True
                return {'_blocked': True}
            j = safe_json(r)
            detail = (j or {}).get('data')
            return detail if isinstance(detail, dict) else {}
        except Exception:
            return {}

    # ---------- 环信 IM ----------
    def em_token_get(self):
        if not self.im:
            return False
        try:
            r = self.s.post('https://a1-vip6.easemob.com/cx-dev/cxstudy/token',
                            headers={'User-Agent': EM_UA, 'Content-Type': 'application/json'},
                            json={'grant_type': 'password', 'username': self.im['username'],
                                  'password': self.im['password']}, timeout=REQ_TIMEOUT)
            j = safe_json(r)
            self.em_token = (j or {}).get('access_token', '')
            return bool(self.em_token)
        except Exception as e:
            log('环信 token 获取失败：%s' % e)
            return False

    def em_groups(self):
        if not self.em_token:
            return []
        url = 'https://a1-vip6.easemob.com/cx-dev/cxstudy/users/%s/joined_chatgroups?detail=true&version=v3&pagenum=1&pagesize=200' % self.im['username']
        try:
            r = self.s.get(url, headers={'User-Agent': EM_UA, 'Authorization': 'Bearer ' + self.em_token},
                           cookies=self.cookie, timeout=REQ_TIMEOUT)
            j = safe_json(r)
            return (j or {}).get('data') or []
        except Exception as e:
            log('环信群列表失败：%s' % e)
            return []

    def em_activities(self, group):
        if self.blocked or not pb:
            return []
        queue = '%s@conference.easemob.com' % group['id']
        body = json.dumps({'end': -1, 'queue': queue, 'start': -1})
        try:
            r = self.s.post('https://a1-vip6.easecdn.com/cx-dev/cxstudy/users/%s/messageroaming' % self.im['username'],
                            headers={'User-Agent': EM_UA, 'Authorization': 'Bearer ' + self.em_token},
                            data=body, timeout=REQ_TIMEOUT)
            j = safe_json(r)
            msgs = (j or {}).get('data') or {}
            msgs = msgs.get('msgs') or []
        except Exception as e:
            log('群漫游消息失败 %s：%s' % (group.get('name'), e))
            return []
        out = []
        for m in msgs:
            try:
                meta = pb.Meta()
                meta.ParseFromString(base64.b64decode(m['msg']))
                mb = pb.MessageBody()
                mb.ParseFromString(meta.field6)
            except Exception:
                continue
            for ext in mb.ext:
                if ext.key != 'attachment':
                    continue
                try:
                    att = json.loads(ext.stringValue)
                except Exception:
                    continue
                if att.get('attachmentType') != 15:
                    continue
                info = att.get('att_chat_course') or {}
                if not info.get('aid'):
                    continue
                if info.get('atype') not in (2, 74):  # 只留签到/签退类卡片
                    continue
                ci = info.get('courseInfo') or {}
                out.append({'source': 'group', 'aid': str(info['aid']),
                            'chatId': str(group['id']), 'groupName': group.get('name') or ci.get('coursename') or '',
                            'title': info.get('title') or '', 'atype': info.get('atype'),
                            'courseInfo': ci or None,
                            'classId': str(ci.get('classid') or ''),
                            'courseId': str(ci.get('courseid') or '')})
        return out

    # ---------- 群签到详情 ----------
    def group_detail(self, aid):
        try:
            r = self.s.get('https://mobilelearn.chaoxing.com/sign/getSignDetail',
                           params={'id': aid}, headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            if is_blocked(r.text):
                self.blocked = True
                return {'_blocked': True}
            j = safe_json(r)
            return j if isinstance(j, dict) else {}
        except Exception:
            return {}

    # ---------- 预签 + 分析（课程签到提交前） ----------
    def pre_sign(self, act):
        url = 'https://data-xxt.aichaoxing.com/newsign/preSign'
        params = {'courseId': act['courseId'], 'classId': act['classId'], 'activePrimaryId': act['aid'],
                  'general': 1, 'sys': 1, 'ls': 1, 'appType': 15, 'uid': self.uid,
                  'isTeacherViewOpen': 0}
        try:
            self.s.post(url, params=params, data={'ext': act.get('extContent') or ''},
                        headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            r2 = self.s.get('https://mobilelearn.chaoxing.com/pptSign/analysis',
                            params={'vs': 1, 'DB_STRATEGY': 'RANDOM', 'aid': act['aid']},
                            headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            m = re.search(r"code='\+'([a-f0-9]+)'", r2.text)
            if m:
                self.s.get('https://mobilelearn.chaoxing.com/pptSign/analysis2',
                           params={'DB_STRATEGY': 'RANDOM', 'code': m.group(1)},
                           headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
        except Exception as e:
            log('  预签分析异常（不阻断提交）：%s' % e)

    # ---------- 提交（异常包裹，返回 ERR: 前缀，不让进程崩） ----------
    def sign_group(self, act):
        try:
            url = 'https://mobilelearn.chaoxing.com/sign/stuSignajax'
            params = {'activeId': act['aid'], 'uid': self.uid, 'clientip': '',
                      'courseId': 'null', 'classId': 0, 'general': 0, 'chatId': act.get('chatId', '')}
            r = self.s.get(url, params=params, headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            return r.text.strip()
        except Exception as e:
            return 'ERR: 群签到请求异常 %s' % e

    def _loc_param(self):
        conf = self.conf
        lat = as_scalar(conf, 'latitude', '')
        lon = as_scalar(conf, 'longitude', '')
        address = as_scalar(conf, 'address', '')
        if not address:
            return None
        try:
            return json.dumps({'result': '1', 'address': address,
                               'latitude': float(lat or 0), 'longitude': float(lon or 0), 'altitude': 100},
                              ensure_ascii=False)
        except Exception as e:
            log('  经纬度配置非法，未发送定位：%s' % e)
            return None

    def sign_course(self, act, other_id, enc=''):
        try:
            conf = self.conf
            nickname = as_scalar(conf, 'name') or self.name
            url = 'https://mobilelearn.chaoxing.com/pptSign/stuSignajax'
            data = {'activeId': act['aid'], 'uid': self.uid, 'clientip': '',
                    'latitude': -1, 'longitude': -1, 'appType': 15, 'fid': self.fid,
                    'name': nickname, 'courseId': act['courseId'], 'classId': act['classId'],
                    'deviceCode': self.device_code, 'vpProbability': -1, 'vpStrategy': '',
                    'ifTiJiao': 1}
            if other_id == '2':  # 二维码
                data['enc'] = enc
                loc = self._loc_param()
                if loc:
                    data['location'] = loc
            r = self.s.post(url, data=data, headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
            return r.text.strip()
        except Exception as e:
            return 'ERR: 课程签到请求异常 %s' % e

    # ---------- 二次核验（整体包 try，异常不崩主循环） ----------
    def verify(self, act, body, detail=None):
        if body.startswith('ERR:'):
            return '未提交：%s' % body[:120]
        if not body.lower().startswith('success'):
            return '未成功：%s' % body[:120]
        try:
            if act['source'] == 'group':
                r = self.s.get('https://mobilelearn.chaoxing.com/sign/signReceipt2',
                               params={'classId': '0', 'activeId': act['aid'], 'general': '0',
                                       'chatid': act.get('chatId', '')},
                               headers=HEADERS, cookies=self.cookie, timeout=REQ_TIMEOUT)
                jr = safe_json(r) or {}
                for m in jr.get('message', []):
                    t = (m.get('att_chat_course') or {}).get('title') or ''
                    if t:
                        return '回执：%s' % t
                return '提交成功（群回执未取到，待人工核对）'
            # 课程：核验必须重新拉提交后的详情，不复用提交前的陈旧数据，避免假阳性
            detail = self.course_detail(act['aid'])
            attend = detail.get('attendNum')
            us = detail.get('userStatus')
            if attend not in (None, '', 0, '0'):
                return '提交成功（详情人数=%s）' % attend
            if us in SIGNED_STATUSES:
                return '提交成功（详情状态=%s，已签到）' % us
            return '提交成功（服务端返回 success，落库状态待人工核对）'
        except Exception as e:
            return '核验异常：%s（提交结果待人工核对）' % e


# ---------------- 二维码图片解码（带缓存） ----------------
QR_CACHE = {}  # fn -> (mtime, size, enc, aid)


def read_enc_file():
    try:
        with open(ENC, encoding='utf-8') as f:
            return f.read().strip()
    except Exception:
        return ''


def clear_enc_file():
    """二维码提交后清掉兜底 enc，避免下一轮复用旧码"""
    try:
        open(ENC, 'w', encoding='utf-8').close()
    except Exception:
        pass


def decode_qr_images():
    """扫描 qr/ 目录，返回 {aid: enc}；无 aid 归入 __fallback__；按 mtime+size 缓存"""
    try:
        import cv2
        detector = cv2.QRCodeDetector()
    except Exception as e:
        log('OpenCV 不可用：%s' % e)
        return {}
    found = {}
    try:
        files = sorted(os.listdir(QR_DIR), key=lambda x: os.path.getmtime(os.path.join(QR_DIR, x)), reverse=True)
    except Exception:
        return {}
    for fn in files:
        if not fn.lower().endswith(('.png', '.jpg', '.jpeg', '.bmp')):
            continue
        path = os.path.join(QR_DIR, fn)
        try:
            st = os.stat(path)
            key = (st.st_mtime, st.st_size)
        except Exception:
            continue
        if fn in QR_CACHE and QR_CACHE[fn][0:2] == key:
            enc, aid = QR_CACHE[fn][2], QR_CACHE[fn][3]
        else:
            img = cv2.imread(path)
            if img is None:
                continue
            data, _, _ = detector.detectAndDecode(img)
            if not data:
                QR_CACHE[fn] = (key[0], key[1], None, None)
                continue
            enc, aid = parse_qr_payload(data)
            QR_CACHE[fn] = (key[0], key[1], enc, aid)
            if enc:
                log('图片 %s 解码出 enc=%s%s' % (fn, enc, (' aid=%s' % aid if aid else '（无 aid，作兜底）')))
        if enc:
            # files 已按修改时间倒序（最新在前），只在键不存在时赋值，保证最新码优先
            found.setdefault(aid if aid else '__fallback__', enc)
    # 清理已删除图片的缓存
    for fn in list(QR_CACHE):
        if fn not in files:
            QR_CACHE.pop(fn, None)
    return found


def parse_qr_payload(raw):
    enc = aid = None
    raw = raw.strip()
    if raw.upper().startswith('SIGNIN:'):
        q = raw[7:].split('-')[0]
        for kv in q.split('&'):
            k, _, v = kv.partition('=')
            if k.lower() == 'enc':
                enc = v
            if k.lower() in ('aid', 'id'):
                aid = v
        return enc, aid
    u = urlparse(raw)
    if u.query:
        q = parse_qs(u.query)
        enc = (q.get('enc') or [None])[0]
        aid = (q.get('aid') or q.get('id') or q.get('activeId') or [None])[0]
        return enc, aid
    return None, None


def mark_done(done, aid, state, reason=''):
    done[aid] = {'status': state, 'reason': reason,
                  'time': now().strftime('%Y-%m-%d %H:%M:%S')}


def main():
    conf = load_json(CFG, None)
    if not conf:
        log('未找到 config.json')
        return
    done = load_json(DONE, {})
    if not isinstance(done, dict):
        log('  已签到.json 格式异常，按空缓存处理')
        done = {}
    # 兼容旧版纯时间戳记录：统一转成 signed
    for k, v in list(done.items()):
        if isinstance(v, str):
            done[k] = {'status': 'signed', 'reason': '旧格式记录', 'time': v}

    cx = Client(conf)
    if not cx.login():
        return
    cx.courses = cx.get_courses()
    if not cx.em_token_get():
        log('环信通道不可用，仅监控课程活动')
    cx.groups = cx.em_groups()
    log('环信群 %d 个；开始轮询，Ctrl+C 停止' % len(cx.groups))

    group_acts = []
    round_idx = 0
    while True:
        acts = []
        try:
            with cf.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
                course_fut = {ex.submit(cx.course_activities, c): c for c in cx.courses}
                if round_idx % GROUP_EVERY == 0:
                    group_fut = {ex.submit(cx.em_activities, g): g for g in cx.groups}
                for fut in cf.as_completed(course_fut):
                    acts.extend(fut.result())
                if round_idx % GROUP_EVERY == 0:
                    group_acts = []
                    for fut in cf.as_completed(group_fut):
                        group_acts.extend(fut.result())
            acts.extend(group_acts)
        except Exception as e:
            log('本轮扫描异常：%s' % e)
            time.sleep(POLL_INTERVAL)
            continue

        if cx.blocked:
            log('检测到账号限制，已停止。请等待解除后再运行。')
            break

        # 按 aid 去重，避免课程列表与群卡片重复处理同一活动
        seen = set()
        deduped = []
        for act in acts:
            if act['aid'] in seen:
                continue
            seen.add(act['aid'])
            deduped.append(act)
        acts = deduped

        qr_map = decode_qr_images()
        enc_fallback = read_enc_file()
        blocked = False
        dirty = False

        for act in acts:
            aid = act['aid']
            if aid in done:
                continue

            # ---------- 无课程群：群签到接口 ----------
            if act['source'] == 'group' and not act.get('courseInfo'):
                detail = cx.group_detail(aid)
                if detail.get('_blocked'):
                    blocked = True
                    break
                # 详情为空可能是瞬时超时：本轮跳过、不写 done，下轮重试（不永久毒化）
                if not detail:
                    log('  群「%s」aid=%s 详情缺失，本轮跳过待重试' % (act['groupName'], aid))
                    continue
                if str(detail.get('status')) != '1':
                    mark_done(done, aid, 'expired', '活动非进行中(status=%s)' % detail.get('status'))
                    dirty = True
                    log('  群「%s」aid=%s 状态非进行中，跳过' % (act['groupName'], aid))
                    continue
                in_win, reason = in_window(detail)
                if not in_win:
                    if reason == '未开始':
                        log('  群「%s」aid=%s 未开始，下轮再看' % (act['groupName'], aid))
                        continue
                    mark_done(done, aid, 'expired', reason)
                    dirty = True
                    log('  群「%s」aid=%s %s，跳过' % (act['groupName'], aid, reason))
                    continue
                log('[发现] 群「%s」| %s | aid=%s' % (act['groupName'], act['title'], aid))
                body = cx.sign_group(act)
                if is_blocked(body):
                    blocked = True
                    log('账号已被限制访问，停止轮询：%s' % body[:120])
                    break
                # 网络/请求异常：本轮不记账，下轮重试；不记成 signed
                if body.startswith('ERR:'):
                    log('  群提交异常，本轮不记账，下轮重试：%s' % body[:120])
                    continue
                if not body.lower().startswith('success'):
                    mark_done(done, aid, 'skipped', '业务返回：%s' % body[:60])
                    dirty = True
                    log('  群提交未成功：%s' % body[:120])
                    continue
                mark_done(done, aid, 'signed', '')
                dirty = True
                save_json(DONE, done)  # 核验前先落盘，避免核验异常导致重启重签
                log('  群提交结果：%s' % cx.verify(act, body, detail))
                continue

            # ---------- 课程活动（课程列表 或 课程群卡片） ----------
            detail = cx.course_detail(aid)
            if detail.get('_blocked'):
                blocked = True
                break
            where = act.get('courseName') or act.get('groupName') or ''
            # 详情里 courseId 可能为 None、班级字段为 clazzid；卡片缺失时回退到详情取值
            if not act.get('courseId'):
                act['courseId'] = detail.get('courseId') or ''
            if not act.get('classId'):
                act['classId'] = detail.get('clazzid') or ''
            # 详情为空可能是瞬时超时：本轮跳过、不写 done，下轮重试（不永久毒化）
            if not detail:
                log('  课程「%s」aid=%s 详情缺失，本轮跳过待重试' % (where, aid))
                continue
            if str(detail.get('status')) != '1':
                mark_done(done, aid, 'expired', '活动非进行中(status=%s)' % detail.get('status'))
                dirty = True
                log('  课程「%s」aid=%s 状态非进行中，跳过' % (where, aid))
                continue
            if int(detail.get('userStatus') or 0) in SIGNED_STATUSES:
                mark_done(done, aid, 'signed', '已签到')
                dirty = True
                log('  课程「%s」aid=%s 已签到，跳过' % (where, aid))
                continue
            in_win, reason = in_window(detail)
            if not in_win:
                if reason == '未开始':
                    log('  课程「%s」aid=%s 未开始，下轮再看' % (where, aid))
                    continue
                mark_done(done, aid, 'expired', reason)
                dirty = True
                log('  课程「%s」aid=%s %s，跳过' % (where, aid, reason))
                continue

            # otherId 显式判 None，不用 or 链，避免数字 0 被吞
            oid = detail.get('otherId')
            if oid is None:
                oid = act.get('otherId')
            other_id = '' if oid is None else str(oid)
            # ifphoto 以详情为准，详情缺失时保留列表值，避免 None 覆盖拍照标记
            photo_flag = act.get('ifphoto')
            if detail.get('ifphoto') is not None:
                photo_flag = detail.get('ifphoto')

            is_photo = other_id == '0' and str(photo_flag) == '1'
            unconfirmed_photo = other_id == '0' and photo_flag is None
            if other_id == '5':
                mark_done(done, aid, 'skipped', '签到码签到，需老师设置的签到码')
                dirty = True
                log('  课程「%s」| %s | 签到码签到，自动提交已跳过' % (where, act['title']))
                continue
            if other_id in ('3', '4'):
                label = {'3': '手势签到', '4': '位置签到'}[other_id]
                mark_done(done, aid, 'skipped', label)
                dirty = True
                log('  课程「%s」| %s | %s，默认跳过' % (where, act['title'], label))
                continue
            if unconfirmed_photo:
                mark_done(done, aid, 'skipped', '普通/拍照类型未确认，保守跳过')
                dirty = True
                log('  课程「%s」| %s | 类型未确认，保守跳过' % (where, act['title']))
                continue
            if is_photo:
                mark_done(done, aid, 'skipped', '拍照签到')
                dirty = True
                log('  课程「%s」| %s | 拍照签到，默认跳过' % (where, act['title']))
                continue
            if other_id not in AUTO_TYPES:
                mark_done(done, aid, 'skipped', '未知类型=%s' % other_id)
                dirty = True
                log('  课程「%s」| %s | 未知类型=%s，跳过' % (where, act['title'], other_id))
                continue

            log('[发现] 课程「%s」| %s | 类型=%s | aid=%s' % (where, act['title'], other_id, aid))

            enc = ''
            used_fallback_file = False
            if other_id == '2':
                enc = qr_map.get(aid)
                if not enc:
                    enc = qr_map.get('__fallback__')
                if not enc:
                    enc = enc_fallback
                    used_fallback_file = bool(enc)
                if not enc:
                    log('  二维码签到：把当前二维码截图放入 qr/ 目录，或把 enc 贴到 enc.txt（活动未截止，下轮继续等待）')
                    continue

            cx.pre_sign(act)
            body = cx.sign_course(act, other_id, enc)
            if is_blocked(body):
                blocked = True
                log('账号已被限制访问，停止轮询：%s' % body[:120])
                break
            # 网络/请求异常：本轮不记账，下轮重试；不记成 signed
            if body.startswith('ERR:'):
                log('  课程提交异常，本轮不记账，下轮重试：%s' % body[:120])
                continue
            if not body.lower().startswith('success'):
                mark_done(done, aid, 'skipped', '业务返回：%s' % body[:60])
                dirty = True
                log('  课程提交未成功：%s' % body[:120])
                continue
            mark_done(done, aid, 'signed', '')
            dirty = True
            save_json(DONE, done)  # 核验前先落盘，避免核验异常导致重启重签
            log('  课程提交结果：%s' % cx.verify(act, body, detail))
            # 仅在提交成功后清兜底文件，失败时保留用户刚贴的码
            if other_id == '2' and used_fallback_file and body.lower().startswith('success'):
                clear_enc_file()

        if dirty:
            save_json(DONE, done)
        if blocked:
            log('检测到账号限制，已停止。请等待解除后再运行。')
            break
        round_idx += 1
        time.sleep(random.uniform(max(1, POLL_INTERVAL - JITTER), POLL_INTERVAL + JITTER))


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        log('已手动停止')
