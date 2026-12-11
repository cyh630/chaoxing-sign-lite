@echo off
chcp 65001 >nul
cd /d "%~dp0"
title sign-lite
python 轻签.py
echo.
echo ==========================================
echo  Program stopped. Press any key to close.
echo ==========================================
pause >nul
