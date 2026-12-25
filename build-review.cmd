@echo off
setlocal
python.exe "%~dp0verify.py" %*
exit /b %errorlevel%
