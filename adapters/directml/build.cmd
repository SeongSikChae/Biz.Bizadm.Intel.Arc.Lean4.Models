@echo off
setlocal
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSDIR=%%i"
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
if not exist "%~dp0build" mkdir "%~dp0build"
cl /nologo /std:c++20 /O2 /EHsc /W4 /WX /utf-8 /Fo"%~dp0build\\" /Fe"%~dp0build\directml-adapter.exe" "%~dp0adapter.cpp" /link d3d12.lib dxgi.lib directml.lib psapi.lib version.lib
exit /b %ERRORLEVEL%
