@echo off
setlocal
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSDIR=%%i"
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
if not defined ONEAPI_ROOT set "ONEAPI_ROOT=%ProgramFiles(x86)%\Intel\oneAPI"
set "SDK=%ONEAPI_ROOT%\compiler\latest"
if not exist "%~dp0build" mkdir "%~dp0build"
cl /nologo /std:c++20 /O2 /EHsc /W4 /WX /utf-8 /I "%SDK%\include" /Fo"%~dp0build\\" /Fe"%~dp0build\opencl-adapter.exe" "%~dp0adapter.cpp" /link /LIBPATH:"%SDK%\lib" OpenCL.lib psapi.lib version.lib
exit /b %ERRORLEVEL%
