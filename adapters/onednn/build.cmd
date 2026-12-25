@echo off
setlocal
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSDIR=%%i"
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
if not defined ONEAPI_ROOT set "ONEAPI_ROOT=%ProgramFiles(x86)%\Intel\oneAPI"
set "SDK=%ONEAPI_ROOT%\compiler\latest"
set "DNNL=%ONEAPI_ROOT%\dnnl\latest"
if not exist "%~dp0build" mkdir "%~dp0build"
"%SDK%\bin\icx-cl.exe" /nologo -fsycl /std:c++20 /O2 /EHsc /W4 /WX /utf-8 /I "%DNNL%\include" /Fo"%~dp0build\\" /Fe"%~dp0build\onednn-adapter.exe" "%~dp0adapter.cpp" /link /LIBPATH:"%DNNL%\lib" /LIBPATH:"%SDK%\lib" dnnl.lib psapi.lib version.lib
exit /b %ERRORLEVEL%
