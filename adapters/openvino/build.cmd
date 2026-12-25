@echo off
setlocal
if not defined OPENVINO_ROOT (
    echo OPENVINO_ROOT is not set, set it to the folder of the OpenVINO 2026.5.1 archive that holds runtime
    exit /b 1
)
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSDIR=%%i"
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
if not defined ONEAPI_ROOT set "ONEAPI_ROOT=%ProgramFiles(x86)%\Intel\oneAPI"
set "SDK=%ONEAPI_ROOT%\compiler\latest"
if not exist "%~dp0build" mkdir "%~dp0build"
cl /nologo /std:c++20 /O2 /MD /EHsc /W4 /WX /utf-8 /external:W0 /external:I "%OPENVINO_ROOT%\runtime\include" /external:I "%SDK%\include" /Fo"%~dp0build\\" /Fe"%~dp0build\openvino-adapter.exe" "%~dp0adapter.cpp" /link /LIBPATH:"%OPENVINO_ROOT%\runtime\lib\intel64\Release" /LIBPATH:"%SDK%\lib" openvino.lib OpenCL.lib psapi.lib version.lib
exit /b %ERRORLEVEL%
