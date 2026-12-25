@echo off
setlocal
set "HEADERS=%~dp0third_party"
set "SOURCE=https://raw.githubusercontent.com/microsoft/onnxruntime/v1.17.1/include/onnxruntime/core"
set "MISSING="
if not exist "%HEADERS%\onnxruntime_c_api.h" echo missing third_party\onnxruntime_c_api.h, take it from %SOURCE%/session/onnxruntime_c_api.h& set "MISSING=1"
if not exist "%HEADERS%\dml_provider_factory.h" echo missing third_party\dml_provider_factory.h, take it from %SOURCE%/providers/dml/dml_provider_factory.h& set "MISSING=1"
if defined MISSING exit /b 1
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSDIR=%%i"
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
if not exist "%~dp0build" mkdir "%~dp0build"
cl /nologo /std:c++20 /O2 /EHsc /W4 /WX /utf-8 /external:W0 /external:I "%HEADERS%" /Fo"%~dp0build\\" /Fe"%~dp0build\onnxruntime-adapter.exe" "%~dp0adapter.cpp" /link d3d12.lib dxgi.lib directml.lib psapi.lib version.lib
exit /b %ERRORLEVEL%
