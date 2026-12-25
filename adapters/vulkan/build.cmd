@echo off
setlocal
set "HEADERS=%~dp0third_party\include"
set "SOURCE=https://github.com/KhronosGroup/Vulkan-Headers/archive/refs/tags/v1.4.363.zip"
if not exist "%HEADERS%\vulkan\vulkan_core.h" echo missing third_party\include\vulkan\vulkan_core.h, take the include folder of %SOURCE%& exit /b 1
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
for /f "usebackq delims=" %%i in (`"%VSWHERE%" -latest -products * -property installationPath`) do set "VSDIR=%%i"
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
if not exist "%~dp0build" mkdir "%~dp0build"
cl /nologo /std:c++20 /O2 /EHsc /W4 /WX /utf-8 /external:W0 /external:I "%HEADERS%" /Fo"%~dp0build\\" /Fe"%~dp0build\vulkan-adapter.exe" "%~dp0adapter.cpp" "%~dp0shader.cpp" /link version.lib
exit /b %ERRORLEVEL%
