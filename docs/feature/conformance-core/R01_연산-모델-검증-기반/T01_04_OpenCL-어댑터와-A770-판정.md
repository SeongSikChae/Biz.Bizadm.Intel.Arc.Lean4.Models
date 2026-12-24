---
출처: R01-R10, R01-R12, R01-R13, R01-R14, R01-R18, D01_01, D01_03, D01_08, D01_10, D01_12, D01_14
상태: 끝남
태스크 검토: 끝남(1회차, 2026-12-24)
구현 후 검토: 중단(2회차, 2026-12-24, 자동 결정: 남은 고침이 주석 삭제뿐)
---

# T01_04 OpenCL 어댑터와 A770 판정

f32 원소별 덧셈을 실제 A770에서 돌리는 어댑터를 만들고, 그 출력이 판정 프로그램을 통과하는지 확인한다. 어댑터는 실패하면 출력을 남기지 않고, 성공하면 결과를 얻은 실행 환경을 출력 옆에 적는다. `T01_02`가 끝난 뒤에 시작한다(`T01_01`은 그 앞이다).

이 문서에서 `spec-lean`은 `docs/feature/conformance-core/R01_연산-모델-검증-기반/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R10`, `R01-R12`, `R01-R13`, `R01-R14`, `R01-R18`
- 수용 기준: `R01-A16`, `R01-A19`, `R01-A20`, `R01-A21`, `R01-A25`, `R01-A26`
- 결정: `D01_01`, `D01_03`, `D01_08`, `D01_10`, `D01_12`, `D01_14`
- 계약: `C00-E5`, `C00-E7`, `C00-I2`, `C00-I4`, `C01-E1`
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`, `shell/powershell-windows.md`

## 고칠 파일

- `adapters/opencl/adapter.cpp`: 새로 만든다(어댑터)
- `adapters/opencl/build.cmd`: 새로 만든다(빌드 명령)
- `adapters/opencl/.gitignore`: 새로 만든다
- `docs/feature/conformance-core/R01_연산-모델-검증-기반/R01_연산-모델-검증-기반.md`: "파일" 절(검증 뒤)
- `docs/feature/conformance-core/R00_원칙과_전체구조/C00_계약.md`: `C00-E7`, `C00-I4`의 "코드"(검증 뒤)
- `docs/feature/conformance-core/R01_연산-모델-검증-기반/D01_01_판정-대상-장치.md`, `D01_08_첫-어댑터의-실행-방식.md`, `D01_12_어댑터에-씨앗을-알리는-방법.md`, `D01_14_인자나-입력이-약속과-다를-때.md`: "코드" 절(검증 뒤)

## 할 일

### 단계 1: 빌드 명령

- 어댑터는 C++20으로 쓰고 Visual Studio의 `cl`로 빌드한다. OpenCL 헤더와 `OpenCL.lib`는 설치되어 있는 oneAPI의 것(`compiler\latest`)을 쓴다. 새로 설치하지 않는다.
- `adapters/opencl/.gitignore`는 `build/` 한 줄이다.
- `adapters/opencl/build.cmd`:

  ```bat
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
  ```

확인: `adapter.cpp`를 만든 뒤 `build.cmd`가 종료 0이고 `adapters/opencl/build/opencl-adapter.exe`가 생긴다.

### 단계 2: 어댑터 실행 (`R01-R12`, `C00-I4`)

- 호출 모양은 `opencl-adapter.exe f32-add --seed <seed> --count <count> --max-size <max-size> <input-file> <output-file>`이다. 실행 파일 뒤의 인자가 아홉 개이고 둘째, 넷째, 여섯째가 차례로 `--seed`, `--count`, `--max-size`여야 모양이 맞다. 모양이 다르거나, 연산 이름이 다르거나, 세 수가 0 이상의 십진수가 아니면 실패다(`C00-I4`).
- 장치는 GPU 가운데 이름에 `A770`이 든 것을 고른다(`D01_01`). 없으면 실패다. 다른 장치로 돌리지 않는다.
- 커널은 원소마다 `out[i] = as_uint(as_float(a[i]) + as_float(b[i]));` 하나를 계산한다. 비트를 `uint`로 주고받고, 커널 컴파일러에 넘기는 설정은 빈 글이다. 비정규수를 0으로 바꾸게 하는 설정(`-cl-denorms-are-zero` 등)은 넣지 않는다(`D01_03`).
- 입력 줄은 `C01-E1`의 `left right`(빈칸 하나, 값마다 `C00-E5`의 32비트 모양, 두 모양이 같다)다. 줄 끝은 LF와 CRLF를 모두 받는다(`C00-I4`, `D01_14`). 읽을 수 없는 줄이 있으면 실패다.
- 출력은 입력 줄마다 결과 한 줄을 같은 차례로 쓴다(BOM 없음, 줄 끝 LF).
- 원소가 0개인 텐서는 커널을 돌리지 않고 빈 결과 줄을 쓴다. 크기 0인 버퍼는 만들 수 없다.

확인: `gen 11 3 300`과 `gen 5 8 1`로 만든 입력에서 어댑터와 `oracle-R01-R18 check`가 모두 종료 0이다.

### 단계 3: 실패 처리 (`R01-R13`)

- 실패하면 이유를 표준 오류에 쓰고 0이 아닌 코드로 끝낸다.
- 인자의 모양(단계 2)을 가장 먼저 본다. 모양이 다르면 어느 인자가 출력 파일인지 알 수 없으므로 어떤 파일도 지우거나 쓰지 않는다(`C00-I4`, `D01_14`). 마지막 인자를 출력 파일로 짐작해 지우면 입력 파일이 없어질 수 있다.
- 모양이 맞는 호출은 실패하는 모든 길에서 `<output-file>`과 `<output-file>.run.json`을 지운다(앞선 실행의 것도). 연산 이름이나 수의 값이 틀린 경우도 같다. 예외도 잡아 같은 처리를 한다.
- 실행 도중 프로세스가 죽어도 앞선 실행의 파일이 남지 않게, 입력을 다 읽은 뒤 장치를 쓰기 전에 두 파일을 지우고, 새 파일은 임시 이름으로 다 쓴 뒤 이름을 바꾼다.
- 줄 수가 `--count`와 다르면 실패다.

확인: 검증 방법의 "실패 확인 스크립트"가 `failures=0`이다.

### 단계 4: 실행 환경 기록 (`R01-R14`, `C00-E7`)

성공하면 `<output-file>.run.json`에 UTF-8 JSON 객체 하나를 쓴다. 값은 다음에서 얻고, 장치 이름이나 버전을 소스에 글로 박지 않는다.

| 필드 | 값의 출처 |
| --- | --- |
| `device`, `driver` | `clGetDeviceInfo`의 `CL_DEVICE_NAME`, `CL_DRIVER_VERSION` |
| `compilers[host]` | `name`은 `MSVC`, `version`은 `_MSC_FULL_VER`를 `19.52.37032` 같은 점 모양으로 쓴 것 |
| `compilers[kernel]` | `name`은 `IGC`, `version`은 이 프로세스에 로드된 `igc*.dll`의 파일 버전. 커널을 빌드한 뒤에 읽는다. 못 읽으면 기록을 실제 값으로 채울 수 없으므로 실패로 처리한다 |
| `libraries` | 객체 하나. 고른 장치의 OpenCL 플랫폼의 `CL_PLATFORM_NAME`, `CL_PLATFORM_VERSION`(받은 글 그대로) |
| `buildOptions` | 커널 컴파일러에 넘긴 글(빈 글) |
| `roundingMode`, `subnormalMode` | `nearest-even`, `preserve` |
| `seed`, `count`, `maxSize` | 인자의 값(JSON 수. 앞의 0은 떼고 쓴다) |

확인: `R01-A21`의 명령이 모두 `True`다.

### 단계 5: 검증 뒤 문서 맞춤

- `R01` 스펙 "파일" 절의 `adapters/opencl/` 항목에 파일을 적고 "아직 없음"을 지운다. `C00-E7`, `C00-I4`, `D01_01`, `D01_08`, `D01_12`, `D01_14`의 "코드"를 실제 파일로 고친다.

확인: 고친 문서의 파일이 모두 있다.

## 위험

- `build.cmd`를 돌리면 `'vswhere.exe' is not recognized` 알림이 나올 수 있다. `vcvars64.bat` 안에서 나는 것이고 종료 코드는 0이다.
- `std::filesystem::remove`는 빈 폴더도 지운다. 출력 경로나 기록 경로가 폴더면 지우지 말고 실패해야 한다.
- 드라이버가 바뀌면 `run.json`의 버전 값이 달라진다. 검증은 그때의 값과 견준다.
- `R01-A16`의 입력 파일은 100MB를 넘는다. 저장소 밖에 만들고 끝나면 지운다.
- 장치가 없는 길은 이 PC에서 흉내 낼 방법이 없다. 검증 방법에 없으므로 구현 후 검토에서 코드로 본다.

## 검증 방법

### 공통 준비

저장소 최상위의 PowerShell 7에서 돌린다. `<…>`는 해당 MCP 도구 문서가 정한 경로다. "빌드 통과"는 종료 코드 0이고 `warning:`·`error:`로 시작하는 줄이 없는 것이다.

```powershell
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
$env:ELAN_HOME = '<lean-4.37.1의 elan 폴더>'
$lake = "$env:ELAN_HOME\bin\lake.exe"
$conformance = '<lean-conformance의 Conformance 폴더>'
$root = $PWD.Path
$spec = (Resolve-Path 'docs/feature/conformance-core/R01_연산-모델-검증-기반/lean').Path
& '<mathlib-4.37.1의 use-mathlib.ps1>' -LeanFolder $spec
Set-Location $spec
function Invoke-Build {
    $out = & $lake build @args 2>&1
    $problems = @($out | Where-Object { "$_" -match '^(warning|error):' }).Count
    "exit=$LASTEXITCODE problems=$problems"
}
function Show-Axioms([string]$Module, [string[]]$Names) {
    $probe = Join-Path $env:TEMP "axioms-$PID.lean"
    Set-Content -Path $probe -Value (@("import $Module") + ($Names | ForEach-Object { "#print axioms $_" })) -Encoding utf8NoBOM
    & $lake env lean $probe
    "exit=$LASTEXITCODE"
    Remove-Item $probe
}
function Edit-Source([string]$Path, [string]$Old, [string]$New) {
    $text = [IO.File]::ReadAllText($Path)
    if (-not $text.Contains($Old)) { throw "not found in ${Path}: $Old" }
    [IO.File]::WriteAllText($Path, $text.Replace($Old, $New))
}
Invoke-Build oracle-R01-R18
$oracle = "$spec\.lake\build\bin\oracle-R01-R18.exe"
& "$root\adapters\opencl\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\opencl\build\opencl-adapter.exe"
$work = Join-Path $env:TEMP "conformance-run-$PID"
New-Item -ItemType Directory -Force $work | Out-Null
function New-Input([string]$Name, [long]$Seed, [long]$Count, [long]$MaxSize) {
    $path = Join-Path $work $Name
    cmd /c "`"$oracle`" gen $Seed $Count $MaxSize > `"$path`""
    $path
}
function Invoke-Adapter([string]$InputFile, [string]$OutputFile, [long]$Seed, [long]$Count, [long]$MaxSize, [string]$Program = $adapter) {
    Remove-Item $OutputFile, "$OutputFile.run.json" -ErrorAction SilentlyContinue
    & $Program f32-add --seed $Seed --count $Count --max-size $MaxSize $InputFile $OutputFile
    "adapter exit=$LASTEXITCODE"
}
```

아래 "입력 확인 스크립트"와 "실패 확인 스크립트"를 `$work\check-inputs.ps1`, `$work\check-adapter-failures.ps1`로 저장한다.

### 표

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A16` | 측정 | `oracle-R01-R18 check` | 공통 준비. 다른 무거운 작업을 돌리지 않는다 | 아래 "판정 시간" 명령(씨앗 2, 1건, 상한 10,000,000) | `elements=10000000`. 맞는 출력은 종료 0, 원소 하나를 바꾼 출력은 종료 1이고 두 시간이 모두 60초 이하 |
| `R01-A19` | 직접 호출 | 어댑터의 호출·출력 | 공통 준비 | 아래 "호출 모양 확인" 명령 | 세 건 모두 어댑터 종료 0, 판정 종료 0. 앞의 두 건은 `lines=True bom=False record=True`, 입력의 줄 끝이 CRLF인 셋째 건은 `crlf=True lines=True` |
| `R01-A20` | 직접 호출 | 어댑터의 실패 | 공통 준비 | `& "$work\check-adapter-failures.ps1" -Adapter $adapter -Oracle $oracle` | 열 경우가 모두 `ok`이고 `failures=0`, 종료 0. 모양이 맞는 호출의 여섯 경우는 종료 코드가 0이 아니고 이유를 내며 앞선 출력 파일과 실행 환경 기록이 남지 않는다. 인자의 수나 자리가 다른 네 경우(`output argument missing`, `extra argument`, `seed and count swapped`, `files before settings`)는 종료 코드가 0이 아니고 이유를 내며 지워지거나 쓰인 파일이 없다 |
| `R01-A21` | 직접 호출 | `<출력>.run.json` | 공통 준비 | 1. 아래 "기록 확인" 명령 <br>2. `adapter.cpp`를 읽어 단계 4의 표의 출처대로인지 본다 | 1의 줄이 모두 `True`, `literals=0`. 2에서 `libraries`와 버전 값이 실행에서 읽은 것이고 `clBuildProgram`에 넘긴 글이 빈 글이다 |
| `R01-A25` | 실행 | 정리 `«R01-R18»`, 연결 검사, 구현 일치 | 공통 준비 | 1. `spec-lean/F32Add/AllowedSum.lean`의 정리 문장이 아래 코드와 같은지 본다 <br>2. `Invoke-Build F32Add.AllowedSum` <br>3. `Show-Axioms F32Add.AllowedSum '«R01-R18»'` <br>4. `Invoke-Build F32Add.Generator F32Add.InputLine Conformance.Oracle Conformance.Link Oracles.R01R18` <br>5. `& $lake env lean Check\R01R18.lean`, `$LASTEXITCODE` <br>6. `Show-Axioms Oracles.R01R18 main` <br>7. 아래 "도구 복사본 비교" 명령 <br>8. `$in = New-Input in.txt 1001 200 1000`(씨앗 1001, 200건, 상한 1000), `$out = "$work\out.txt"` <br>9. `Remove-Item $out, "$out.run.json" -ErrorAction SilentlyContinue` <br>10. `& $adapter f32-add --seed 1001 --count 200 --max-size 1000 $in $out`, `$LASTEXITCODE` <br>11. `& $oracle check $in $out`, `$LASTEXITCODE` | 1의 문장이 같다. 2와 4가 빌드 통과. 3의 정리 공리와 6의 `main` 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않는다. 5가 실패하지 않는다(`link ok` 두 줄, 종료 0). 7이 두 파일 모두 `same=True`. 10이 종료 0. 11의 출력 판정이 종료 0이다. 11이 종료 2면 미확인이다 |
| `R01-A26` | 실행 | A770에서 낸 출력 | 공통 준비. `R01-A25`의 5까지 통과 | 1. `R01-A25`의 8~10을 돌린다 <br>2. `& "$work\check-inputs.ps1" -Path $in -Count 200 -MaxSize 1000 -RequirePairs` <br>3. `& $oracle check $in $out`, `$LASTEXITCODE` <br>4. 아래 "커널을 바꾼 확인" 명령 | 1의 어댑터가 종료 0. 2가 종료 0. 3이 종료 0이고 불일치 0(종료 2면 미확인). 4는 바꾼 어댑터 빌드와 실행이 종료 0이고 판정이 종료 1이다 |

### "판정 시간" 명령

```powershell
$in = New-Input big.txt 2 1 10000000
"elements=$([regex]::Match([IO.File]::ReadAllText($in), '^32\[(\d+)\]').Groups[1].Value)"
$out = "$work\big-out.txt"
Invoke-Adapter $in $out 2 1 10000000
$time = Measure-Command { & $oracle check $in $out | Out-Host }
"good exit=$LASTEXITCODE seconds=$($time.TotalSeconds)"
$text = [IO.File]::ReadAllText($out)
$at = $text.IndexOf(':') + 8
$digit = if ($text[$at] -eq '0') { '1' } else { '0' }
[IO.File]::WriteAllText($out, $text.Substring(0, $at) + $digit + $text.Substring($at + 1))
$time = Measure-Command { & $oracle check $in $out | Out-Null }
"bad exit=$LASTEXITCODE seconds=$($time.TotalSeconds)"
```

### "호출 모양 확인" 명령

```powershell
foreach ($case in @(@(11, 3, 300), @(5, 8, 1))) {
    $in = New-Input call.txt $case[0] $case[1] $case[2]
    $out = "$work\call-out.txt"
    Invoke-Adapter $in $out $case[0] $case[1] $case[2]
    $bytes = [IO.File]::ReadAllBytes($out)
    "lines=$([IO.File]::ReadAllLines($out).Count -eq $case[1]) bom=$($bytes.Count -ge 3 -and $bytes[0] -eq 0xEF -and $bytes[1] -eq 0xBB) record=$(Test-Path "$out.run.json")"
    & $oracle check $in $out
    "check exit=$LASTEXITCODE"
}
$in = New-Input crlf.txt 11 3 300
[IO.File]::WriteAllText($in, [IO.File]::ReadAllText($in).Replace("`n", "`r`n"))
$out = "$work\crlf-out.txt"
Invoke-Adapter $in $out 11 3 300
"crlf=$([IO.File]::ReadAllText($in).Contains("`r`n")) lines=$([IO.File]::ReadAllLines($out).Count -eq 3)"
& $oracle check $in $out
"check exit=$LASTEXITCODE"
```

### "기록 확인" 명령

```powershell
$gpu = Get-CimInstance Win32_VideoController | Where-Object Name -Like '*A770*'
$vs = & "${env:ProgramFiles(x86)}\Microsoft Visual Studio\Installer\vswhere.exe" -latest -products * -property installationPath
$banner = (cmd /c "call `"$vs\VC\Auxiliary\Build\vcvars64.bat`" >nul 2>&1 && cl 2>&1") -join ' '
$msvc = [regex]::Match($banner, '19\.\d+\.\d+').Value
$igc = @(Get-ChildItem "$env:SystemRoot\System32\DriverStore\FileRepository\iigd*\igc-default64.dll" |
    ForEach-Object { '{0}.{1}.{2}.{3}' -f $_.VersionInfo.FileMajorPart, $_.VersionInfo.FileMinorPart, $_.VersionInfo.FileBuildPart, $_.VersionInfo.FilePrivatePart })
foreach ($case in @(@(11, 3, 300), @(5, 8, 1))) {
    $in = New-Input record.txt $case[0] $case[1] $case[2]
    $out = "$work\record-out.txt"
    Invoke-Adapter $in $out $case[0] $case[1] $case[2]
    $record = Get-Content -Raw "$out.run.json" | ConvertFrom-Json
    $record | ConvertTo-Json -Depth 4
    $host_ = @($record.compilers | Where-Object role -EQ 'host')
    $kernel = @($record.compilers | Where-Object role -EQ 'kernel')
    "device=$($record.device -ceq $gpu.Name) driver=$($record.driver -ceq $gpu.DriverVersion)"
    "host=$($host_.Count -eq 1 -and $host_[0].name -and $host_[0].version -ceq $msvc) kernel=$($kernel.Count -eq 1 -and $kernel[0].name -and $igc -contains $kernel[0].version)"
    "libraries=$($record.libraries.Count -eq 1 -and [bool]$record.libraries[0].name -and [bool]$record.libraries[0].version)"
    "settings=$($record.buildOptions -ceq '' -and $record.roundingMode -ceq 'nearest-even' -and $record.subnormalMode -ceq 'preserve')"
    "input=$($record.seed -eq $case[0] -and $record.count -eq $case[1] -and $record.maxSize -eq $case[2])"
}
"literals=$(@(Select-String -Path "$root\adapters\opencl\adapter.cpp" -Pattern 'Arc\(TM\)|\d+\.\d+\.\d{3}\.\d{4}|\d+\.\d+\.\d{5}|OpenCL 3').Count)"
```

`literals`를 세는 줄은 주석에 적은 예시 버전도 센다. 소스에는 버전 모양의 글을 적지 않는다.

### "도구 복사본 비교" 명령

```powershell
foreach ($file in 'Oracle.lean', 'Link.lean') {
    "$file same=$((Get-FileHash (Join-Path $conformance $file)).Hash -eq (Get-FileHash "$spec\Conformance\$file").Hash)"
}
```

### `«R01-R18»`의 정리 문장

```lean
theorem «R01-R18» : ∀ input : F32Add.Input, F32Add.rel input (F32Add.model input)
```

### "커널을 바꾼 확인" 명령

`R01-A25`의 8~10 뒤에 돌린다(`$in`, `$out`을 그대로 쓴다).

```powershell
$mutant = Join-Path $work 'mutant'
New-Item -ItemType Directory -Force $mutant | Out-Null
Copy-Item "$root\adapters\opencl\adapter.cpp", "$root\adapters\opencl\build.cmd" $mutant
Edit-Source "$mutant\adapter.cpp" 'as_float(a[i]) + as_float(b[i])' 'as_float(a[i]) - as_float(b[i])'
& "$mutant\build.cmd"
"build.cmd exit=$LASTEXITCODE"
Invoke-Adapter $in "$work\mutant-out.txt" 1001 200 1000 "$mutant\build\opencl-adapter.exe"
& $oracle check $in "$work\mutant-out.txt" | Select-Object -Last 1
"check exit=$LASTEXITCODE"
```

### 입력 확인 스크립트

`-RequirePairs`는 원소가 256개 이상인 줄마다 경계값(±0, ±최소 비정규, ±최대 비정규, ±최대 유한, ±무한대, NaN)의 짝 121개가 모두 있는지 본다.

```powershell
param(
    [Parameter(Mandatory)][string]$Path,
    [Parameter(Mandatory)][int]$Count,
    [Parameter(Mandatory)][long]$MaxSize,
    [switch]$RequirePairs
)

$bytes = [IO.File]::ReadAllBytes((Resolve-Path $Path))
$text = [Text.Encoding]::UTF8.GetString($bytes)
$lines = @($text.TrimEnd("`n").Split("`n"))
$required = @(
    '00000000', '80000000', '00000001', '80000001', '007fffff', '807fffff',
    '7f7fffff', 'ff7fffff', '7f800000', 'ff800000'
)
$total = 0
$checked = 0
$fewest = 121
$overLimit = 0
foreach ($line in $lines) {
    $parts = $line.Split(' ')
    $left = $parts[0].Split(':')[1]
    $right = $parts[1].Split(':')[1]
    $elements = $left.Length / 8
    $total += $elements
    if ($elements -gt $MaxSize) { $overLimit++ }
    if ($elements -lt 256) { continue }
    $checked++
    $seen = [Collections.Generic.HashSet[string]]::new()
    for ($i = 0; $i -lt $elements; $i++) {
        $pair = foreach ($word in $left.Substring(8 * $i, 8), $right.Substring(8 * $i, 8)) {
            if ($required -contains $word) { $word; continue }
            $value = [Convert]::ToUInt32($word, 16)
            if (($value -band 0x7f800000) -eq 0x7f800000 -and ($value -band 0x007fffff) -ne 0) { 'nan' } else { $null }
        }
        if (@($pair).Count -eq 2 -and $pair[0] -and $pair[1]) { [void]$seen.Add("$($pair[0]) $($pair[1])") }
        if ($seen.Count -eq 121) { break }
    }
    if ($seen.Count -lt $fewest) { $fewest = $seen.Count }
}
"lines=$($lines.Count) expected=$Count overLimit=$overLimit elements=$total checked256=$checked fewestPairs=$fewest"
if ($lines.Count -ne $Count -or $overLimit -ne 0) { exit 1 }
if ($RequirePairs -and ($checked -eq 0 -or $fewest -ne 121)) { exit 1 }
exit 0
```

### 실패 확인 스크립트

```powershell
param(
    [Parameter(Mandatory)][string]$Adapter,
    [Parameter(Mandatory)][string]$Oracle
)

$folder = Join-Path ([IO.Path]::GetTempPath()) "adapter-cases-$PID"
New-Item -ItemType Directory -Force $folder | Out-Null
$good = Join-Path $folder 'good.txt'
cmd /c "`"$Oracle`" gen 11 3 300 > `"$good`""
$broken = Join-Path $folder 'broken.txt'
$lines = [IO.File]::ReadAllLines($good)
[IO.File]::WriteAllText($broken, "$($lines[0])`nnot a tensor`n$($lines[2])`n")
$out = Join-Path $folder 'out.txt'
$record = "$out.run.json"
$failures = 0

function Test-Failure([string]$label, [string[]]$arguments, [switch]$RecordIsFolder) {
    Set-Content -Path $out -Value 'stale'
    if (Test-Path $record) { Remove-Item -Recurse -Force $record }
    if ($RecordIsFolder) {
        New-Item -ItemType Directory $record | Out-Null
        Set-Content -Path (Join-Path $record 'keep') -Value 'keep'
    }
    else { Set-Content -Path $record -Value 'stale' }
    $message = @(& $Adapter @arguments 2>&1 | ForEach-Object { "$_" }) -join ' '
    $code = $LASTEXITCODE
    $left = @($out, $record) | Where-Object { Test-Path $_ -PathType Leaf }
    if ($code -eq 0 -or -not $message.Trim() -or $left) {
        $script:failures++
        "FAIL $label : exit=$code message=[$message] left=[$left]"
    }
    else { "ok $label : exit=$code $message" }
}

$values = @('--seed', '11', '--count', '3', '--max-size', '300')
Test-Failure 'unknown operation' (@('f32-mul') + $values + @($good, $out))
Test-Failure 'seed not a number' @('f32-add', '--seed', 'x', '--count', '3', '--max-size', '300', $good, $out)
Test-Failure 'no input file' (@('f32-add') + $values + @((Join-Path $folder 'none.txt'), $out))
Test-Failure 'unreadable second line' (@('f32-add') + $values + @($broken, $out))
Test-Failure 'count differs' @('f32-add', '--seed', '11', '--count', '5', '--max-size', '300', $good, $out)
Test-Failure 'record cannot be written' (@('f32-add') + $values + @($good, $out)) -RecordIsFolder

# 인자의 수나 자리가 다른 호출은 어느 것이 출력 파일인지 알 수 없으므로 어떤 파일도 지우거나 쓰지 않아야 한다.
function Get-Files {
    @(Get-ChildItem $folder -Recurse -File | Sort-Object FullName |
        ForEach-Object { "$($_.FullName) $($_.LastWriteTimeUtc.Ticks) $((Get-FileHash $_.FullName).Hash)" }) -join "`n"
}

function Test-Untouched([string]$label, [string[]]$arguments) {
    if (Test-Path $record) { Remove-Item -Recurse -Force $record }
    Set-Content -Path $out -Value 'stale'
    Set-Content -Path $record -Value 'stale'
    $before = Get-Files
    Push-Location $folder
    $message = @(& $Adapter @arguments 2>&1 | ForEach-Object { "$_" }) -join ' '
    $code = $LASTEXITCODE
    Pop-Location
    $same = (Get-Files) -ceq $before
    if ($code -eq 0 -or -not $message.Trim() -or -not $same) {
        $script:failures++
        "FAIL $label : exit=$code message=[$message] untouched=$same"
    }
    else { "ok $label : exit=$code $message" }
}

Test-Untouched 'output argument missing' (@('f32-add') + $values + @($good))
Test-Untouched 'extra argument' (@('f32-add') + $values + @($good, $out, $broken))
Test-Untouched 'seed and count swapped' @('f32-add', '--count', '3', '--seed', '11', '--max-size', '300', $good, $out)
Test-Untouched 'files before settings' (@('f32-add', $good, $out) + $values)

Remove-Item -Recurse -Force $folder
"failures=$failures"
if ($failures -ne 0) { exit 1 }
exit 0
```

끝나면 `Set-Location $root` 뒤 `Remove-Item -Recurse -Force $work`로 지운다.

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`(영어 식별자, 주석), `workflow/ownership-design.md`(OpenCL 객체는 만든 곳의 수명에 묶어 풀고, 실패는 한 곳에서 처리한다), `workflow/repository-content.md`(빌드 결과와 이 PC의 경로는 커밋하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[conformance-core/T01_04] #1`)
- 충돌: 없음
