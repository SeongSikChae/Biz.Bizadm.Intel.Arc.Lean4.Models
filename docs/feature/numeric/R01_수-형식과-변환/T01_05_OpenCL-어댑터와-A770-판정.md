---
출처: R01-R10, R01-R19, R01-R20, R01-R21, R01-R22, R01-R26, D01_06, D01_09, D01_10, D01_11, D01_12
상태: 끝남
태스크 검토: 끝남(5회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_05 OpenCL 어댑터와 A770 판정

OpenCL 어댑터에 `convert`를 더해 `C01-E3`의 OpenCL 사례를 A770에서 실행하고 `R01-R10`을 판정한다. 선행 태스크는 `T01_01`~`T01_04`다. OpenCL 경로에는 `C01-E5`의 사례가 없다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R10`, `R01-R19`~`R01-R22`, `R01-R26`
- 수용 기준: `R01-A13`, `R01-A25`~`R01-A28`, `R01-A31`, `R01-A33`, `R01-A35`
- 결정: `D01_06`, `D01_09`, `D01_11`, `D01_12`
- 계약: `C01-E3`의 OpenCL 표, `C01-E4`, `C01-I1`, `C00-I4`, `C00-E7`
- 태스크: `T01_04` "판정 입력의 값", `conformance-core`의 `T01_04` "검증 방법"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`

## 고칠 파일

- `adapters/opencl/adapter.cpp`: `convert`를 더한다. `f32-add`의 동작은 바꾸지 않는다
- `adapters/opencl/build.cmd`: 빌드에 필요한 것이 늘면 고친다
- `docs/feature/conformance-core/R00_원칙과_전체구조/C00_계약.md`: `C00-E7`의 "코드"(검증 뒤)
- 이 스펙의 `D01_06`, `D01_09`, `D01_12`: "코드" 절(검증 뒤)

## 할 일

### 단계 1: `convert` 연산 (`R01-R10`, `R01-R19`, `C01-I1`)
- 입력 줄(`<사례> <텐서>`)마다 그 사례의 연산을 A770의 커널로 실행하고 결과 텐서 한 줄을 쓴다. 사례 이름과 부르는 내장 함수·빌드 설정의 대응은 소스의 표 한 곳에 둔다. 표에 없는 이름은 실패다.
- `-daz` 사례의 커널만 `-cl-denorms-are-zero`로 빌드한다(`C01-E3`). 같은 설정의 커널은 한 번만 빌드한다.
- 논리값 결과는 8비트이고 참이 1이다. `bf16` 변환은 `cl_intel_bfloat16_conversions`의 함수를 쓴다.
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`(`C01-I1`), `buildOptions`는 커널 컴파일러에 넘긴 설정 모두(`C00-E7`), 나머지 필드는 `f32-add`와 같은 방법으로 읽는다.

확인: `adapters\opencl\build.cmd`가 종료 0이고, 상한 300의 `R01-R10` 입력 4줄을 실행해 `oracle-R01-R10 check`가 종료 0이다. 새 PowerShell에서 `conformance-core`의 `T01_04` "검증 방법"의 "공통 준비", "호출 모양 확인", "기록 확인"을 돌려 `adapter exit=0`, `check exit=0`, `bom=False`, 나머지 판정 줄이 `True`, `literals=0`이다(`f32-add`가 그대로인지).

### 단계 2: 판정 입력으로 A770 판정
- "검증 방법"의 "경로 공통 판정 절차"와 `R01-A13`의 순서를 돌린다.

확인: `check exit=0`이다.

### 단계 3: ggml 형식 정의 대조 (`D01_11`)
- ggml의 `include/ggml.h`, `src/ggml.c`, `src/ggml-impl.h`(`https://raw.githubusercontent.com/ggml-org/llama.cpp/master/ggml/`)에서 `F32`, `F16`, `BF16`, `I8`, `I16`, `I32`, `I64`, `F64`의 비트 뜻이 `C01-E1`과 같은지 읽고, 읽은 커밋을 남긴다.

확인: 형식마다 같은 곳(파일과 함수·정의)이 적혀 있다.

## 위험

- 판정에서 불일치가 나오면 분류 프로그램과 관찰 프로그램으로 원인을 가린다(`R01-R22`).
  - 어댑터나 모형이 `C01`·`C00`과 어긋나면 고치고 다시 판정한다.
  - A770이 규격을 어긴 것이면 `C01` 호환 규칙대로 그 입력의 범위를 `C01-E5`와 `Numeric/Cases.lean`에 더하고, `Tests/ExpectedCases.lean`을 맞추고, `T01_03`·`T01_04`의 시험과 판정을 다시 돌린다. 재현 입력과 결과를 검증 보고서에 남긴다(`D01_10`).
  - 규격이 정하지 않은 것을 규칙이 요구한 것이면 규칙을 고치지 말고 멈춰 보고한다(`C01` 호환 규칙: 결정 문서가 필요하다).
- 원소 수 상한이 2,000,000이라 입력 파일이 수백 MB다. 어댑터가 메모리를 넘기면 줄 단위로 읽는다.

## 검증 방법

### 경로 공통 판정 절차

`T01_05`~`T01_11`이 쓴다. `T01_01` "검증 방법"의 "공통 준비"와 `T01_03` "검증 방법"의 "공통 준비"를 돌린 뒤 아래를 돌린다. `$spec`에 있던 위치는 저장소 최상위로 되돌리지 않아도 된다.

```powershell
$work = Join-Path $env:TEMP "numeric-run-$PID"
New-Item -ItemType Directory -Force $work | Out-Null
$bin = "$spec\.lake\build\bin"
function Invoke-Judgement([string]$Requirement, [string]$Program, [string]$Operation, [long]$Seed, [long]$Count, [long]$MaxSize) {
    Invoke-Build "oracle-$Requirement" "diagnose-$Requirement" test-inputs observe-conversion
    $in = "$work\$Requirement-in.txt"
    cmd /c "`"$bin\oracle-$Requirement.exe`" gen $Seed $Count $MaxSize > `"$in`""
    "gen exit=$LASTEXITCODE"
    & "$bin\test-inputs.exe" $Requirement $in
    "inputs exit=$LASTEXITCODE"
    $hashes = foreach ($run in 1..3) {
        $out = "$work\$Requirement-out$run.txt"
        Remove-Item $out, "$out.run.json" -ErrorAction SilentlyContinue
        & $Program $Operation --seed $Seed --count $Count --max-size $MaxSize $in $out | Out-Host
        Write-Host "adapter run $run exit=$LASTEXITCODE"
        if (Test-Path $out) { (Get-FileHash $out).Hash } else { "missing $run" }
    }
    "identical=$(@($hashes | Sort-Object -Unique).Count -eq 1)"
    $first = "$work\$Requirement-out1.txt"
    & "$bin\oracle-$Requirement.exe" check $in $first | Select-Object -Last 1
    "check exit=$LASTEXITCODE"
    & "$bin\diagnose-$Requirement.exe" $in $first 20
    "diagnose exit=$LASTEXITCODE"
    & "$bin\observe-conversion.exe" $Requirement $in $first case
    "observe exit=$LASTEXITCODE"
}
function Test-Record([string]$Output, [long]$Seed, [long]$Count, [long]$MaxSize, [string]$Rounding, [string]$Subnormal, [string]$BuildOptions = '') {
    $gpu = Get-CimInstance Win32_VideoController | Where-Object Name -Like '*A770*'
    $record = Get-Content -Raw "$Output.run.json" | ConvertFrom-Json
    $record | ConvertTo-Json -Depth 4
    "device=$($record.device -ceq $gpu.Name) driver=$([bool]$record.driver -and $gpu.DriverVersion.EndsWith($record.driver))"
    $roles = @($record.compilers | Where-Object { $_.name -and $_.version }).role
    "compilers=$($roles -contains 'host' -and $roles -contains 'kernel') libraries=$(@($record.libraries | Where-Object { -not ($_.name -and $_.version) }).Count -eq 0)"
    "settings=$($record.roundingMode -ceq $Rounding -and $record.subnormalMode -ceq $Subnormal)"
    "input=$($record.seed -eq $Seed -and $record.count -eq $Count -and $record.maxSize -eq $MaxSize)"
    "buildOptions=$($record.buildOptions -ceq $BuildOptions)"
}
function Test-Shape([string]$Requirement, [string]$Program, [string]$Operation, [string]$Rounding, [string]$Subnormal, [string]$BuildOptions = '') {
    $in = "$work\shape-in.txt"
    cmd /c "`"$bin\oracle-$Requirement.exe`" gen 11 4 300 > `"$in`""
    [IO.File]::WriteAllText($in, [IO.File]::ReadAllText($in).Replace("`r`n", "`n").Replace("`n", "`r`n"))
    $out = "$work\shape-out.txt"
    Remove-Item $out, "$out.run.json" -ErrorAction SilentlyContinue
    & $Program $Operation --seed 11 --count 4 --max-size 300 $in $out
    "adapter exit=$LASTEXITCODE"
    $bytes = [IO.File]::ReadAllBytes($out)
    "lines=$([IO.File]::ReadAllLines($out).Count -eq 4) bom=$($bytes[0] -eq 0xEF -and $bytes[1] -eq 0xBB)"
    & "$bin\oracle-$Requirement.exe" check $in $out | Select-Object -Last 1
    "check exit=$LASTEXITCODE"
    Test-Record $out 11 4 300 $Rounding $Subnormal $BuildOptions
}
function Test-Failures([string]$Requirement, [string]$Program, [string]$Operation) {
    $good = "$work\good.txt"
    cmd /c "`"$bin\oracle-$Requirement.exe`" gen 11 3 300 > `"$good`""
    & "$work\check-adapter-failures.ps1" -Adapter $Program -Operation $Operation -Good $good -UnknownLine 'f32-nothing 32[1]:3f800000'
    "failures exit=$LASTEXITCODE"
}
function Invoke-Defects([string]$Requirement, [string]$Program, [string]$Operation, [long]$MaxSize) {
    Invoke-Build generate-known-defects "oracle-$Requirement" "diagnose-$Requirement"
    $in = "$work\$Requirement-defects.txt"
    cmd /c "`"$bin\generate-known-defects.exe`" $Requirement 1 $MaxSize > `"$in`""
    $lines = [IO.File]::ReadAllLines($in)
    "lines=$($lines.Count)"
    $outputs = @(1..3 | ForEach-Object { "$work\$Requirement-defects-out$_.txt" })
    foreach ($out in $outputs) {
        Remove-Item $out, "$out.run.json" -ErrorAction SilentlyContinue
        & $Program $Operation --seed 1 --count $lines.Count --max-size $MaxSize $in $out
        "adapter exit=$LASTEXITCODE output=$(Split-Path $out -Leaf)"
        & "$bin\oracle-$Requirement.exe" check $in $out | Select-Object -Last 1
        "check exit=$LASTEXITCODE"
        $report = @(& "$bin\diagnose-$Requirement.exe" $in $out 1000000)
        $report[-1]
        $byLine = @{}
        foreach ($line in $report | Where-Object { $_ -like 'mismatch line*' }) {
            $byLine[[int]($line -split ' ')[2]] += @($line)
        }
        for ($i = 1; $i -le $lines.Count; $i++) {
            $found = @($byLine[$i] | Where-Object { $_ })
            "$($lines[$i - 1].Split(' ')[0]) mismatch=$($found.Count) first=$($found | Select-Object -First 3)"
        }
    }
    $hashes = @($outputs | ForEach-Object { if (Test-Path $_) { (Get-FileHash $_).Hash } else { "missing $_" } })
    "identical=$(@($hashes | Sort-Object -Unique).Count -eq 1)"
    Show-Differences $lines $outputs
    Get-Content -Raw "$($outputs[0]).run.json"
}
function Show-Differences([string[]]$Lines, [string[]]$Outputs) {
    $texts = @($Outputs | ForEach-Object { , [IO.File]::ReadAllLines($_) })
    for ($i = 0; $i -lt $Lines.Count; $i++) {
        $versions = @($texts | ForEach-Object { $_[$i] })
        if (@($versions | Sort-Object -Unique).Count -eq 1) { continue }
        $digits = [int]($versions[0].Split('[')[0]) / 4
        $bodies = @($versions | ForEach-Object { $_.Split(':')[1] })
        $elements = @(for ($e = 0; $e * $digits -lt $bodies[0].Length; $e++) {
            $bits = @($bodies | ForEach-Object { $_.Substring($e * $digits, $digits) })
            if (@($bits | Sort-Object -Unique).Count -gt 1) { "[$e]=$($bits -join '/')" }
        })
        "differs line=$($i + 1) case=$($Lines[$i].Split(' ')[0]) elements=$($elements.Count) first=$($elements | Select-Object -First 3)"
    }
}
```

아래를 `$work\check-adapter-failures.ps1`로 저장한다.

```powershell
param(
    [Parameter(Mandatory)][string]$Adapter,
    [Parameter(Mandatory)][string]$Operation,
    [Parameter(Mandatory)][string]$Good,
    [Parameter(Mandatory)][string]$UnknownLine
)

$folder = Join-Path ([IO.Path]::GetTempPath()) "adapter-cases-$PID"
New-Item -ItemType Directory -Force $folder | Out-Null
$lines = [IO.File]::ReadAllLines($Good)
$count = $lines.Count
$broken = Join-Path $folder 'broken.txt'
[IO.File]::WriteAllText($broken, ((@('not a case') + $lines[1..($count - 1)]) -join "`n") + "`n")
$unknown = Join-Path $folder 'unknown.txt'
[IO.File]::WriteAllText($unknown, ((@($UnknownLine) + $lines[1..($count - 1)]) -join "`n") + "`n")
$out = Join-Path $folder 'out.txt'
$record = "$out.run.json"
$failures = 0
$values = @('--seed', '1', '--count', "$count", '--max-size', '300')

function Test-Failure([string]$Label, [string[]]$Arguments, [switch]$RecordIsFolder) {
    if (Test-Path $record) { Remove-Item -Recurse -Force $record }
    Set-Content -Path $out -Value 'stale'
    if ($RecordIsFolder) {
        New-Item -ItemType Directory $record | Out-Null
        Set-Content -Path (Join-Path $record 'keep') -Value 'keep'
    }
    else { Set-Content -Path $record -Value 'stale' }
    $message = @(& $Adapter @Arguments 2>&1 | ForEach-Object { "$_" }) -join ' '
    $code = $LASTEXITCODE
    $left = @($out, $record) | Where-Object { Test-Path $_ -PathType Leaf }
    if ($code -eq 0 -or -not $message.Trim() -or $left) {
        $script:failures++
        "FAIL $Label : exit=$code message=[$message] left=[$left]"
    }
    else { "ok $Label : exit=$code $message" }
}

function Get-Snapshot {
    @(Get-ChildItem $folder -Recurse -File | Sort-Object FullName |
        ForEach-Object { "$($_.FullName) $($_.LastWriteTimeUtc.Ticks) $((Get-FileHash $_.FullName).Hash)" }) -join "`n"
}

# A call of the wrong shape does not say which file is the output, so no file may change.
function Test-Untouched([string]$Label, [string[]]$Arguments) {
    if (Test-Path $record) { Remove-Item -Recurse -Force $record }
    Set-Content -Path $out -Value 'stale'
    Set-Content -Path $record -Value 'stale'
    $before = Get-Snapshot
    Push-Location $folder
    $message = @(& $Adapter @Arguments 2>&1 | ForEach-Object { "$_" }) -join ' '
    $code = $LASTEXITCODE
    Pop-Location
    $same = (Get-Snapshot) -ceq $before
    if ($code -eq 0 -or -not $message.Trim() -or -not $same) {
        $script:failures++
        "FAIL $Label : exit=$code message=[$message] untouched=$same"
    }
    else { "ok $Label : exit=$code $message" }
}

Test-Failure 'unknown operation' (@('none') + $values + @($Good, $out))
Test-Failure 'seed not a number' @($Operation, '--seed', 'x', '--count', "$count", '--max-size', '300', $Good, $out)
Test-Failure 'no input file' (@($Operation) + $values + @((Join-Path $folder 'none.txt'), $out))
Test-Failure 'unreadable line' (@($Operation) + $values + @($broken, $out))
Test-Failure 'unknown case' (@($Operation) + $values + @($unknown, $out))
Test-Failure 'count differs' @($Operation, '--seed', '1', '--count', "$($count + 1)", '--max-size', '300', $Good, $out)
Test-Failure 'record cannot be written' (@($Operation) + $values + @($Good, $out)) -RecordIsFolder
Test-Untouched 'output argument missing' (@($Operation) + $values + @($Good))
Test-Untouched 'extra argument' (@($Operation) + $values + @($Good, $out, $broken))
Test-Untouched 'seed and count swapped' @($Operation, '--count', "$count", '--seed', '1', '--max-size', '300', $Good, $out)
Test-Untouched 'files before settings' (@($Operation, $Good, $out) + $values)

Remove-Item -Recurse -Force $folder
"failures=$failures"
if ($failures -ne 0) { exit 1 }
exit 0
```

끝나면 `Remove-Item -Recurse -Force $work` 뒤 `Set-Location $root`를 돌린다.

`R01-A25`~`R01-A28`, `R01-A31`, `R01-A35`는 모든 경로가 되어야 기준 전체가 통과다. `T01_05`~`T01_11`은 자기 경로의 몫을 판정하고, 전체 판정과 스펙 "최신 검증"은 `T01_12`가 한다.

### 표

이 태스크의 값: `$adapter = "$root\adapters\opencl\build\opencl-adapter.exe"`. 먼저 `& "$root\adapters\opencl\build.cmd"`(종료 0)를 돌린다.

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A13` | 실행 | `«R01-R10»`, 연결 검사, A770 출력 | 공통 절차. A770 | 1. `Test-Match R01-R10` <br>2. `Invoke-Judgement R01-R10 $adapter convert 41 256 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, 연결 검사가 실패하지 않으며(`link exit=0`), 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 공통 절차 | 1. `Test-Shape R01-R10 $adapter convert unspecified unspecified '-cl-denorms-are-zero'` <br>2. `Test-Failures R01-R10 $adapter convert` <br>3. `adapter.cpp`에서 기록의 `buildOptions`를 만드는 곳을 읽는다 | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, `device`·`driver`·`compilers`·`libraries`·`settings`·`input`·`buildOptions`가 모두 `True`. 2: 열한 경우가 모두 `ok`, `failures=0`. 3: `buildOptions`의 글이 `clBuildProgram`에 넘긴 것에서 나온다 |
| `R01-A26` | 직접 호출 | 실행 기록과 장치 선택 | 공통 절차 | 1. `Test-Shape`의 기록을 본다 <br>2. `adapter.cpp`에서 장치를 고르는 곳을 읽는다 | 1의 `device`가 A770 이름이고 `driver=True`. 2에서 GPU 유형의 A770만 고르고, 없으면 실패하며, 커널은 그 장치의 큐에서만 실행한다. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산의 대응 | 공통 절차 | 1. `Test-Failures`의 `unknown case` 줄 <br>2. `adapter.cpp`의 대응 표를 `C01-E3`의 OpenCL 표와 행마다 견준다 | 1이 `ok`. 2에서 표의 이름이 181개이고 행마다 함수와 빌드 설정이 "실행하는 것"과 같다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A13`의 2 | 그 실행의 `identical` 줄 | `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A13`의 2 | 그 실행의 `diagnose` 출력 | 보고서에 `mismatch=0`이 적혀 있거나, 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거(규격의 위치나 고친 곳)가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상인 사례 | `R01-A13`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다. `-daz` 사례와 NaN·범위 밖 입력이 있는 사례가 여기 든다 |
| `R01-A33` | 직접 호출 | OpenCL이 판정하는 행 | `R01-A13`의 2 | 1. 판정 결과를 행 `F32`, `F16`, `BF16`, `I8`, `I16`, `I32`, `I64`, `cl_intel_bfloat16_conversions`마다 적는다 <br>2. `F64`는 실행하지 못한 이유(`D01_11`의 전제)를 적는다 <br>3. 단계 3의 ggml 대조를 적는다 | 아홉 행마다 결과나 이유가 보고서에 있다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`(OpenCL 객체는 만든 곳의 수명에 묶어 풀고, 실패는 한 곳에서 처리한다), `workflow/repository-content.md`(빌드 결과와 이 PC의 경로는 커밋하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_05] #2`)
- 충돌: 없음
