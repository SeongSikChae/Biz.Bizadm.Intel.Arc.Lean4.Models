---
출처: R01-R9, R01-R15, R01-R18, R01-R19, R01-R20, R01-R21, R01-R22, R01-R23, R01-R25, R01-R26, D01_05, D01_09, D01_10, D01_12, D01_13, D01_15
상태: 끝남
태스크 검토: 끝남(6회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_11 OpenVINO 어댑터와 A770 판정

OpenVINO 어댑터로 `C01-E3`의 `Convert`·`ConvertLike` 사례를 A770에서 실행해 `R01-R15`를 판정하고, `C01-E5`의 `R01-R15` 입력을 따로 판정한다. 2026-12-25의 의도 변경(`D01_09`, `D01_10`)에 맞춰 사례 표 시험, 결함 입력 프로그램, 어댑터를 고치고, 그 변경으로 확인이 풀린 수용 기준(`R01-A11`, `R01-A21`~`R01-A23`, `R01-A29`)을 다시 확인한다. 선행 태스크는 `T01_01`~`T01_05`(`T01_05`의 "경로 공통 판정 절차"를 쓴다)다. `T01_03`의 사례 표 시험과 `T01_04`의 입력 확인·결함 입력에 남은 일을 이어받는다. 다른 경로의 어댑터 태스크(`T01_06`~`T01_10`)와는 서로 기대지 않는다.

`C01-E3`의 OpenVINO 사례에는 원본이나 결과가 `u64`인 짝이 없고(`D01_09`), `C01-E5`의 `R01-R15` 사례는 `f32-s64`와 `f32-s64-like`다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R9`, `R01-R15`, `R01-R18`~`R01-R23`, `R01-R25`, `R01-R26`
- 수용 기준: `R01-A11`, `R01-A12`, `R01-A18`, `R01-A21`~`R01-A33`, `R01-A35`와 요구사항 문서의 수용 기준 표 아래 "허락하지 않았으면" 문장
- 결정: `D01_05`, `D01_09`, `D01_10`, `D01_12`, `D01_13`, `D01_15`
- 계약: `C01-E3`의 OpenVINO 표, `C01-E4`, `C01-E5`, `C01-E7`, `C01-I1`, `C01-I2`, `C00-E5`, `C00-E7`, `C00-I4`
- 태스크: `T01_03` "할 일" 단계 2와 "공통 준비", `T01_04` "판정 입력의 값"과 "공통 준비", `T01_05` "경로 공통 판정 절차"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`
- 규격: OpenVINO `Convert-1`, `ConvertLike-1` 연산 명세(`D01_05`의 전제에 주소)

## 고칠 파일

- `spec-lean/Tests/ExpectedCases.lean`: OpenVINO의 기대 표를 `C01-E3`·`C01-E5`에 맞춘다
- `spec-lean/Tests/CaseTable.lean`: `binary32` 경계값에 새 결함 범위의 끝을 더한다
- `spec-lean/KnownDefects/Main.lean`: `R01-R15`를 더한다(`C01-I2`)
- `adapters/openvino/adapter.cpp`: `u64`를 빼고 실행 그래프의 경계 형식을 확인한다
- `adapters/openvino/build.cmd`, `.gitignore`: 새 파일(이미 만들어져 있고 커밋 전이다)
- `docs/feature/conformance-core/R00_원칙과_전체구조/C00_계약.md`: `C00-E7`의 "코드"에 OpenVINO 어댑터를 더한다(검증 뒤)
- 이 스펙의 `D01_09`, `D01_12`: "코드" 절(검증 뒤)

`spec-lean/Numeric/`의 `Relation.lean`, `Cases.lean`은 의도 변경을 반영할 때 이미 새 계약에 맞췄다.

## 확인한 환경

- 설치: 2026-12-24에 사용자가 내려받기와 설치를 허락했다. 공식 Windows 아카이브 `https://storage.openvinotoolkit.org/repositories/openvino/packages/2026.5.1/windows/openvino_toolkit_windows_2026.5.1.23908.ab249a03430_x86_64.zip`(Apache-2.0)을 저장소 밖에 풀었다. 실행에서 읽은 버전은 `2026.5.1-23908-ab249a03430`이다. 실행에 필요한 DLL은 그 폴더의 `runtime\bin\intel64\Release`와 `runtime\3rdparty\tbb\bin`에 있다.
- 지금의 `adapters/openvino/`는 `u64`가 든 180사례의 표를 갖고 실행 그래프의 형식은 보지 않는다. A770(드라이버 32.0.101.9261)에서 180사례의 판정 입력을 돌렸을 때 불일치는 `u64`가 든 줄과 `f32-s64`, `f32-s64-like` 줄에만 있었다. 144사례의 판정 입력(상한 2,000,000)은 아직 A770에서 돌리지 않았다.
- 같은 장치의 `FULL_DEVICE_NAME`은 `Intel(R) Arc(TM) A770 Graphics (dGPU)`다. 드라이버 버전을 내는 공개 속성은 태그 `2026.5.1`의 GPU 플러그인 [`plugin.cpp`](https://raw.githubusercontent.com/openvinotoolkit/openvino/2026.5.1/src/plugins/intel_gpu/src/plugin/plugin.cpp)와 [`intel_gpu/properties.hpp`](https://raw.githubusercontent.com/openvinotoolkit/openvino/2026.5.1/src/inference/include/openvino/runtime/intel_gpu/properties.hpp)에서 찾지 못했다(`driver_version` 검색).
- 2026-12-25 진단(저장소 밖 사본에서 아래 단계 2와 단계 3의 경계 확인을 해 봄):
  - `test-case-table`은 `cases=731 mismatches=0`이다. 지금의 `binary32` 경계값(지수 칸 0, 1, 126~128, 254, 255)으로는 `KnownDefect.Covers`가 아무 입력도 덮지 않거나 `-2^31`까지 덮게 바꿔도 통과했다. 지수 칸 157, 158, 189, 190을 더하면 두 경우 모두 어긋남으로 나왔다.
  - 여덟 경로 판정 입력의 `test-inputs`가 "검증 방법" `R01-A21`~`R01-A24` 줄의 값과 같았다. `R01-R15`의 입력에 `u64` 사례는 없었다.
  - `R01-R15`의 결함 입력은 상한 30,000에서 두 줄, 줄마다 30,000원소(음수 5,424)다. 상한 3,000의 입력에는 음수가 없다. 30,000의 입력으로 `Invoke-Defects`를 돌리면 세 번의 출력이 같고 두 줄의 모든 원소가 불일치였으며 약 1분 걸렸다. `observe-conversion`은 `multi=0`이었다(상한 100).
  - 경계 형식 확인을 넣은 어댑터 사본은 144사례를 모두 담은 256줄(상한 300)에서 모든 줄의 실행 그래프 형식이 사례와 같았고 `check`가 종료 0이었다. `u64`를 남긴 사본은 `u64-f32`, `f32-u64`, `s8-u64-like` 줄에서 실패했다.

## 할 일

### 단계 0: 설치 허락(`D01_09`) — 끝남
- 2026-12-24에 사용자가 허락했다. 그래서 `R01-R23`과 `R01-A32`의 허락이 없는 갈래는 해당이 없고, `R01-A25`~`R01-A28`과 `R01-A35`는 OpenVINO를 넣어 판정한다.

확인: 검증 보고서에 허락한 날짜가 있다.

### 단계 1: 실행 환경 — 설치 끝남
- 배포본의 위치는 `OPENVINO_ROOT` 환경 변수(호출 프로세스에만)로 `build.cmd`와 실행에 알린다. 변수가 없으면 `build.cmd`는 실패한다. 사용자 프로필의 환경 변수는 바꾸지 않는다.

확인: `git status`에 아카이브의 파일이 없고, 배포본의 버전이 검증 보고서에 있다.

### 단계 2: 사례 표 시험과 결함 입력 (`R01-R9`, `R01-R18`, `R01-R21`, `R01-R25`, `C01-E3`, `C01-E5`, `C01-I2`)
- `Tests/ExpectedCases.lean`의 `openVINO`: 원본과 결과에서 `u64`를 빼고, `f32-s64`와 `f32-s64-like`에 `C01-E5`의 결함 범위를 단다. 결함 입력의 식은 시험 파일이 `binary32` 비트의 범위로 따로 적고 `KnownDefect.Covers`와 `Numeric/Cases.lean`의 함수를 부르지 않는다.
- `Tests/CaseTable.lean`의 `floatBoundaryPatterns`: 지수 칸에 157, 158, 189, 190을 더한다.
- `KnownDefects/Main.lean`의 `casesWithDefects`에 `R01-R15`를 더한다. `Numeric/Generator.lean`은 고치지 않는다.

확인: `test-case-table`이 `cases=731 mismatches=0`이고, `generate-known-defects R01-R15 1 30000`이 2줄을 쓰며 `test-inputs --defects R01-R15`가 `cases=2 missing=0 outside=0`이다.

### 단계 3: `convert` 연산 (`R01-R15`, `R01-R19`, `C01-I1`)
- 어댑터 호출 모양과 실패 조건은 `C00-I4`, `C01-I1`이다. 실행 기록의 `device`와 `driver`는 이름에 `A770`이 든 OpenCL GPU 장치의 `CL_DEVICE_NAME`, `CL_DRIVER_VERSION`에서 읽는다(OpenCL 어댑터와 같은 방법). `ov::Core`의 `GPU` 장치의 `FULL_DEVICE_NAME`이 그 이름에 ` (dGPU)`를 붙인 글과 다르면 실패한다. 그 `FULL_DEVICE_NAME`은 표준 오류에 낸다(`R01-A26`). CPU로 컴파일하지 않는다.
- `build.cmd`는 `adapters/opencl/build.cmd`처럼 OpenCL 헤더와 `OpenCL.lib`를 쓴다.
- 사례마다 `Convert` 또는 `-like`면 `ConvertLike` 노드 하나짜리 모델을 만들어 컴파일하고 실행한다. 정밀도 힌트 같은 설정은 주지 않는다(`C01-E3`에 설정이 없다). 사례 이름과 연산·형식 짝의 대응은 소스의 표 한 곳에 둔다. 표에서 `u64`를 빼 144개로 한다(`D01_09`). 표에 없는 이름은 실패다.
- 컴파일한 모델마다 `EXECUTION_DEVICES`가 그 GPU 하나뿐인지 확인한다. 실행 그래프(`get_runtime_model`)에서 데이터 입력과 결과의 `outputPrecisions`를 읽어 사례의 원본·결과 형식과 다르면 실패한다(`R01-A26`. 다르면 그래프 밖의 변환이 A770에서 돌지 않는다, `D01_09`).
- 줄마다 표준 오류에 `input line <번호> (<사례>): EXECUTION_DEVICES <장치> Input:<형> Result:<형>` 한 줄을 낸다. `<형>`은 실행 그래프에서 읽은 글이다. `Result`는 실행 그래프에 둘 이상이면 모두 잇는다(`ConvertLike`는 둘이다).
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`다. `compilers`에는 `host`와 `kernel`을 적고 버전은 실행에서 읽는다(`C00-E7`). `libraries`에는 OpenVINO의 버전을 실행에서 읽어 넣는다.

확인: `adapters\openvino\build.cmd`가 종료 0이고, "검증 방법"의 `Test-Graph`가 `adapter exit=0`, `graphLines=256 names=144 bad=0`이며 그 출력의 `oracle-R01-R15 check`가 종료 0이고, `u64-f32` 줄이 든 입력이 실패한다.

### 단계 4: 판정 입력과 결함 입력으로 A770 판정 (`R01-R15`, `R01-R20`~`R01-R22`, `R01-R26`)
- "검증 방법"의 `R01-A18`의 순서와 `R01-A30`의 순서를 돌린다.

확인: 판정 입력은 `check exit=0`이다. 결함 입력은 판정한 값과 종료 코드가 남는다.

## 위험

- 결함 범위 밖에서 불일치가 나오면 `T01_05` "위험"의 첫 항목처럼 분류·관찰 프로그램으로 원인을 가린다. 설정을 더해 통과시키지 말고, 그 입력을 `C01-E5`나 `C01-E3`에 반영해야 하면 확인받은 계약을 바꾸는 일이므로 멈춰 보고한다(`workflow/spec-driven.md` 3절 3번).
- `ConvertLike` 모델은 실행 그래프에 `Input`이 둘일 수 있다. 데이터 입력은 모델의 첫 파라미터와 이름(`get_friendly_name`)이 같은 것이다. 이 모델의 텐서에는 이름이 없어 `compiled.input(0).get_any_name()`은 예외를 던진다(2026-12-25 진단).
- 커널 컴파일러의 버전을 실행에서 읽지 못하면 멈춰 보고한다.
- 결함 입력의 요약(`Invoke-Defects`)은 불일치가 많으면 원소 수의 제곱에 가깝게 느려진다. 그래서 결함 입력의 상한은 양수와 음수가 모두 드는 30,000으로 한다. 2,000,000(줄마다 53,266원소)은 5분 넘게 걸려도 끝나지 않았다(2026-12-25).

## 검증 방법

`T01_01`·`T01_03`의 "공통 준비"를 돌리고, `T01_04` "공통 준비"(여덟 경로의 `$results`를 만든다)와 `T01_05`의 "경로 공통 판정 절차"를 돌린 뒤 아래를 돌린다. `<…>`는 배포본을 푼 폴더다.

```powershell
$env:OPENVINO_ROOT = '<OpenVINO 2026.5.1 배포본 폴더>'
$env:PATH = "$env:OPENVINO_ROOT\runtime\bin\intel64\Release;$env:OPENVINO_ROOT\runtime\3rdparty\tbb\bin;$env:PATH"
& "$root\adapters\openvino\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\openvino\build\openvino-adapter.exe"

# 144 사례를 모두 담은 작은 입력을 실행해, 줄마다 실행 장치와 실행 그래프의 형식을 사례 이름과 견준다.
function Test-Graph([string]$Program) {
    $in = "$work\graph-in.txt"
    cmd /c "`"$bin\oracle-R01-R15.exe`" gen 45 256 300 > `"$in`""
    $report = @(& $Program convert --seed 45 --count 256 --max-size 300 $in "$work\graph-out.txt" 2>&1 | ForEach-Object { "$_" })
    "adapter exit=$LASTEXITCODE"
    $types = @{ f32 = 'f32'; f16 = 'f16'; s8 = 'i8'; u8 = 'u8'; s16 = 'i16'; u16 = 'u16'; s32 = 'i32'; u32 = 'u32'; s64 = 'i64' }
    $lines = @($report | Where-Object { $_ -match '^input line \d+ \([^)]*\): ' })
    $bad = @($lines | Where-Object {
        -not ($_ -match '^input line \d+ \(([a-z0-9]+)-([a-z0-9]+)(-like)?\): EXECUTION_DEVICES (\S+) Input:(\S+)((?: Result:\S+)+)$' -and
            $Matches[4] -like 'GPU*' -and $Matches[5] -ceq $types[$Matches[1]] -and
            @($Matches[6].Trim().Split(' ') | Where-Object { $_ -cne "Result:$($types[$Matches[2]])" }).Count -eq 0)
    })
    "graphLines=$($lines.Count) names=$(@($lines | ForEach-Object { [regex]::Match($_, '\((.+?)\):').Groups[1].Value } | Sort-Object -Unique).Count) bad=$($bad.Count)"
    $bad | Select-Object -First 3
}

# u64 사례 이름이 든 입력. Test-Failures 가 만든 $work\good.txt 를 쓴다.
function Test-Removed([string]$Program) {
    foreach ($line in 'u64-f32 64[1]:0000000000000001', 'f32-u64 32[1]:3f800000', 's8-u64-like 8[1]:01') {
        $result = & "$work\check-adapter-failures.ps1" -Adapter $Program -Operation convert -Good "$work\good.txt" -UnknownLine $line
        "$line :: $($result | Where-Object { $_ -match 'unknown case' }) :: $($result[-1])"
    }
}

# 결함 입력이 있는 네 요구사항의 결함 입력을 만들어 test-inputs 로 본다.
function Test-DefectInputs {
    foreach ($item in @(@('R01-R11', 3000), @('R01-R13', 400), @('R01-R14', 3000), @('R01-R15', 30000))) {
        $requirement, $maxSize = $item
        $file = "$work\$requirement-defects.txt"
        cmd /c "`"$bin\generate-known-defects.exe`" $requirement 1 $maxSize > `"$file`""
        "$requirement exit=$LASTEXITCODE lines=$([IO.File]::ReadAllLines($file).Count)"
        & "$bin\test-inputs.exe" --defects $requirement $file
        "check exit=$LASTEXITCODE"
    }
}
```

`R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명).

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A11` | 단위 테스트 | `test-case-table` | 공통 준비. 단계 2 뒤 | 1. `Tests/ExpectedCases.lean`의 OpenVINO 표를 `C01-E3`·`C01-E5`의 표와 견주고, `Numeric/Cases.lean`의 함수와 `KnownDefect.Covers`를 부르지 않는지 본다 <br>2. `Tests/CaseTable.lean`의 `floatBoundaryPatterns`에 지수 칸 157, 158, 189, 190이 있는지 본다 <br>3. `Invoke-Build test-case-table` <br>4. `& .\.lake\build\bin\test-case-table.exe`, `$LASTEXITCODE` | 1이 같다. 2에 넷 모두 있다. 3이 빌드 통과. 4가 `R01-R10 cases=181`, `R01-R11 cases=61`, `R01-R12 cases=90`, `R01-R13 cases=220`, `R01-R14 cases=22`, `R01-R15 cases=144`, `R01-R16 cases=8`, `R01-R17 cases=5`, `cases=731 mismatches=0`, 종료 0 |
| `R01-A12` | 실행 | 정리 `«R01-R10»`~`«R01-R17»`, 연결 검사(`Relation.lean`이 바뀌어 다시 본다) | 공통 준비 | `R01-R10`부터 `R01-R17`까지 `Test-Match <요구사항 ID>` | `T01_03` 검증 방법 `R01-A12`의 기대 결과와 같다 |
| `R01-A18` | 실행 | `«R01-R15»`, 연결 검사, A770 출력 | 공통 준비. 단계 2·3 뒤. A770 | 1. `Test-Match R01-R15` <br>2. `Invoke-Judgement R01-R15 $adapter convert 45 256 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A21` | 단위 테스트 | `test-inputs` | `T01_04` 공통 준비 | 1. `Tests/Inputs.lean`을 읽어 `Numeric/Generator.lean`을 부르지 않는지 본다 <br>2. `$results`에서 `gen exit`, `names=` 줄을 본다 | 1에서 부르는 곳이 없다. `gen exit`가 모두 0. `names=`와 `expected=`가 `R01-R10`부터 차례로 181, 61, 90, 220, 21, 144, 8, 5이고 `missing=0 extra=0` |
| `R01-A22` | 단위 테스트 | `test-inputs` | `T01_04` 공통 준비 | `$results`의 `allBits` 줄과 `constraints` 줄 | `cases=`가 차례로 73, 44, 45, 120, 8, 80, 0, 0이고 `missing=0`, `violations=0` |
| `R01-A23` | 단위 테스트 | `test-inputs` | `T01_04` 공통 준비 | `$results`의 `ties` 줄과 `inputs exit` | `pairs=`가 차례로 16, 6, 1, 2, 9, 2, 8, 8이고 `missing=0`. `inputs exit`가 모두 0 |
| `R01-A24` | 단위 테스트 | `test-inputs` | `T01_04` 공통 준비 | `$results`의 `integerEnds`, `integerTies` 줄 | `integerEnds cases=`가 차례로 80, 6, 36, 72, 0, 50, 0, 0, `integerTies cases=`가 8, 5, 8, 16, 0, 12, 0, 0이고 모두 `missing=0` |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 공통 준비. 단계 3 뒤 | 1. `Test-Shape R01-R15 $adapter convert unspecified unspecified` <br>2. `Test-Failures R01-R15 $adapter convert` | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 2: `failures=0` |
| `R01-A26` | 직접 호출 | 실행 장치와 실행 그래프의 형식 | `R01-A25`의 1 | 1. 그 실행의 `Test-Record` 출력과 표준 오류의 `FULL_DEVICE_NAME` 줄을 본다 <br>2. `Test-Graph $adapter` <br>3. `adapter.cpp`에서 장치를 고르는 곳, `EXECUTION_DEVICES`와 실행 그래프의 형식을 확인하는 곳, 출력 버퍼를 옮기는 곳을 읽는다 | 1: `device`가 A770 이름이고 `driver=True`, `FULL_DEVICE_NAME`이 그 이름에 ` (dGPU)`를 붙인 글이다. 2: `adapter exit=0`, `graphLines=256 names=144 bad=0`. 3: 장치와 형식 글이 컴파일한 모델에서 읽은 것이고, 어긋나면 실패하며, 출력 원소는 장치가 쓴 버퍼를 그대로 옮기고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산의 대응 | `R01-A25`의 2 | 1. `R01-A25`의 2의 `unknown case` 줄 <br>2. `Test-Removed $adapter` <br>3. 소스의 대응 표를 `C01-E3`의 OpenVINO 표와 견주고 모델을 만드는 곳을 읽는다 | 1이 `ok`. 2의 세 줄이 모두 `ok unknown case`이고 이유가 그 이름이 이 어댑터의 사례가 아니라는 것이며 `failures=0`. 3에서 표의 이름이 144개이고 `-like`만 `ConvertLike`, 나머지는 `Convert`이며 원본·결과 형식이 이름과 같고 설정을 주지 않는다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A18`의 2, `R01-A30` | 두 실행의 `identical` 줄 | 둘 다 `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A29` | 직접 호출 | `generate-known-defects` | 공통 준비. 단계 2 뒤 | 1. `Test-DefectInputs` <br>2. `& "$bin\generate-known-defects.exe" R01-R10 1 3000`, `$LASTEXITCODE` <br>3. `& "$bin\generate-known-defects.exe" R01-R15 x 3000`, `$LASTEXITCODE` | 1이 모두 `exit=0`이고 줄 수가 4, 50, 1, 2, `cases=`가 4, 50, 1, 2에 `missing=0 outside=0`, `check exit=0`. 2와 3이 종료 2이고 표준 출력에 줄이 없다 |
| `R01-A30` | 실행 | `C01-E5`의 `R01-R15` 줄 | 공통 준비. 단계 2·3 뒤. A770 | `Invoke-Defects R01-R15 $adapter convert 30000` | `lines=2`, 어댑터 세 번 `exit=0`, 실행마다 `check exit`와 사례별 `mismatch` 건수가 있다. 불일치면 입력·결과 비트, 장치, 드라이버, 라이브러리 버전과 `C01-E5`의 `observed`와 견준 것이 검증 보고서에 있다. `check exit=2`면 미확인. 2026-12-25 진단에서는 두 사례 모두 30,000원소 전부가 불일치였다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A18`의 2, `R01-A30` | 두 실행의 `diagnose` 출력 | 판정 입력은 `mismatch=0`이 적혀 있거나 불일치마다 원인과 근거가 있다. 결함 입력의 불일치는 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거(`D01_10`의 전제와 `C01-E2`의 규칙)가 있다. 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다 |
| `R01-A32` | 직접 호출 | 허락이 없을 때의 이유 | 해당 없음(허락받음) | 없음 | 해당 없음 |
| `R01-A33` | 직접 호출 | OpenVINO가 판정하는 행 | `R01-A18`의 2, `R01-A30` | 행 `Convert`, `ConvertLike`를 판정한 결과를 적는다 | 두 행의 판정 입력 결과와 결함 입력 결과가 보고서에 있고, `u64`가 든 36사례는 미확인과 그 이유(`D01_09`)가 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상이거나 아무 값이나 받는 사례 | `R01-A18`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다. 음수에서 부호 없는 정수로 가는 `ConvertLike`가 여기 든다. 결함 입력은 규칙이 결과를 하나만 받아 여기 들지 않는다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`(받은 아카이브와 이 PC의 경로를 커밋하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_11] #2`)
- 충돌: 없음
