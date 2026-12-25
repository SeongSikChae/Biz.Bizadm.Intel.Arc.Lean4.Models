---
출처: R01-R16, R01-R17, R01-R19, R01-R20, R01-R22, R01-R26, D01_07, D01_08, D01_12
상태: 끝남
태스크 검토: 끝남(5회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_07 oneDNN 확률 반올림과 fpmath 판정

oneDNN 어댑터에 `convert-stochastic`과 `fpmath`를 더해 A770에서 `R01-R16`, `R01-R17`을 판정한다. 선행 태스크는 `T01_01`~`T01_06`이다. `adapters/onednn/`과 빌드·실행 환경은 `T01_06`이 만든다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R16`, `R01-R17`, `R01-R19`, `R01-R20`, `R01-R22`, `R01-R26`
- 수용 기준: `R01-A19`, `R01-A20`, `R01-A25`~`R01-A28`, `R01-A31`, `R01-A33`, `R01-A35`
- 결정: `D01_07`, `D01_08`, `D01_12`
- 계약: `C01-E2`, `C01-E3`의 확률 반올림·`fpmath` 표, `C01-E4`, `C01-I1`, `C00-E5`, `C00-E7`
- 태스크: `T01_04` "판정 입력의 값", `T01_05` "경로 공통 판정 절차", `T01_06` "확인한 환경"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`

## 고칠 파일

- `adapters/onednn/adapter.cpp`, `build.cmd`: `convert-stochastic`, `fpmath`를 더한다. `convert`의 동작은 바꾸지 않는다
- `docs/feature/conformance-core/R00_원칙과_전체구조/C00_계약.md`: `C00-E7` "바뀔 것" 두 줄을 본문 표에 합치고 지운다(검증 뒤)
- 이 스펙의 `D01_07`, `D01_08`, `D01_12`: "코드" 절(검증 뒤)

## 할 일

### 단계 1: `convert-stochastic` (`R01-R16`, `R01-R19`, `C01-I1`)
- 사례마다 결과의 `rounding_mode`를 `stochastic`으로 둔 `reorder` 또는 `matmul`(오른쪽이 단위행렬)을 A770에서 실행한다. 난수 씨앗은 실행 인자 `DNNL_ARG_ATTR_ROUNDING_SEED`로 주며, 줄마다 다르고 `--seed`와 줄 번호로만 정한다.
- 실행 기록의 `roundingMode`는 `stochastic`, `subnormalMode`는 `unspecified`다.

확인: 상한 300의 `R01-R16` 입력 4줄을 실행해 `oracle-R01-R16 check`가 종료 0이다.

### 단계 2: `fpmath` (`R01-R17`, `R01-R19`, `C01-I1`)
- 사례의 `fpmath_mode`를 `matmul`의 속성으로 명시해(`strict`도 명시한다) 단위행렬을 곱한다. 원본, 가중치, 결과의 형식은 `f32`다.
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`다.

확인: 상한 300의 `R01-R17` 입력 5줄을 실행해 `oracle-R01-R17 check`가 종료 0이다. `convert`가 그대로인지 `Invoke-Build oracle-R01-R11` 뒤 `Test-Shape R01-R11 $adapter convert unspecified unspecified`와 `Test-Failures R01-R11 $adapter convert`를 다시 돌려 `T01_06` `R01-A25`의 기대 결과와 같다.

### 단계 3: 판정과 관찰 (`R01-R26`)
- "검증 방법"의 `R01-A19`, `R01-A20`의 순서를 돌린다.
- 확률 반올림의 올라간 비율은 판정 입력으로는 끝수마다 셀 수 없으므로 "측정 입력"을 만들어 잰다. 비율은 적기만 하고 통과 조건이 아니다(`D01_07`).

확인: 두 `check exit=0`이고, 비율 표와 설정마다 낮춘 모양이 적혀 있다.

## 위험

- 2026-12-24의 탐침(`f16`, 끝수 127/128, 원소 65,536개)에서 씨앗 1과 2의 `reorder`·`matmul` 출력이 같았다. 씨앗을 바꿔도 결과가 같으면 그렇게 적는다. 어댑터의 잘못으로 세지 않는다.
- `fpmath`가 낮추는지는 모양에 따라 다르다(`D01_08`의 전제). `T01_04`의 값이 아닌 상한·줄 수를 쓰면 낮추는 모양이 빠질 수 있다.
- 불일치가 나오면 `T01_05` "위험"의 첫 항목대로 가린다.

## 검증 방법

`T01_01`·`T01_03`의 "공통 준비", `T01_05`의 "경로 공통 판정 절차", `T01_06` "검증 방법"의 준비(`PATH`, 빌드, `$adapter`)를 돌린 뒤 아래를 돌린다.

`$work\ratio-input.ps1`(측정 입력. 152줄, 줄마다 원소 65,536개, 약 80MB)

```powershell
function New-RatioInput([string]$Path) {
    $fractions = @(1..15 | ForEach-Object { , @($_, 16) }) + @(@(31, 32), @(63, 64), @(127, 128), @(511, 512))
    $writer = [IO.StreamWriter]::new($Path, $false, [Text.UTF8Encoding]::new($false))
    $line = 0
    # The second value of a format is its number of fraction bits.
    foreach ($format in @(@('f16', 10), @('bf16', 7), @('e5m2', 2), @('e4m3', 3))) {
        foreach ($operation in @(@('reorder', '32[65536]:'), @('matmul', '32[2048,32]:'))) {
            foreach ($fraction in $fractions) {
                $line++
                $bits = 0x3f800000 + $fraction[0] * (1 -shl (23 - $format[1])) / $fraction[1]
                $writer.Write("f32-$($format[0])-$($operation[0]) $($operation[1])")
                $writer.Write(('{0:x8}' -f [int]$bits) * 65536)
                $writer.Write("`n")
                "line=$line case=f32-$($format[0])-$($operation[0]) fraction=$($fraction[0])/$($fraction[1])"
            }
        }
    }
    $writer.Dispose()
}
```

`R01-A25`~`R01-A28`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명). `Test-Shape`의 줄 수 4는 사례를 모두 담지 않아도 된다.

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A19` | 실행 | `«R01-R16»`, 연결 검사, A770 출력 | 위 준비. A770 | 1. `Test-Match R01-R16` <br>2. `Invoke-Judgement R01-R16 $adapter convert-stochastic 36 16 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A20` | 실행 | `«R01-R17»`, 연결 검사, A770 출력 | 위 준비. A770 | 1. `Test-Match R01-R17` <br>2. `Invoke-Judgement R01-R17 $adapter fpmath 37 32 65536` | 1: `R01-A19`의 1과 같다. 2: `inputs exit=0`이고 `lowering` 줄이 `fpmath-bf16`, `fpmath-any` 둘 다에 모양을 적으며, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 두 연산의 인자·출력·종료 코드·기록 | 위 준비 | 1. `Test-Shape R01-R16 $adapter convert-stochastic stochastic unspecified` <br>2. `Test-Shape R01-R17 $adapter fpmath unspecified unspecified` <br>3. `Test-Failures R01-R16 $adapter convert-stochastic`, `Test-Failures R01-R17 $adapter fpmath` <br>4. `convert-stochastic`에서 씨앗을 정하는 곳을 읽는다 | 1, 2: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 3: 두 번 모두 `failures=0`. 4: 씨앗이 `--seed`와 줄 번호로만 정해지고 줄마다 다르다 |
| `R01-A26` | 직접 호출 | oneDNN의 실행 기록(verbose) | `R01-A19`, `R01-A20`의 2 | 1. `$env:ONEDNN_VERBOSE = '1'; $logS = & $adapter convert-stochastic --seed 36 --count 16 --max-size 2000000 "$work\R01-R16-in.txt" "$work\verbose-s.txt"; $logF = & $adapter fpmath --seed 37 --count 32 --max-size 65536 "$work\R01-R17-in.txt" "$work\verbose-f.txt"; $env:ONEDNN_VERBOSE = $null` <br>2. `foreach ($log in $logS, $logF) { $exec = @($log -match '^onednn_verbose,v1,primitive,exec,'); "exec=$($exec.Count) notGpu=$(@($exec -notmatch ',exec,gpu,').Count)" }` <br>3. `Test-Record "$work\verbose-s.txt" 36 16 2000000 stochastic unspecified; Test-Record "$work\verbose-f.txt" 37 32 65536 unspecified unspecified` | 2가 `exec`가 각각 16 이상, 32 이상이고 `notGpu=0`. 3의 `device`, `driver`가 `True`. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산·설정의 대응 | `R01-A26`의 1 | 1. `Test-Failures`의 `unknown case` 줄 <br>2. 소스의 대응을 `C01-E3`의 두 표와 견준다 <br>3. `$logS`, `$logF`의 `exec` 줄을 본다 | 1이 `ok`. 2에서 확률 반올림 8개와 `fpmath` 5개의 이름이 표와 같다. 3에서 `exec` 줄은 입력 줄과 차례가 같다. `$logS`는 줄마다 `attr-rounding-mode:dst:stochastic`이 있고 연산(`reorder`, `matmul`)이 그 입력 줄의 사례와 같다. `$logF`는 줄마다 `matmul`이고 `attr-fpmath:`의 값이 그 사례의 설정과 같으며 `fpmath-strict`의 줄에는 `attr-fpmath`가 없다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A19`, `R01-A20`의 2 | 그 실행의 `identical` 줄 | 둘 다 `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A19`, `R01-A20`의 2 | 그 실행의 `diagnose` 출력 | 보고서에 `mismatch=0`이 적혀 있거나, 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다 |
| `R01-A35` | 실행 | 올라간 비율과 낮춤 | `R01-A19`, `R01-A20`의 2. `ratio-input.ps1`을 읽어 들인다 | 1. `$names = New-RatioInput "$work\ratio.txt"` <br>2. `& $adapter convert-stochastic --seed 1 --count 152 --max-size 65536 "$work\ratio.txt" "$work\ratio-out.txt"` <br>3. `& "$bin\oracle-R01-R16.exe" check "$work\ratio.txt" "$work\ratio-out.txt" \| Select-Object -Last 1` <br>4. `& "$bin\observe-conversion.exe" R01-R16 "$work\ratio.txt" "$work\ratio-out.txt" line` <br>5. `R01-A19`, `R01-A20`의 `observe` 출력을 본다 | 2: `lines` 152줄 처리, 종료 0. 3: 불일치 0(판정이 실패하면 `R01-A31`대로 가린다). 4: 형식·연산·끝수 152가지마다 올라간 건수(`away`)와 내려간 건수(`down`)가 있어 비율 표를 보고서에 적는다(`$names`로 줄과 맞춘다). 5: `R01-R16`의 무한대·NaN 입력의 결과, `R01-R17`의 설정마다 낮춘 갈래(`narrowed-…`)의 유무가 보고서에 있다. 낮춘 형식은 `bf16`이 든 갈래와 들지 않은 갈래를 가려 읽고, `f16`과 `tf32`는 이 입력에서 갈라지지 않는다고 적는다. `f16`, `tf32`에서 낮춘 것이 없으면 그렇게 적는다(`D01_08`) |
| `R01-A33` | 직접 호출 | 이 태스크가 판정하는 행 | `R01-A19`, `R01-A20`의 2 | 행 `dnnl_rounding_mode_stochastic`, `dnnl_fpmath_mode_strict`, `_bf16`, `_f16`, `_any`, `_tf32`마다 판정한 사례와 결과를 적는다 | 여섯 행마다 결과가 보고서에 있다 |

## 원칙 점검

- 적용 규칙: `T01_06` "원칙 점검"의 것. 커밋 제목은 `[numeric/T01_07] #2`
- 충돌: 없음
