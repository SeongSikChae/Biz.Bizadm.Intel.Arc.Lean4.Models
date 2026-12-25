---
출처: R01-R11, R01-R19, R01-R20, R01-R21, R01-R22, R01-R26, D01_09, D01_10, D01_11, D01_12
상태: 끝남
태스크 검토: 끝남(5회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_06 oneDNN 변환 어댑터와 A770 판정

oneDNN 어댑터를 만들어 `C01-E3`의 oneDNN `reorder`·그래프 `TypeCast` 사례를 A770에서 실행하고 `R01-R11`을 판정한다. 선행 태스크는 `T01_01`~`T01_05`(`T01_05`의 "경로 공통 판정 절차"를 쓴다)다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R11`, `R01-R19`~`R01-R22`, `R01-R26`
- 수용 기준: `R01-A14`, `R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A33`, `R01-A35`
- 결정: `D01_09`, `D01_10`, `D01_11`, `D01_12`
- 계약: `C01-E3`의 oneDNN 표, `C01-E4`, `C01-E5`, `C01-I1`, `C01-I2`, `C00-I4`, `C00-E7`
- 태스크: `T01_04` "판정 입력의 값", `T01_05` "검증 방법"의 "경로 공통 판정 절차"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`

## 고칠 파일

- `adapters/onednn/adapter.cpp`, `build.cmd`, `.gitignore`: 새로 만든다
- 스펙 `R01_수-형식과-변환.md` "파일" 절: 바뀐 것이 있으면 고친다(검증 뒤)
- 이 스펙의 `D01_09`, `D01_12`: "코드" 절(검증 뒤)

## 확인한 환경

2026-12-24에 이 PC에서 진단 프로그램으로 확인했다.

- oneDNN 3.11.4(`%ProgramFiles(x86)%\Intel\oneAPI\dnnl\latest`, CPU·GPU 런타임 SYCL), oneAPI DPC++ 컴파일러 2026.1.1.
- 빌드: `vcvars64.bat` 뒤 `icx-cl -fsycl /std:c++20 /EHsc /utf-8 /I <dnnl>\include <소스> /link /LIBPATH:<dnnl>\lib /LIBPATH:<compiler>\lib dnnl.lib`. `<compiler>\lib`가 없으면 `libircmt.lib`를 찾지 못한다.
- 실행: `PATH`에 oneAPI의 `dnnl\latest\bin`, `compiler\latest\bin`, `tbb\latest\bin`이 있어야 한다(없으면 종료 -1073741515).
- A770의 OpenCL 장치로 `dnnl::sycl_interop::make_engine`을 만들어 `f32`→`f16` `reorder`를 실행했다.
- 그래프 `TypeCast`는 `f32`→`f16`, `f32`→`bf16`, `f16`→`f32`, `bf16`→`f32` 네 방향 모두 컴파일되고 A770에서 실행됐다. `logical_tensor`에 보폭(`{1}`)을 명시했고 엔진은 `dnnl::graph::sycl_interop::make_engine_with_allocator`로 만들었다. 보폭 대신 `layout_type::strided`만 주면 파티션 컴파일이 실패했다.
- `ONEDNN_VERBOSE=1`이면 실행마다 `onednn_verbose,v1,primitive,exec,gpu,…`(그래프는 `…,graph,exec,gpu,…`)가 표준 출력에 나온다.

## 할 일

### 단계 1: `convert` 연산 (`R01-R11`, `R01-R19`, `C01-I1`)
- 어댑터 호출 모양과 실패 조건은 `C00-I4`, `C01-I1`이다. 장치는 A770의 GPU만 고르고 없으면 실패한다. CPU 엔진은 만들지 않는다.
- 사례 이름과 연산(`reorder`, 그래프 `TypeCast`)·데이터 형식의 대응은 소스의 표 한 곳에 둔다. `-graph`가 아닌 사례는 `reorder`, `s64-s64`는 `reorder`다. 반올림·포화 설정(속성)은 주지 않는다. 표에 없는 이름은 실패다.
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`, `libraries`는 oneDNN과 그 실행 환경, `compilers`는 `host`(빌드한 컴파일러)와 `kernel`을 실행에서 읽는다.
- `convert-stochastic`과 `fpmath`는 `T01_07`이 더한다.

확인: `adapters\onednn\build.cmd`가 종료 0이고, 상한 300의 `R01-R11` 입력 4줄을 실행해 `oracle-R01-R11 check`가 종료 0이다.

### 단계 2: 판정 입력과 결함 입력으로 A770 판정
- "검증 방법"의 `R01-A14`, `R01-A30`의 순서를 돌린다.

확인: `R01-A14`의 `check exit=0`이다.

## 위험

- 불일치가 나오면 `T01_05` "위험"의 첫 항목대로 가린다.
- 결함 입력에서 `C01-E5`의 관찰과 다른 결과가 나오면(예: 불일치 0) 그것도 보고서에 적는다. `C01-E5`에서 빼는 것은 호환 규칙대로 다시 판정해 통과한 입력만이다.

## 검증 방법

`T01_01`·`T01_03`의 "공통 준비"와 `T01_05`의 "경로 공통 판정 절차"를 돌린 뒤 아래를 돌린다.

```powershell
$one = "${env:ProgramFiles(x86)}\Intel\oneAPI"
$env:PATH = "$one\dnnl\latest\bin;$one\compiler\latest\bin;$one\tbb\latest\bin;$env:PATH"
& "$root\adapters\onednn\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\onednn\build\onednn-adapter.exe"
```

`R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명).

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A14` | 실행 | `«R01-R11»`, 연결 검사, A770 출력 | 위 준비. A770 | 1. `Test-Match R01-R11` <br>2. `Invoke-Judgement R01-R11 $adapter convert 31 128 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 위 준비 | 1. `Test-Shape R01-R11 $adapter convert unspecified unspecified` <br>2. `Test-Failures R01-R11 $adapter convert` | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 2: `failures=0` |
| `R01-A26` | 직접 호출 | oneDNN의 실행 기록(verbose) | `R01-A14`의 2 | 1. `$env:ONEDNN_VERBOSE = '1'; $log = & $adapter convert --seed 31 --count 128 --max-size 2000000 "$work\R01-R11-in.txt" "$work\verbose-out.txt"; $env:ONEDNN_VERBOSE = $null` <br>2. `$exec = @($log -match '^onednn_verbose,v1,(primitive|graph),exec,'); "exec=$($exec.Count) notGpu=$(@($exec -notmatch ',exec,gpu,').Count) graph=$(@($exec -match ',graph,exec,').Count)"` <br>3. `Test-Record "$work\verbose-out.txt" 31 128 2000000 unspecified unspecified` | 2가 `exec`가 128 이상, `notGpu=0`, `graph`가 1 이상. 3의 `device`, `driver`가 `True`이고 `device`가 A770이다. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산의 대응 | `R01-A26`의 1 | 1. `Test-Failures`의 `unknown case` 줄 <br>2. 소스의 대응 표를 `C01-E3`의 oneDNN 첫 표와 견준다 <br>3. `$log`의 `exec` 줄에서 `reorder`의 `src:`·`dst:` 형식 짝과 그래프 `cast` 형식 짝을 모은다 | 1이 `ok`. 2에서 표의 이름이 61개이고 `-graph` 넷만 그래프 `TypeCast`다. 3의 `reorder` 짝이 서로 다른 여덟 형식의 56짝과 `s64`→`s64`를 담고, 그래프 `cast` 짝이 네 방향이다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A14`의 2, `R01-A30` | 두 실행의 `identical` 줄 | 둘 다 `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A30` | 실행 | `C01-E5`의 `R01-R11` 입력 | 위 준비 | `Invoke-Defects R01-R11 $adapter convert 3000` | `lines=4`, 어댑터 세 번 `exit=0`, `check exit`가 세 번 모두 0이나 1. 네 사례(`C01-E5`의 `R01-R11` 세 줄)마다 `mismatch` 수가 보고서에 있고, 0이 아닌 것은 입력·결과 비트(`first=`)와 실행 기록의 장치, 드라이버, 라이브러리 버전이 함께 있다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A14`의 2, `R01-A30` | 두 실행의 `diagnose` 출력 | 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거(규격의 위치나 고친 곳)가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다. 결함 입력의 불일치는 `C01-E5`의 관찰과 같은지도 적는다 |
| `R01-A33` | 직접 호출 | oneDNN이 판정하는 행 | `R01-A14`의 2 | 1. 행 `F8_E4M3`, `dnnl_f32`, `dnnl_f16`, `dnnl_bf16`, `dnnl_f8_e5m2`, `dnnl_f8_e4m3`, `dnnl_s32`, `dnnl_s8`, `dnnl_u8`, `dnnl_s64`, `dnnl_rounding_mode_environment`, `type_cast`마다 그 행을 판정한 사례와 결과를 적는다 <br>2. `dnnl_f64`, `dnnl_boolean`은 실행하지 못한 이유(`D01_11`의 전제)를 적는다 <br>3. ggml의 `F8_E4M3` 비트 뜻이 `C01-E1`과 같은지 `ggml/src/ggml-impl.h`의 `ggml_f8_e4m3_to_fp32`를 읽어 적는다 | 열네 행마다 결과나 이유가 보고서에 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상인 사례 | `R01-A14`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`(SYCL·oneDNN 객체는 만든 곳의 수명에 묶는다), `workflow/repository-content.md`, `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_06] #2`)
- 충돌: 없음
