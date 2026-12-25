---
출처: R01-R13, R01-R19, R01-R20, R01-R21, R01-R22, R01-R26, D01_03, D01_09, D01_10, D01_12, D01_15
상태: 끝남
태스크 검토: 끝남(5회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_09 ONNX Runtime 어댑터와 A770 판정

ONNX Runtime 어댑터를 만들어 `C01-E3`의 `Cast`·`CastLike` 사례를 DirectML 실행 공급자로 A770에서 실행하고 `R01-R13`을 판정한다. 선행 태스크는 `T01_01`~`T01_05`(`T01_05`의 "경로 공통 판정 절차"를 쓴다)다. 다른 경로의 어댑터 태스크(`T01_06`~`T01_08`, `T01_10`, `T01_11`)와는 서로 기대지 않는다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R13`, `R01-R19`~`R01-R22`, `R01-R26`
- 수용 기준: `R01-A16`, `R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A33`, `R01-A35`
- 결정: `D01_03`, `D01_09`, `D01_10`, `D01_12`, `D01_15`
- 계약: `C01-E3`의 ONNX Runtime 표, `C01-E4`, `C01-E5`, `C01-I1`, `C01-I2`, `C00-E5`, `C00-E7`, `C00-I4`
- 태스크: `T01_04` "판정 입력의 값", `T01_05` "경로 공통 판정 절차"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`

## 고칠 파일

- `adapters/onnxruntime/adapter.cpp`, `build.cmd`, `.gitignore`: 새로 만든다. `.gitignore`는 `build/`와 `third_party/`를 뺀다
- 스펙 `R01_수-형식과-변환.md` "파일" 절: 바뀐 것이 있으면 고친다(검증 뒤)
- 이 스펙의 `D01_09`, `D01_10`, `D01_12`: "코드" 절(검증 뒤)

## 확인한 환경

2026-12-24에 이 PC에서 진단 프로그램으로 확인했다.

- `onnxruntime.dll`은 Windows의 `System32`에 1.17.1이 있다. 헤더와 `.lib`의 유무는 `D01_15`의 전제다.
- `LoadLibraryExW(L"onnxruntime.dll", nullptr, LOAD_LIBRARY_SEARCH_SYSTEM32)`, `OrtGetApiBase`, `GetApi(17)`로 적재했다.
- `GetExecutionProviderApi("DML", 17)`의 `SessionOptionsAppendExecutionProvider_DML1`에 A770의 DML 장치와 D3D12 큐를 주고, `DisableMemPattern`, 세션 설정 `session.disable_cpu_ep_fallback=1`을 두어 손으로 만든 `Cast`(opset 13) 모델 하나를 실행했다. 로그에 `All nodes placed on [DmlExecutionProvider]. Number of nodes: 1`이 나왔다.

## 할 일

### 단계 1: 헤더 마련(사용자 허락 뒤)
- ONNX Runtime 태그 `v1.17.1`의 `include/onnxruntime/core/session/onnxruntime_c_api.h`와 `include/onnxruntime/core/providers/dml/dml_provider_factory.h`(`https://raw.githubusercontent.com/microsoft/onnxruntime/v1.17.1/...`, MIT)를 `adapters/onnxruntime/third_party/`에 받는다. 내려받기는 사용자의 허락을 받은 뒤에만 한다. 저장소에는 커밋하지 않는다.
- `build.cmd`는 두 파일이 없으면 받는 곳을 알리고 실패한다.

확인: 허락과 받은 파일이 보고에 있고, `git status`에 `third_party`가 나오지 않는다. 허락이 없으면 다음 단계를 시작하지 않고 보고한다.

### 단계 2: `convert` 연산 (`R01-R13`, `R01-R19`, `C01-I1`)
- 어댑터 호출 모양과 실패 조건은 `C00-I4`, `C01-I1`이다. 장치는 A770만 쓰고 없으면 실패한다. CPU 대체를 끈다.
- 사례마다 `Cast`(opset 13) 또는 `-like`면 `CastLike`(opset 15) 노드 하나짜리 모델을 메모리에 만들어 실행한다. 사례 이름과 연산·형식 짝의 대응은 소스의 표 한 곳에 둔다. 표에 없는 이름은 실패다.
- 세션의 노드 배치 로그 줄(`placed on`)을 표준 오류에 낸다. 장치를 보이는 근거로 쓴다(`R01-A26`).
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`다. `compilers`에는 `host`와 `kernel`을 적고 버전은 실행에서 읽는다(`C00-E7`). `libraries`에는 적재한 `onnxruntime.dll`과 `DirectML.dll`의 버전을 실행에서 읽어 넣는다.

확인: `adapters\onnxruntime\build.cmd`가 종료 0이고, 상한 300의 `R01-R13` 입력 4줄을 실행해 `oracle-R01-R13 check`가 종료 0이다.

### 단계 3: 판정 입력과 결함 입력으로 A770 판정
- "검증 방법"의 `R01-A16`, `R01-A30`의 순서를 돌린다.

확인: `R01-A16`의 `check exit=0`이다.

## 위험

- 불일치가 나오면 `T01_05` "위험"의 첫 항목대로 가린다.
- 결함 입력에서 `C01-E5`의 관찰과 다른 결과가 나오면 그것도 보고서에 적는다.

## 검증 방법

`T01_01`·`T01_03`의 "공통 준비"와 `T01_05`의 "경로 공통 판정 절차"를 돌린 뒤 아래를 돌린다.

```powershell
& "$root\adapters\onnxruntime\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\onnxruntime\build\onnxruntime-adapter.exe"
```

`R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명).

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A16` | 실행 | `«R01-R13»`, 연결 검사, A770 출력 | 위 준비. A770 | 1. `Test-Match R01-R13` <br>2. `Invoke-Judgement R01-R13 $adapter convert 43 256 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 위 준비 | 1. `Test-Shape R01-R13 $adapter convert unspecified unspecified` <br>2. `Test-Failures R01-R13 $adapter convert` | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 2: `failures=0` |
| `R01-A26` | 직접 호출 | ONNX Runtime의 노드 배치 로그와 실행 기록 | `R01-A25`의 1 | 1. `$log = & $adapter convert --seed 11 --count 4 --max-size 300 "$work\shape-in.txt" "$work\placed-out.txt" 2>&1 \| ForEach-Object { "$_" }` <br>2. `$placed = @($log -match 'placed on'); "placed=$($placed.Count) other=$(@($placed -notmatch 'DmlExecutionProvider').Count)"` <br>3. `Test-Record "$work\placed-out.txt" 11 4 300 unspecified unspecified` <br>4. 소스에서 장치를 고르는 곳과 CPU 대체를 끄는 곳을 읽는다 | 2가 `placed`가 1 이상이고 `other=0`. 3의 `device`, `driver`가 `True`. 4에서 A770의 D3D12 장치로만 공급자를 붙이고 CPU 대체가 꺼져 있어, 넘길 수 없으면 세션이 실패한다. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산의 대응 | `R01-A25`의 2 | 1. `unknown case` 줄 <br>2. 소스의 대응 표를 `C01-E3`의 ONNX Runtime 표와 견주고 모델을 만드는 곳을 읽는다 | 1이 `ok`. 2에서 표의 이름이 220개이고 `-like`만 `CastLike`(opset 15), 나머지는 `Cast`(opset 13)이며 원본·결과 형식이 이름과 같다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A16`의 2, `R01-A30` | 두 실행의 `identical` 줄 | 둘 다 `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A30` | 실행 | `C01-E5`의 `R01-R13` 입력 | 위 준비 | `Invoke-Defects R01-R13 $adapter convert 400` | `lines=50`, 어댑터 세 번 `exit=0`, `check exit`가 세 번 모두 0이나 1. 사례마다 `mismatch` 수가 `C01-E5`의 `R01-R13` 두 줄로 묶여 보고서에 있고, 0이 아닌 것은 입력·결과 비트(`first=`)와 실행 기록의 장치, 드라이버, 라이브러리 버전이 함께 있다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A16`의 2, `R01-A30` | 두 실행의 `diagnose` 출력 | 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다. 결함 입력의 불일치는 `C01-E5`의 관찰과 같은지도 적는다 |
| `R01-A33` | 직접 호출 | ONNX Runtime이 판정하는 행 | `R01-A16`의 2 | 행 `Cast`, `CastLike`를 판정한 결과를 적는다 | 두 행의 결과가 보고서에 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상이거나 아무 값이나 받는 사례 | `R01-A16`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다. `f32-f16`, `f32-f16-like`는 `directions` 줄과 본 방향이 함께 있다. 본 방향은 건수가 `elements`와 같은 방향이고, 그런 방향이 없으면 "네 방향 어느 것도 아님"이다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`(ORT 객체와 COM 객체는 수명에 묶는다), `workflow/repository-content.md`(받은 헤더와 NuGet 캐시 경로를 커밋하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_09] #2`)
- 충돌: 없음
