---
출처: R01-R12, R01-R19, R01-R20, R01-R22, R01-R26, D01_09, D01_12
상태: 끝남
태스크 검토: 끝남(5회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_08 DirectML 어댑터와 A770 판정

DirectML 어댑터를 만들어 `C01-E3`의 DirectML `CAST` 사례를 A770에서 실행하고 `R01-R12`를 판정한다. 선행 태스크는 `T01_01`~`T01_05`(`T01_05`의 "경로 공통 판정 절차"를 쓴다)다. 다른 경로의 어댑터 태스크(`T01_06`, `T01_07`, `T01_09`~`T01_11`)와는 서로 기대지 않는다. DirectML 경로에는 `C01-E5`의 사례가 없다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R12`, `R01-R19`, `R01-R20`, `R01-R22`, `R01-R26`
- 수용 기준: `R01-A15`, `R01-A25`~`R01-A28`, `R01-A31`, `R01-A33`, `R01-A35`
- 결정: `D01_09`, `D01_12`
- 계약: `C01-E3`의 DirectML 표, `C01-E4`, `C01-I1`, `C00-E5`, `C00-E7`, `C00-I4`
- 태스크: `T01_04` "판정 입력의 값", `T01_05` "경로 공통 판정 절차"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`

## 고칠 파일

- `adapters/directml/adapter.cpp`, `build.cmd`, `.gitignore`: 새로 만든다
- 스펙 `R01_수-형식과-변환.md` "파일" 절: 바뀐 것이 있으면 고친다(검증 뒤)
- 이 스펙의 `D01_09`, `D01_12`: "코드" 절(검증 뒤)

## 확인한 환경

2026-12-24에 이 PC에서 진단 프로그램으로 확인했다.

- `DirectML.dll`은 Windows의 `System32`에 1.15.6이 있다. Windows SDK에 `d3d12.h`, `dxgi1_6.h`, `DirectML.h`, `directml.lib`이 있다. 새로 설치하거나 내려받는 것은 없다.
- `vcvars64.bat` 뒤 `cl /std:c++20 /O2 /EHsc /W4 /WX /utf-8 <소스> /link d3d12.lib dxgi.lib directml.lib`이 빌드된다.
- DXGI에서 설명에 `A770`이 든 어댑터로 `D3D12CreateDevice`, `DMLCreateDevice1`이 성공했다. `IDXGIAdapter::CheckInterfaceSupport(IDXGIDevice)`의 드라이버 버전은 `32.0.101.9261`이었다.

## 할 일

### 단계 1: `convert` 연산 (`R01-R12`, `R01-R19`, `C01-I1`)
- 어댑터 호출 모양과 실패 조건은 `C00-I4`, `C01-I1`이다. 장치는 DXGI에서 고른 A770의 D3D12 장치만 쓰고 없으면 실패한다. 다른 어댑터나 WARP로 넘어가지 않는다.
- 사례의 원본·결과 텐서 형식으로 `CAST` 연산자를 만들어 그 장치의 큐에서 실행한다. 사례 이름과 형식 짝의 대응은 소스의 표 한 곳에 둔다. 표에 없는 이름은 실패다.
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`다. `compilers`에는 `host`와 `kernel`을 적고 버전은 실행에서 읽는다(`C00-E7`). `libraries`에는 실행에 적재된 `DirectML.dll`의 파일 버전을 읽어 넣는다.

확인: `adapters\directml\build.cmd`가 종료 0이고, 상한 300의 `R01-R12` 입력 4줄을 실행해 `oracle-R01-R12 check`가 종료 0이다.

### 단계 2: 판정 입력으로 A770 판정
- "검증 방법"의 `R01-A15`의 순서를 돌린다.

확인: `check exit=0`이다.

## 위험

- 불일치가 나오면 `T01_05` "위험"의 첫 항목대로 가린다.

## 검증 방법

`T01_01`·`T01_03`의 "공통 준비"와 `T01_05`의 "경로 공통 판정 절차"를 돌린 뒤 아래를 돌린다.

```powershell
& "$root\adapters\directml\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\directml\build\directml-adapter.exe"
```

`R01-A25`~`R01-A28`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명).

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A15` | 실행 | `«R01-R12»`, 연결 검사, A770 출력 | 위 준비. A770 | 1. `Test-Match R01-R12` <br>2. `Invoke-Judgement R01-R12 $adapter convert 42 128 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 위 준비 | 1. `Test-Shape R01-R12 $adapter convert unspecified unspecified` <br>2. `Test-Failures R01-R12 $adapter convert` | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 2: `failures=0` |
| `R01-A26` | 직접 호출 | 실행 기록과 장치 선택 | `R01-A25`의 1 | 1. 그 실행의 `Test-Record` 출력을 본다 <br>2. 소스에서 장치를 고르고 연산을 실행하는 곳을 읽는다 | 1: `device`가 A770 이름이고 `driver=True`. 2: D3D12 장치를 A770의 DXGI 어댑터로만 만들고 없으면 실패하며, `device`는 그 장치의 어댑터(LUID)에서 읽고, `CAST`는 그 장치의 큐에서만 실행한다. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산의 대응 | `R01-A25`의 2 | 1. `unknown case` 줄 <br>2. 소스의 대응 표를 `C01-E3`의 DirectML 표와 견준다 | 1이 `ok`. 2에서 표의 이름이 90개이고 모두 `CAST`이며 원본·결과 형식이 이름과 같다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A15`의 2 | 그 실행의 `identical` 줄 | `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A15`의 2 | 그 실행의 `diagnose` 출력 | 보고서에 `mismatch=0`이 적혀 있거나, 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다 |
| `R01-A33` | 직접 호출 | DirectML이 판정하는 행 | `R01-A15`의 2 | 행 `CAST`를 판정한 결과를 적는다 | 결과가 보고서에 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상이거나 아무 값이나 받는 사례 | `R01-A15`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`(COM 객체는 `ComPtr`처럼 수명에 묶는다), `workflow/repository-content.md`, `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_08] #2`)
- 충돌: 없음
