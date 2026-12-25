---
출처: R01-R14, R01-R19, R01-R20, R01-R21, R01-R22, R01-R26, D01_06, D01_09, D01_10, D01_12, D01_15
상태: 끝남
태스크 검토: 끝남(5회차, 2026-12-25)
구현 후 검토: 끝남(1회차, 2026-12-25)
---

# T01_10 Vulkan 어댑터와 A770 판정

Vulkan 어댑터를 만들어 `C01-E3`의 Vulkan 사례를 A770에서 실행하고 `R01-R14`를 판정한다. 선행 태스크는 `T01_01`~`T01_05`(`T01_05`의 "경로 공통 판정 절차"를 쓴다)다. 다른 경로의 어댑터 태스크(`T01_06`~`T01_09`, `T01_11`)와는 서로 기대지 않는다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R14`, `R01-R19`~`R01-R22`, `R01-R26`
- 수용 기준: `R01-A17`, `R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A33`, `R01-A35`
- 결정: `D01_06`, `D01_09`, `D01_10`, `D01_12`, `D01_15`
- 계약: `C01-E3`의 Vulkan 표와 그 위 문단, `C01-E4`, `C01-E5`, `C01-I1`, `C01-I2`, `C00-E5`, `C00-E7`, `C00-I4`
- 태스크: `T01_04` "판정 입력의 값", `T01_05` "경로 공통 판정 절차"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`
- 규격: SPIR-V 통합 명세, Vulkan 명세의 SPIR-V 환경 부록, `SPV_KHR_bfloat16`, `SPV_KHR_float_controls2`

## 고칠 파일

- `adapters/vulkan/adapter.cpp`, `build.cmd`, `.gitignore`: 새로 만든다. SPIR-V를 만드는 코드는 따로 파일로 나눠도 된다. `.gitignore`는 `build/`와 `third_party/`를 뺀다
- 스펙 `R01_수-형식과-변환.md` "파일" 절: 바뀐 것이 있으면 고친다(검증 뒤)
- 이 스펙의 `D01_06`, `D01_09`, `D01_10`, `D01_12`: "코드" 절(검증 뒤)

## 확인한 환경

2026-12-24에 이 PC에서 확인했다.

- `System32`에 `vulkan-1.dll`(1.4.363)이 있다. Vulkan SDK, SPIR-V 도구, 이 PC에 있는 머리글의 판은 `D01_15`의 전제다. 옛 머리글(헤더 판 239)은 `VK_KHR_shader_bfloat16`에 쓸 수 없다고 보고 쓰지 않는다.
- A770은 `deviceName` `Intel(R) Arc(TM) A770 Graphics`, 형 `DISCRETE_GPU`, `apiVersion` 1.4.364, `driverInfo` `101.9261`(Windows 드라이버 `32.0.101.9261`의 끝부분)이라고 답한다.
- A770은 `shaderFloat64`를 지원하지 않는다(`D01_11`의 전제). 그 밖에 쓰는 기능의 지원은 어댑터가 실행에서 물어 확인한다.

## 할 일

### 단계 1: 머리글 마련(사용자 허락 뒤)
- Khronos `Vulkan-Headers` 태그 `v1.4.363`(`https://github.com/KhronosGroup/Vulkan-Headers/archive/refs/tags/v1.4.363.zip`, Apache-2.0 또는 MIT)의 `include/`를 `adapters/vulkan/third_party/`에 푼다. 내려받기는 사용자의 허락을 받은 뒤에만 한다. 저장소에는 커밋하지 않는다.
- `build.cmd`는 머리글이 없으면 받는 곳을 알리고 실패한다. 링크는 하지 않고 `vulkan-1.dll`을 실행에서 적재한다.

확인: 허락과 받은 파일이 보고에 있고, `git status`에 `third_party`가 나오지 않는다. 허락이 없으면 다음 단계를 시작하지 않고 보고한다.

### 단계 2: `convert` 연산 (`R01-R14`, `R01-R19`, `C01-I1`)
- 어댑터 호출 모양과 실패 조건은 `C00-I4`, `C01-I1`이다. 장치는 A770만 고르고 없으면 실패한다. 쓰는 기능은 지원을 물어 켜고, 지원하지 않으면 실패한다.
- 사례마다 `C01-E3`의 명령과 실행 모드·꾸밈을 가진 SPIR-V 계산 셰이더를 만들어 실행한다. 모든 셰이더에 16·32비트 `SignedZeroInfNanPreserve`를 켜고, `-exact`는 그 대신 덧셈에 `FPFastMathMode` 0을 붙인다. 사례 이름과 명령·설정의 대응은 소스의 표 한 곳에 둔다. 표에 없는 이름은 실패다.
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`, `driver`는 `driverInfo`, `compilers`의 `kernel`은 `driverName`과 `driverInfo`, `libraries`에는 `vulkan-1.dll`의 파일 버전을 실행에서 읽어 넣는다.

확인: `adapters\vulkan\build.cmd`가 종료 0이고, 상한 300의 `R01-R14` 입력 4줄을 실행해 `oracle-R01-R14 check`가 종료 0이다.

### 단계 3: 판정 입력과 결함 입력으로 A770 판정
- "검증 방법"의 `R01-A17`, `R01-A30`의 순서를 돌린다.

확인: `R01-A17`의 `check exit=0`이다.

## 위험

- SPIR-V를 손으로 만들고 검사기가 없어 모듈이 규격에 맞는지 도구로 확인할 수 없다. 불일치가 나오면 모듈의 잘못을 먼저 의심해 명령·실행 모드·꾸밈을 명세와 대조한다. 결함 후보 `f32-bf16-flush`(`C01-E5`)도 모듈이 원인일 가능성이 남아 있으므로, 결함 입력의 결과를 적을 때 이 한계를 함께 적는다.
- 그 밖의 불일치는 `T01_05` "위험"의 첫 항목대로 가린다.

## 검증 방법

`T01_01`·`T01_03`의 "공통 준비"와 `T01_05`의 "경로 공통 판정 절차"를 돌린 뒤 아래를 돌린다.

```powershell
& "$root\adapters\vulkan\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\vulkan\build\vulkan-adapter.exe"
```

`R01-A25`~`R01-A28`, `R01-A30`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명).

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A17` | 실행 | `«R01-R14»`, 연결 검사, A770 출력 | 위 준비. A770 | 1. `Test-Match R01-R14` <br>2. `Invoke-Judgement R01-R14 $adapter convert 44 32 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 위 준비 | 1. `Test-Shape R01-R14 $adapter convert unspecified unspecified` <br>2. `Test-Failures R01-R14 $adapter convert` | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 2: `failures=0` |
| `R01-A26` | 직접 호출 | 실행 기록과 장치 선택 | `R01-A25`의 1 | 1. 그 실행의 `Test-Record` 출력을 본다 <br>2. 소스에서 장치를 고르고 연산을 실행하는 곳을 읽는다 | 1: `device`가 A770 이름이고 `driver=True`. 2: A770의 물리 장치로만 논리 장치를 만들고 없으면 실패하며, `device`는 그 물리 장치에서 읽고, 셰이더는 그 장치의 큐에서만 실행한다. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 명령·설정의 대응 | `R01-A25`의 2 | 1. `unknown case` 줄 <br>2. 소스의 대응 표와 SPIR-V를 만드는 곳을 `C01-E3`의 Vulkan 표와 그 위 문단에 행마다 견준다 | 1이 `ok`. 2에서 표의 이름이 22개이고 행마다 명령, 실행 모드와 선언하는 비트 폭, 꾸밈이 `C01-E3`과 같다. `f32-f16-rte`, `f32-f16-rtz`, `f32-bf16-rtz`, `f32-quantize-rtz`는 SPIR-V를 만드는 곳이 그 사례의 반올림 모드 `OpExecutionMode`를 16과 32에 하나씩 낸다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A17`의 2, `R01-A30` | 두 실행의 `identical` 줄 | 둘 다 `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A30` | 실행 | `C01-E5`의 `R01-R14` 입력 | 위 준비 | `Invoke-Defects R01-R14 $adapter convert 3000` | `lines=1`, 어댑터 세 번 `exit=0`. `f32-bf16-flush`의 `mismatch` 수가 보고서에 있고, 0이 아니면 입력·결과 비트(`first=`)와 실행 기록의 장치, 드라이버, 라이브러리 버전이 함께 있다. 실행마다 수나 값이 다르면 그것도 있다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A17`의 2, `R01-A30` | 두 실행의 `diagnose` 출력 | 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다. 결함 입력의 불일치는 `C01-E5`의 관찰과 같은지도 적는다 |
| `R01-A33` | 직접 호출 | Vulkan이 판정하는 행 | `R01-A17`의 2 | 행 `OpQuantizeToF16`, `VK_KHR_shader_float_controls·2`, `VK_KHR_shader_bfloat16`마다 판정한 사례와 결과를 적는다 | 세 행의 결과가 보고서에 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상이거나 아무 값이나 받는 사례 | `R01-A17`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다. 비정규수 설정 사례와 `f32-quantize-rtz`의 범위 밖 입력이 여기 든다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`(Vulkan 객체는 만든 곳의 수명에 묶어 푼다), `workflow/repository-content.md`(받은 머리글은 커밋하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_10] #2`)
- 충돌: 없음
