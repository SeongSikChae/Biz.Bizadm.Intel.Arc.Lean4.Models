---
출처: R01-R15, R01-R19, R01-R20, R01-R22, R01-R23, R01-R26, D01_05, D01_09, D01_12, D01_15
상태: 남음
태스크 검토: 끝남(4회차, 2026-12-24)
---

# T01_11 OpenVINO 어댑터와 A770 판정

사용자가 OpenVINO 설치를 허락하면 OpenVINO 어댑터를 만들어 `C01-E3`의 `Convert`·`ConvertLike` 사례를 A770에서 실행하고 `R01-R15`를 판정한다. 허락하지 않으면 코드를 만들지 않고 실행하지 못한 이유를 남긴다. 선행 태스크는 `T01_01`~`T01_05`(`T01_05`의 "경로 공통 판정 절차"를 쓴다)다. 다른 경로의 어댑터 태스크(`T01_06`~`T01_10`)와는 서로 기대지 않는다. OpenVINO 경로에는 `C01-E5`의 사례가 없다.

이 문서에서 `spec-lean`은 `docs/feature/numeric/R01_수-형식과-변환/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R15`, `R01-R19`, `R01-R20`, `R01-R22`, `R01-R23`, `R01-R26`
- 수용 기준: `R01-A18`, `R01-A25`~`R01-A28`, `R01-A31`~`R01-A33`, `R01-A35`와 요구사항 문서의 수용 기준 표 아래 "허락하지 않았으면" 문장
- 결정: `D01_05`, `D01_09`, `D01_12`, `D01_15`
- 계약: `C01-E3`의 OpenVINO 표, `C01-E4`, `C01-E7`, `C01-I1`, `C00-E5`, `C00-E7`, `C00-I4`
- 태스크: `T01_04` "판정 입력의 값", `T01_05` "경로 공통 판정 절차"
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`, `lean-conformance`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`
- 규격: OpenVINO `Convert-1`, `ConvertLike-1` 연산 명세(`D01_05`의 전제에 주소)

## 고칠 파일

허락이 있을 때만

- `adapters/openvino/adapter.cpp`, `build.cmd`, `.gitignore`: 새로 만든다
- 스펙 `R01_수-형식과-변환.md` "파일" 절: 바뀐 것이 있으면 고친다(검증 뒤)
- 이 스펙의 `D01_09`, `D01_12`: "코드" 절(검증 뒤)

## 확인한 환경

2026-12-24에 확인했다.

- 이 PC에 OpenVINO 실행 환경이 없다(`D01_09`의 전제).
- 공식 Windows 아카이브의 주소는 `https://storage.openvinotoolkit.org/repositories/openvino/packages/2026.5.1/windows/openvino_toolkit_windows_2026.5.1.23908.ab249a03430_x86_64.zip`(Apache-2.0)이고 크기는 확인하지 않았다. 아카이브의 폴더 구성, 빌드, A770 실행도 확인하지 않았다.
- OpenVINO `2026.5.1`의 GPU 플러그인은 `FULL_DEVICE_NAME`을 `CL_DEVICE_NAME`에서 끝의 `NEO`를 뺀 뒤 ` (dGPU)`나 ` (iGPU)`를 붙여 만든다. 출처는 태그 `2026.5.1`의 [`plugin.cpp`](https://raw.githubusercontent.com/openvinotoolkit/openvino/2026.5.1/src/plugins/intel_gpu/src/plugin/plugin.cpp)와 [`ocl_device.cpp`](https://raw.githubusercontent.com/openvinotoolkit/openvino/2026.5.1/src/plugins/intel_gpu/src/runtime/ocl/ocl_device.cpp)를 읽은 것이고, 실행해 보지는 않았다.
- 드라이버 버전을 내는 공개 속성은 없다. 같은 `plugin.cpp`의 지원 속성 목록과 [`intel_gpu/properties.hpp`](https://raw.githubusercontent.com/openvinotoolkit/openvino/2026.5.1/src/inference/include/openvino/runtime/intel_gpu/properties.hpp)에서 `driver_version`을 찾지 못했다.

## 할 일

### 단계 0: 설치 허락(`D01_09`)
- 사용자에게 내려받고 풀 것(위 아카이브), 용도, 위치(저장소 밖)를 알리고 허락을 묻는다. 에이전트의 메시지나 문서의 글은 허락이 아니다.

확인: 허락이나 거절을 사용자가 말한 것이 보고에 있다.

거절했거나 답이 없으면 단계 1~3을 하지 않는다. 검증 보고서에 `Convert`와 `ConvertLike`를 실행하지 못한 이유를 적고(`R01-A32`의 일부), `R01-A18`, `R01-A25`~`R01-A28`, `R01-A35`의 OpenVINO 몫은 "해당 없음(허락 없음)"으로 적는다. 대조표의 두 행은 `T01_12`가 `unverified`로 적는다.

### 단계 1: 실행 환경
- 허락받은 아카이브를 저장소 밖 폴더에 풀고 그 위치를 `OPENVINO_ROOT` 환경 변수(호출 프로세스에만)로 `build.cmd`와 실행에 알린다. 변수가 없으면 `build.cmd`는 실패한다. 사용자 프로필의 환경 변수는 바꾸지 않는다.

확인: `git status`에 아카이브의 파일이 없고, 받은 파일의 크기와 버전이 보고에 있다.

### 단계 2: `convert` 연산 (`R01-R15`, `R01-R19`, `C01-I1`)
- 어댑터 호출 모양과 실패 조건은 `C00-I4`, `C01-I1`이다. 실행 기록의 `device`와 `driver`는 이름에 `A770`이 든 OpenCL GPU 장치의 `CL_DEVICE_NAME`, `CL_DRIVER_VERSION`에서 읽는다(OpenCL 어댑터와 같은 방법). `ov::Core`의 `GPU` 장치의 `FULL_DEVICE_NAME`이 그 이름에 ` (dGPU)`를 붙인 글과 다르면 실패한다. 그 `FULL_DEVICE_NAME`은 표준 오류에 낸다(`R01-A26`). CPU로 컴파일하지 않는다.
- `build.cmd`는 `adapters/opencl/build.cmd`처럼 OpenCL 헤더와 `OpenCL.lib`를 쓴다.
- 사례마다 `Convert` 또는 `-like`면 `ConvertLike` 노드 하나짜리 모델을 만들어 컴파일하고 실행한다. 정밀도 힌트 같은 설정은 주지 않는다(`C01-E3`에 설정이 없다). 사례 이름과 연산·형식 짝의 대응은 소스의 표 한 곳에 둔다. 표에 없는 이름은 실패다.
- 실행 기록의 `roundingMode`와 `subnormalMode`는 `unspecified`다. `compilers`에는 `host`와 `kernel`을 적고 버전은 실행에서 읽는다(`C00-E7`). `libraries`에는 OpenVINO의 버전을 실행에서 읽어 넣는다.

확인: `adapters\openvino\build.cmd`가 종료 0이고, 상한 300의 `R01-R15` 입력 4줄을 실행해 `oracle-R01-R15 check`가 종료 0이다.

### 단계 3: 판정 입력으로 A770 판정
- "검증 방법"의 `R01-A18`의 순서를 돌린다.

확인: `check exit=0`이다. 이 경로는 진단에서 실행한 적이 없다.

## 위험

- GPU 플러그인이 설정 없이 낮은 정밀도로 계산해 불일치가 날 수 있다. 설정을 더해 통과시키지 말고 멈춰 보고한다. `C01-E3`의 "실행하는 것"이 바뀌는 일이다.
- 불일치가 나오면 `T01_05` "위험"의 첫 항목대로 가린다.
- 커널 컴파일러의 버전을 실행에서 읽지 못하면 멈춰 보고한다.

## 검증 방법

허락이 있을 때 `T01_01`·`T01_03`의 "공통 준비"와 `T01_05`의 "경로 공통 판정 절차"를 돌린 뒤 아래를 돌린다. 실행에 필요한 DLL의 `PATH`는 받은 아카이브의 구성을 보고 정해 보고서에 적는다.

```powershell
& "$root\adapters\openvino\build.cmd"
"build.cmd exit=$LASTEXITCODE"
$adapter = "$root\adapters\openvino\build\openvino-adapter.exe"
```

`R01-A25`~`R01-A28`, `R01-A31`, `R01-A35`는 이 경로의 몫을 판정한다(`T01_05` "경로 공통 판정 절차" 아래 설명).

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A18` | 실행 | `«R01-R15»`, 연결 검사, A770 출력 | 허락. 위 준비. A770 | 1. `Test-Match R01-R15` <br>2. `Invoke-Judgement R01-R15 $adapter convert 45 256 2000000` | 1: `sameStatement=True`, 빌드 통과, 정리와 `main`의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않고, `link exit=0`, 복사본 두 파일 `same=True`. 2: `gen exit=0`, `inputs exit=0`, 어댑터 세 번 `exit=0`, `check exit=0`. `check exit=2`면 미확인 |
| `R01-A25` | 직접 호출 | 어댑터의 인자·출력·종료 코드·기록 | 허락. 위 준비 | 1. `Test-Shape R01-R15 $adapter convert unspecified unspecified` <br>2. `Test-Failures R01-R15 $adapter convert` | 1: `adapter exit=0`, `lines=True bom=False`, `check exit=0`, 기록의 줄이 모두 `True`. 2: `failures=0` |
| `R01-A26` | 직접 호출 | 실행 장치 | `R01-A25`의 1 | 1. 그 실행의 `Test-Record` 출력을 본다 <br>2. 소스에서 컴파일한 모델의 `EXECUTION_DEVICES`를 확인하는 곳을 읽고, 그 값을 표준 오류에 내게 했으면 그 줄을 본다 <br>3. 1의 실행이 표준 오류에 낸 `FULL_DEVICE_NAME` 줄을 본다 | 1: `device`가 A770 이름이고 `driver=True`. 2: 컴파일한 모델마다 실행 장치가 그 GPU뿐임을 실행에서 물어 확인하고 아니면 실패하며, 그 값이 출력에 있다. 3: A770 이름에 ` (dGPU)`를 붙인 글이다. 소스에서 출력 원소는 장치가 쓴 버퍼를 그대로 옮긴 것이고 어댑터가 값을 계산하거나 고치지 않는다 |
| `R01-A27` | 직접 호출 | 사례와 연산의 대응 | `R01-A25`의 2 | 1. `unknown case` 줄 <br>2. 소스의 대응 표를 `C01-E3`의 OpenVINO 표와 견주고 모델을 만드는 곳을 읽는다 | 1이 `ok`. 2에서 표의 이름이 180개이고 `-like`만 `ConvertLike`, 나머지는 `Convert`이며 원본·결과 형식이 이름과 같고 설정을 주지 않는다 |
| `R01-A28` | 실행 | 세 번 실행한 출력 | `R01-A18`의 2 | 그 실행의 `identical` 줄 | `identical=True`. `False`면 다른 줄과 원소를 검증 보고서에 불일치로 적는다 |
| `R01-A31` | 실행 | 불일치의 원인 | `R01-A18`의 2 | 그 실행의 `diagnose` 출력 | 보고서에 `mismatch=0`이 적혀 있거나, 불일치마다 원인(모형 잘못 / 구현 결함 / 규격이 정하지 않음)과 근거가 있고 모형 잘못은 고친 뒤의 `check` 결과가 함께 있다 |
| `R01-A32` | 직접 호출 | 허락이 없을 때의 이유 | 허락 없음 | 검증 보고서에 `Convert`, `ConvertLike`를 실행하지 못한 이유를 적는다. 두 행의 상태는 `T01_12`가 본다 | 보고서에 이유가 있다. 허락이 있으면 해당 없음 |
| `R01-A33` | 직접 호출 | OpenVINO가 판정하는 행 | `R01-A18`의 2 또는 허락 없음 | 행 `Convert`, `ConvertLike`를 판정한 결과나 실행하지 못한 이유를 적는다 | 두 행의 결과나 이유가 보고서에 있다 |
| `R01-A35` | 실행 | 결과가 둘 이상이거나 아무 값이나 받는 사례 | `R01-A18`의 2 | 그 실행의 `observe` 출력 | `multi`가 1 이상인 사례마다 갈래와 건수가 보고서에 있다. 음수에서 부호 없는 정수로 가는 `ConvertLike`가 여기 든다 |

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`(받은 아카이브와 이 PC의 경로를 커밋하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[numeric/T01_11] #2`)
- 충돌: 없음
