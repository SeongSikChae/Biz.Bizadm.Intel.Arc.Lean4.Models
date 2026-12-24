---
출처: R01-R1, R01-R2, R01-R3, R01-R4, R01-R11, D01_05, D01_11
상태: 끝남
태스크 검토: 끝남(1회차, 2026-12-24)
구현 후 검토: 중단(2회차, 2026-12-24, 자동 결정: 남은 고침이 주석 삭제뿐)
---

# T01_01 공용 Lean 패키지와 텐서 모형

모든 스펙이 함께 쓰는 텐서의 뜻(모양, 색인, 빈틈없는 배치, 보폭 배치, 글 모양, `binary32` 비트)을 저장소 최상위 `lean/`의 Lake 패키지 `arcModel`로 옮기고, 이 스펙의 `lean/`이 그것을 가져다 쓰게 한다. 선행 태스크는 없다.

이 문서에서 `spec-lean`은 `docs/feature/conformance-core/R01_연산-모델-검증-기반/lean`이다. 경로는 모두 저장소 최상위 기준이다.

## 읽을 것

- 요구사항: `R01-R1`, `R01-R2`, `R01-R3`, `R01-R4`, `R01-R11`
- 수용 기준: `R01-A1`, `R01-A2`, `R01-A3`, `R01-A4`, `R01-A5`, `R01-A17`, `R01-A18`
- 결정: `D01_05`, `D01_11`
- 계약: `C00-E1`~`C00-E5`, `C00-I1`
- MCP 도구 문서: `lean-4.37.1`, `mathlib-4.37.1`
- MCP 규칙: `workflow/code-naming.md`, `workflow/ownership-design.md`, `workflow/repository-content.md`

## 고칠 파일

- `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, `lean/.gitignore`: 새로 만든다
- `lean/ArcModel/Shape.lean`, `DensePosition.lean`, `Tensor.lean`, `TensorText.lean`, `Binary32.lean`: `spec-lean/ArcModel/`에서 옮긴다
- `lean/ArcModel/Layout.lean`: 새로 만든다
- `spec-lean/ArcModel/`: 옮긴 뒤 없다
- `spec-lean/Theorems/R01R3.lean`: 새로 만든다(정리 `«R01-R3»`)
- `spec-lean/Tests/Shape.lean`, `Layout.lean`, `TensorText.lean`: 새로 만든다
- `spec-lean/lakefile.toml`, `spec-lean/lake-manifest.json`: 공용 패키지를 가져다 쓰게 고친다
- `docs/feature/conformance-core/R01_연산-모델-검증-기반/R01_연산-모델-검증-기반.md`: "지금 동작", "파일" 절(검증 뒤)
- `docs/feature/conformance-core/R00_원칙과_전체구조/C00_계약.md`: `C00-E1`~`C00-E5`, `C00-I1`의 "코드"(검증 뒤)
- `docs/feature/conformance-core/R01_연산-모델-검증-기반/D01_05_공용-Lean-코드의-위치.md`: "코드" 절(검증 뒤)

## 할 일

### 단계 1: 공용 패키지 만들기

- `lean/lakefile.toml`:

  ```toml
  name = "arcModel"
  defaultTargets = ["ArcModel"]

  [[require]]
  name = "mathlib"
  git = "https://github.com/leanprover-community/mathlib4.git"
  rev = "v4.37.1"

  [[lean_lib]]
  name = "ArcModel"
  globs = ["ArcModel.+"]
  ```

- `lean/lean-toolchain`은 `spec-lean/lean-toolchain`과 같은 내용이다. `lean/.gitignore`는 `/.lake/` 한 줄이다.
- `lean/lake-manifest.json`은 지금의 `spec-lean/lake-manifest.json`을 복사하고 `name`만 `arcModel`로 바꾼다(`lake update`는 하지 않는다).
- `spec-lean/ArcModel/`의 다섯 파일을 `lean/ArcModel/`로 옮긴다. 모듈 이름(`ArcModel.*`)이 그대로라 가져다 쓰는 쪽의 `import` 줄은 고치지 않는다.
- `DensePosition.lean`에서는 끝의 `open ArcModel in theorem «R01-R3» …`만 빼서 `spec-lean/Theorems/R01R3.lean`에 둔다(첫 줄 `module`, `public import ArcModel.DensePosition`, `@[expose] public section`). 앞의 보조 정리(`densePosition_lt`, `denseIndex_densePosition`, `inBounds_denseIndex`)는 공용 패키지에 남긴다. 공용 패키지에 `«Rxx-Rn»` 이름의 정리가 있으면, 다른 영역의 같은 번호 스펙이 자기 정리에 같은 이름을 붙일 때 "이미 선언됨"으로 빌드가 실패한다.
- 공용 패키지에는 `Conformance` 복사본을 두지 않는다(`C00-I1`, `D01_05`).
- `C00-I1`의 출력 가운데 "판정"(`Verdict`와 분류 프로그램의 공용 본체)은 이 태스크에서 만들지 않는다. `T01_03`이 더한다.

확인: MCP 도구 문서 `mathlib-4.37.1`의 `use-mathlib.ps1`을 `lean` 폴더에 돌린 뒤 `lean/`에서 `lake build`가 종료 0이고 `warning:`·`error:`로 시작하는 줄이 없다.

### 단계 2: 배치와 글 모양의 남은 폭 더하기

- `lean/ArcModel/Layout.lean`(`C00-E3`, `R01-R4`): 구조 `ArcModel.Layout`은 필드 `shape : Shape`, `offset : Int`, `strides : List Int`, `strides_length : strides.length = shape.length`를 이 차례로 가진다. `Layout.position (layout : Layout) (index : Index) : Int`는 `offset`에 차원마다 자리와 보폭을 곱한 값을 더한다.
- `lean/ArcModel/TensorText.lean`(`C00-I1`의 `HexWord`, `R01-R11`): `HexWord UInt32` 옆에 `UInt8`(자릿수 2), `UInt16`(4), `UInt64`(16)의 인스턴스를 더한다.

확인: `lean/`에서 `lake build`가 다시 경고 없이 끝난다.

### 단계 3: 스펙 `lean/`이 공용 패키지를 가져다 쓰기

- `spec-lean/lakefile.toml`: `[[require]]`에 `name = "arcModel"`, `path = "../../../../../lean"`을 더하고, `ArcModel` 라이브러리를 빼고, 라이브러리 `Theorems`(`globs = ["Theorems.+"]`)와 `Tests`(`globs = ["Tests.+"]`)를 더한다. `defaultTargets`는 `["Theorems", "F32Add", "Conformance", "Tests", "oracle-R01-R18"]`이다.
- `spec-lean/lake-manifest.json`의 `packages` 맨 앞에 다음 항목을 더한다.

  ```json
  {"type": "path", "scope": "", "name": "arcModel", "manifestFile": "lake-manifest.json",
   "inherited": false, "dir": "../../../../../lean", "configFile": "lakefile.toml"}
  ```

- 매니페스트를 고쳤으므로 `use-mathlib.ps1`을 `spec-lean`에 다시 돌린다.
- 검증 방법의 `Tests/Shape.lean`, `Tests/Layout.lean`, `Tests/TensorText.lean`을 만든다. `Tests/Layout.lean`의 정리 증명은 직접 쓴다.

확인: `spec-lean`에서 `lake build`가 경고 없이 끝나고, `lake env lean Check\R01R18.lean`이 `link ok` 두 줄을 내며 종료 0이다. `spec-lean/.lake/packages` 폴더가 생기지 않는다.

### 단계 4: 검증 뒤 문서 맞춤

- `R01` 스펙 "지금 동작"의 첫 항목(공용 패키지가 아직 없다)을 지우고, "파일" 절을 옮긴 위치와 새 파일(`Theorems/`, `Tests/`)로 고친다.
- `C00`의 위 항목들과 `D01_05`의 "코드"를 실제 파일로 고친다.

확인: 고친 문서에 `spec-lean/ArcModel/`을 가리키는 곳이 남지 않았다.

## 위험

- 스펙 `lean/`에 공용 패키지와 이름이 같은 모듈이 남으면 빌드가 실패한다(`C00-I1` "오류").
- `lake clean`을 패키지 이름 없이 돌리면 공용 Mathlib의 빌드 결과까지 지워진다(도구 문서 `mathlib-4.37.1`).
- `spec-lean/lake-manifest.json`이 바뀔 때마다 `use-mathlib.ps1`을 다시 돌려야 한다(도구 문서 `mathlib-4.37.1`). 빌드 뒤에 `spec-lean/.lake/packages`가 생겼으면 공용 Mathlib을 쓰지 못한 것이다.
- 저장소의 `core.autocrlf`가 켜져 있으면 꺼낸 파일의 줄 끝이 CRLF가 된다. `spec-lean/Conformance/`는 `spec-lean/.gitattributes`가 막고 있으니 그 줄을 지우지 않는다.

## 검증 방법

### 공통 준비

저장소 최상위의 PowerShell 7에서 돌린다. `<…>`는 해당 MCP 도구 문서가 정한 경로다. 아래 표의 "빌드 통과"는 종료 코드 0이고 `$problems`가 0인 것이다.

```powershell
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
$env:ELAN_HOME = '<lean-4.37.1의 elan 폴더>'
$lake = "$env:ELAN_HOME\bin\lake.exe"
$root = $PWD.Path
$spec = (Resolve-Path 'docs/feature/conformance-core/R01_연산-모델-검증-기반/lean').Path
& '<mathlib-4.37.1의 use-mathlib.ps1>' -LeanFolder $spec
Set-Location $spec
function Invoke-Build {
    $out = & $lake build @args 2>&1
    $problems = @($out | Where-Object { "$_" -match '^(warning|error):' }).Count
    "exit=$LASTEXITCODE problems=$problems"
}
```

### 표

| 수용 기준 | 종류 | 대상 | 전제 | 순서 | 기대 결과 |
| --- | --- | --- | --- | --- | --- |
| `R01-A1` | 실행 | 이 스펙 `lean/`의 모든 모듈과 실행 파일 | 공통 준비 | 1. `Remove-Item -Recurse -Force "$spec\.lake\build", "$root\lean\.lake\build" -ErrorAction SilentlyContinue` <br>2. `Invoke-Build` <br>3. `& $lake env lean Check\R01R18.lean` <br>4. 아래 "빠진 모듈" 명령 <br>5. `lakefile.toml`을 읽는다 | 2가 빌드 통과. 3이 종료 0이고 `link ok` 두 줄뿐이다. 4가 `unbuilt=0`. 5에서 모든 `lean_lib`·`lean_exe` 이름이 `defaultTargets`에 있고 `path = "../../../../../lean"`이 있다 |
| `R01-A2` | 실행 | 공용 패키지의 정의 이름 | 공통 준비 | 아래 "겹친 정의" 명령 | `hits=0 folder=False` |
| `R01-A3` | 실행 | `Tests.Shape` | `R01-A1` 통과 | 1. `Tests/Shape.lean`이 아래 코드와 정리 문장이 같은지 본다 <br>2. `Invoke-Build Tests.Shape` <br>3. 아래 "공리" 명령을 `-Module Tests.Shape -Names elementCount_scalar, elementCount_empty, inBounds_iff, inBounds_count`로 돌린다 | 정리 문장이 같다. 빌드 통과. 각 정리의 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것을 담지 않는다 |
| `R01-A4` | 실행 | 정리 `«R01-R3»` | `R01-A1` 통과 | 1. `Theorems/R01R3.lean`의 정리 문장이 아래 코드와 같은지 본다 <br>2. `Invoke-Build Theorems.R01R3` <br>3. "공리" 명령을 `-Module Theorems.R01R3 -Names '«R01-R3»'`로 돌린다 | 문장이 같다. 빌드 통과. 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것(`sorryAx` 포함)을 담지 않는다 |
| `R01-A5` | 실행 | `Tests.Layout` | `R01-A1` 통과 | 1. `Tests/Layout.lean`에 아래 정리 문장과 `#guard` 다섯 줄이 그대로 있는지 본다 <br>2. `Invoke-Build Tests.Layout` <br>3. "공리" 명령을 `-Module Tests.Layout -Names layoutPosition_eq`로 돌린다 | 있다. 빌드 통과. 공리가 `propext`, `Classical.choice`, `Quot.sound` 밖의 것을 담지 않는다 |
| `R01-A17` | 실행 | `Tests.TensorText`의 왕복 `#guard` | `R01-A1` 통과 | 1. `Tests/TensorText.lean`이 아래 코드와 같은지 본다 <br>2. `Invoke-Build Tests.TensorText` | 같다. 빌드 통과(`#guard` 하나라도 거짓이면 실패한다) |
| `R01-A18` | 실행 | `Tests.TensorText`의 글 모양·거부 `#guard` | `R01-A17`과 같다 | `R01-A17`의 순서와 같다 | 같다. 빌드 통과 |

### "빠진 모듈" 명령

```powershell
$unbuilt = @(Get-ChildItem $spec -Recurse -Filter *.lean |
    Where-Object { $_.FullName -notmatch '\\(\.lake|Check)\\' } |
    Where-Object { -not (Test-Path (Join-Path "$spec\.lake\build\lib\lean" ($_.FullName.Substring($spec.Length + 1) -replace '\.lean$', '.olean'))) })
"unbuilt=$($unbuilt.Count) $($unbuilt.Name -join ',')"
```

### "겹친 정의" 명령

```powershell
$names = 'Shape|Index|elementCount|InBounds|densePosition|denseIndex|Layout|position|Tensor|HexWord|showTensor|parseTensor|IsFinite|IsNaN|toReal|ulp|Verdict'
$pattern = "^\s*(@\[[^\]]*\]\s*)?((noncomputable|protected|private|partial)\s+)*(def|abbrev|structure|class|inductive)\s+([A-Za-z0-9_']+\.)*($names)(?![A-Za-z0-9_'])|^\s*namespace\s+ArcModel\b"
$hits = @(Get-ChildItem $spec -Recurse -Filter *.lean | Where-Object { $_.FullName -notmatch '\\\.lake\\' } |
    Select-String -Pattern $pattern -CaseSensitive)
"hits=$($hits.Count) folder=$(Test-Path (Join-Path $spec 'ArcModel'))"
$hits
```

### "공리" 명령

```powershell
function Show-Axioms([string]$Module, [string[]]$Names) {
    $probe = Join-Path $env:TEMP "axioms-$PID.lean"
    $lines = @("import $Module") + ($Names | ForEach-Object { "#print axioms $_" })
    Set-Content -Path $probe -Value $lines -Encoding utf8NoBOM
    & $lake env lean $probe
    "exit=$LASTEXITCODE"
    Remove-Item $probe
}
```

### `Theorems/R01R3.lean`의 정리 문장

```lean
open ArcModel in
theorem «R01-R3» (shape : Shape) :
    (∀ index, InBounds shape index →
      densePosition shape index < elementCount shape ∧
        denseIndex shape (densePosition shape index) = index) ∧
    (∀ position, position < elementCount shape →
      InBounds shape (denseIndex shape position) ∧
        densePosition shape (denseIndex shape position) = position)
```

### `Tests/Shape.lean`

```lean
import ArcModel.Shape
import Theorems.R01R3

open ArcModel

theorem elementCount_scalar : elementCount [] = 1 := rfl

theorem elementCount_empty : elementCount [2, 0, 3] = 0 := rfl

theorem inBounds_iff (shape : Shape) (index : Index) :
    InBounds shape index ↔ index.length = shape.length ∧ ∀ p ∈ index.zip shape, p.1 < p.2 := by
  induction shape generalizing index with
  | nil => cases index <;> simp [InBounds]
  | cons size sizes ih =>
    cases index with
    | nil => simp [InBounds]
    | cons coordinate coordinates => simp [InBounds, ih, List.zip_cons_cons, and_left_comm]

theorem inBounds_count (shape : Shape) :
    ∃ indices : List Index, indices.length = elementCount shape ∧ indices.Nodup ∧
      ∀ index, index ∈ indices ↔ InBounds shape index := by
  obtain ⟨positions, indices⟩ := «R01-R3» shape
  refine ⟨(List.range (elementCount shape)).map (denseIndex shape), by simp, ?_, fun index => ?_⟩
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.nodup_range)
    intro first second firstMember secondMember differ equal
    apply differ
    rw [← (indices first (List.mem_range.1 firstMember)).2,
      ← (indices second (List.mem_range.1 secondMember)).2, equal]
  · rw [List.mem_map]
    constructor
    · rintro ⟨position, member, rfl⟩
      exact (indices position (List.mem_range.1 member)).1
    · intro inBounds
      exact ⟨densePosition shape index, List.mem_range.2 (positions index inBounds).1,
        (positions index inBounds).2⟩
```

### `Tests/Layout.lean`의 정리 문장과 `#guard`

파일 첫머리는 `import ArcModel.Layout`과 `open ArcModel`이다.

```lean
theorem layoutPosition_eq (layout : Layout) (index : Index) (_ : InBounds layout.shape index) :
    layout.position index =
      layout.offset + (List.zipWith (fun (c : Nat) (s : Int) => (c : Int) * s) index layout.strides).sum

#guard (Layout.position ⟨[2, 3], 0, [3, 1], rfl⟩ [1, 2]) == 5
#guard (Layout.position ⟨[2, 3], 7, [0, 0], rfl⟩ [1, 2]) == 7
#guard (Layout.position ⟨[2, 3], 5, [-3, 0], rfl⟩ [1, 2]) == 2
#guard (Layout.position ⟨[2, 3], 0, [-3, -1], rfl⟩ [1, 2]) == -5
#guard (Layout.position ⟨[], 4, [], rfl⟩ []) == 4
```

### `Tests/TensorText.lean`

```lean
import ArcModel.TensorText

open ArcModel TensorText

def roundTrips {Word : Type} [HexWord Word] [BEq Word] (shape : Shape) (words : Array Word) : Bool :=
  if h : words.size = elementCount shape then
    match (parseTensor (showTensor ⟨shape, words, h⟩) : Option (Tensor Word)) with
    | some back => back.shape == shape && back.words == words
    | none => false
  else false

#guard roundTrips [256] (Array.ofFn (n := 256) fun i => i.val.toUInt8)
#guard roundTrips [256, 256] (Array.ofFn (n := elementCount [256, 256]) fun i => i.val.toUInt16)
#guard roundTrips [32] (Array.ofFn (n := 32) fun i => (1 : UInt32) <<< i.val.toUInt32)
#guard roundTrips [3] #[(0xffffffff : UInt32), 0x01234567, 0x89abcdef]
#guard roundTrips [64] (Array.ofFn (n := 64) fun i => (1 : UInt64) <<< i.val.toUInt64)
#guard roundTrips [2] #[(0xffffffffffffffff : UInt64), 0x0123456789abcdef]
#guard roundTrips [0, 3] (#[] : Array UInt8)
#guard roundTrips [0, 3] (#[] : Array UInt16)
#guard roundTrips [0, 3] (#[] : Array UInt32)
#guard roundTrips [0, 3] (#[] : Array UInt64)
#guard roundTrips [] #[(0xa5 : UInt8)]
#guard roundTrips [] #[(0xa5c3 : UInt16)]
#guard roundTrips [] #[(0x3f800000 : UInt32)]
#guard roundTrips [] #[(0xfedcba9876543210 : UInt64)]

#guard showTensor (⟨[2], #[0x3f800000, 0x40000000], rfl⟩ : Tensor UInt32) == "32[2]:3f80000040000000"
#guard showTensor (⟨[], #[0x3f800000], rfl⟩ : Tensor UInt32) == "32[]:3f800000"
#guard showTensor (⟨[0, 3], #[], rfl⟩ : Tensor UInt32) == "32[0,3]:"
#guard showTensor (⟨[2, 1], #[0x0a, 0xff], rfl⟩ : Tensor UInt8) == "8[2,1]:0aff"
#guard showTensor (⟨[1], #[0x00ab], rfl⟩ : Tensor UInt16) == "16[1]:00ab"
#guard showTensor (⟨[1], #[0x0123456789abcdef], rfl⟩ : Tensor UInt64) == "64[1]:0123456789abcdef"

#guard (["32[1]:3F800000", "32[1]:3f80000", "32[1]:3f8000000", "32[1]:3g800000", "32[1]: 3f800000",
    "32[1] :3f800000", "32[1]:3f800000 ", "32[1]:3f800000\r", " 32[1]:3f800000", "32[1]3f800000",
    "32[1]:3f80:0000", "16[1]:3f800000", "32(1):3f800000", "32[1,]:3f800000", "32[,1]:3f800000",
    "32[ 1]:3f800000", "32[-1]:3f800000", "32[+1]:3f800000", "32[1:3f800000", "32[2]:3f800000",
    "32:3f800000", "[1]:3f800000", ""].all
  fun text => (parseTensor text : Option (Tensor UInt32)).isNone)
#guard (parseTensor "32[1]:3f800000" : Option (Tensor UInt8)).isNone
#guard (parseTensor "8[1]:3f" : Option (Tensor UInt16)).isNone
#guard (parseTensor "16[1]:3f80" : Option (Tensor UInt64)).isNone
```

## 원칙 점검

- 적용 규칙: `workflow/spec-driven.md`(3·4절), `workflow/spec-driven-documents.md`("형식 명제"), `workflow/code-naming.md`(영어 식별자, 주석), `workflow/ownership-design.md`(배치와 텐서는 만든 뒤 바뀌지 않는 구조이고 길이 조건을 타입에 둔다), `workflow/repository-content.md`(상대 경로만 커밋하고 이 PC의 경로가 든 `.lake/`는 추적하지 않는다), `shell/powershell-windows.md`, `git/commit-message.md`(제목에 `[conformance-core/T01_01] #1`)
- 충돌: 없음
