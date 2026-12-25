module

public import Numeric.Relation

@[expose] public section

/-! Test inputs for the conversion cases. -/

namespace ArcModel.Generator

def mix (seed index : Nat) : UInt64 :=
  let start := (seed.toUInt64 + index.toUInt64) * 0x9e3779b97f4a7c15
  let folded := (start ^^^ (start >>> 32)) * 0xd6e8feb86659fd93
  folded ^^^ (folded >>> 32)

/-- Zeros, the ends of the subnormal and normal numbers, one, infinities and NaNs of `binary32`. -/
def boundaryWords : Array Nat := #[
  0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
  0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0x7f800001]

/-- Lower halves next to the ties of a target that keeps at most 7 fraction bits. -/
def coarseLowHalves : Array Nat := #[0x0000, 0x0001, 0x7fff, 0x8000, 0x8001, 0xffff]

/-- Lower halves next to the ties of a target that keeps 10 fraction bits, for its normal numbers and
for its subnormal numbers, which keep fewer. Ties come with an even and an odd lower neighbour. -/
def fineLowHalves : Array Nat :=
  #[0x0000, 0x0001, 0xffff] ++
    #[0x1000, 0x3000, 0x2000, 0x6000, 0x4000, 0xc000, 0x8000].flatMap fun tie =>
      #[tie - 1, tie, tie + 1]

def keepsTenFractionBits (name : FloatName) : Bool := name.format.fractionBits == 10

def lowHalves (case : Case) : Array Nat :=
  let targets := case.rule.narrowings ++ case.rule.through.toList ++
    match case.target with
    | .float name => [name]
    | .integer _ _ => []
    | .boolean => []
  if case.shape = .matrix ∨ targets.any keepsTenFractionBits then fineLowHalves else coarseLowHalves

/-- Every upper half of a `binary32` pattern with each of the lower halves. -/
def sweepCount (case : Case) : Nat := 2 ^ 16 * (lowHalves case).size

def sweepWord (case : Case) (index : Nat) : Nat :=
  let lows := lowHalves case
  index / lows.size % 2 ^ 16 * 2 ^ 16 + lows.getD (index % lows.size) 0

def randomCount : Nat := 2 ^ 16

/-- The `binary32` patterns where a conversion to `target` starts to overflow: the largest finite
number of `target`, the tie half a unit in the last place above it with the patterns right below and
above, and the number one unit above the largest, each with both signs. Numbers that `binary32` does
not hold are left out. -/
def overflowBoundaryWords (target : FloatFormat) : Array Nat :=
  let (significand, lastPlace) := target.splitMagnitude target.maxFiniteMagnitude
  let pattern (mode : RoundingMode) (mantissa : Nat) (exponent : Int) :=
    FloatFormat.binary32.roundBits mode .special false mantissa exponent
  let held (mantissa : Nat) (exponent : Int) : Array Nat :=
    let below := pattern .towardZero mantissa exponent
    if below = pattern .towardPositive mantissa exponent then #[below] else #[]
  let tie := (held (2 * significand + 1) (lastPlace - 1)).flatMap fun word =>
    #[word - 1, word, word + 1]
  let positive := held significand lastPlace ++ tie ++ held (significand + 1) lastPlace
  positive ++ positive.map (· + 2 ^ 31)

/-- The `binary32` numbers around the ends of the 8-bit and 16-bit integers, in steps of one half,
each with its neighbouring patterns. -/
def integerEndWords : Array Nat :=
  #[7, 8, 15, 16].flatMap fun (width : Nat) =>
    #[false, true].flatMap fun negative =>
      (Array.range 5).flatMap fun step =>
        let word := FloatFormat.binary32.roundBits .nearestEven .special negative
          (2 ^ (width + 1) + step - 2) (-1)
        #[word - 1, word, word + 1]

/-- A `binary32` number halfway between two integers, or a neighbouring pattern. -/
def halfwayWord (random : Nat) : Nat :=
  let half := random % 23
  let fraction := random / 2 ^ 5 % 2 ^ 22 / 2 ^ half * 2 ^ (half + 1) + 2 ^ half
  random / 2 ^ 32 % 2 * 2 ^ 31 + (149 - half) * 2 ^ 23 + fraction + random / 2 ^ 33 % 3 - 1

def randomWord (case : Case) (random position : Nat) : Nat :=
  match case.target with
  | .integer _ _ =>
    if position < integerEndWords.size then integerEndWords.getD position 0
    else if position % 2 = 0 then halfwayWord random
    else random % 2 ^ 32
  | .float _ => random % 2 ^ 32
  | .boolean => random % 2 ^ 32

/-- Powers of two and their neighbours, integers around the largest finite numbers of the 8-bit and
16-bit formats, and ties of the formats that keep 3, 4, 8, 11 and 24 significant bits, all with both
signs. -/
def boundaryIntegers : Array Int :=
  let near := (Array.range 64).flatMap fun k => #[2 ^ k - 1, 2 ^ k, 2 ^ k + 1]
  let limits := #[448, 463, 464, 465, 480, 57344, 61439, 61440, 61441, 65504, 65519, 65520, 65521]
  let ties := #[3, 4, 8, 11, 24].flatMap fun kept =>
    (Array.range (64 - kept)).flatMap fun last =>
      #[2 ^ (last + kept) + 2 ^ last, 2 ^ (last + kept) + 3 * 2 ^ last]
  let positive : Array Int := (near ++ limits ++ ties).map Int.ofNat
  positive ++ positive.map (- ·)

/-- Matrix elements are finite; those of a case that names narrower formats also lie in the normal
range of `binary16`. -/
def fitMatrix (case : Case) (word : Nat) : Nat :=
  let sign := word / 2 ^ 31 * 2 ^ 31
  let field := word / 2 ^ 23 % 2 ^ 8
  let fraction := word % 2 ^ 23
  if case.rule.narrowings ≠ [] ∨ case.name.endsWith "strict" then
    if word % 2 ^ 31 = 0 then word else sign + (113 + field % 29) * 2 ^ 23 + fraction
  else if field = 255 then sign + 254 * 2 ^ 23 + fraction
  else word

/-- The overflow boundaries of each format narrower than `binary32` that a case with a `binary32`
source rounds to. A matrix case keeps those that its elements may hold. -/
def overflowWords (case : Case) : Array Nat :=
  let rounded := match case.target with
    | .float name => case.rule.through.getD name :: case.rule.narrowings
    | .integer _ _ => []
    | .boolean => []
  let narrower := rounded.filter (·.format.width < FloatFormat.binary32.width)
  let words := narrower.toArray.flatMap fun name => overflowBoundaryWords name.format
  if case.shape = .matrix then words.filter fun word => fitMatrix case word = word else words

def fullCount (case : Case) : Nat :=
  match case.source with
  | .boolean => 2
  | .float _ =>
    if case.source.storageWidth ≤ 16 then 2 ^ case.source.storageWidth
    else sweepCount case + (overflowWords case).size + randomCount
  | .integer _ width => if width ≤ 16 then 2 ^ width else randomCount

/-- `overflow` is `overflowWords case`, made once for all positions. The random words of a full
line follow them and are drawn as if they were not there. -/
def rawWord (case : Case) (overflow : Array Nat) (seed count position : Nat) : Nat :=
  let width := case.source.storageWidth
  let random := (mix seed position).toNat
  if width ≤ 16 then
    let full := fullCount case
    if full ≤ count then position else (position + seed / 2 ^ 20) % full
  else match case.source with
  | .float _ =>
    let sweep := sweepCount case
    if sweep ≤ count then
      if position < sweep then sweepWord case position
      else if position < sweep + overflow.size then overflow.getD (position - sweep) 0
      else
        let drawn := position - overflow.size
        randomWord case (mix seed drawn).toNat (drawn - sweep)
    else if position < boundaryWords.size then boundaryWords.getD position 0
    else if position < boundaryWords.size + overflow.size then
      overflow.getD (position - boundaryWords.size) 0
    else sweepWord case ((position + seed / 2 ^ 20) * 40499 % sweep)
  | .integer _ _ | .boolean =>
    if position < boundaryIntegers.size then integerBits width (boundaryIntegers.getD position 0)
    else random / 2 ^ (64 - width) / 2 ^ ((seed / 2 ^ 20 + position) % width)

def fittedWord (case : Case) (overflow : Array Nat) (seed count position : Nat) : Nat :=
  let raw := rawWord case overflow seed count position
  if case.shape = .matrix then fitMatrix case raw else raw

/-- A known defect that covers only some patterns gives way to a NaN, or to zero when it covers that
NaN too. -/
def judgedWord (case : Case) (overflow : Array Nat) (seed count position : Nat) : UInt64 :=
  let word := fittedWord case overflow seed count position
  let nan := match case.source with
    | .float name => name.format.nanMagnitude
    | .integer _ _ => 0
    | .boolean => 0
  UInt64.ofNat <|
    if ¬case.knownDefect.Covers case.source case.target word then word
    else if ¬case.knownDefect.Covers case.source case.target nan then nan
    else 0

def shapeOf (case : Case) (seed size : Nat) : Shape :=
  let count := min size (fullCount case)
  match case.shape with
  | .vector => [count]
  | .matrix =>
    let columns :=
      if 512 ≤ count then #[32, 128, 256, 512].getD (seed / 2 ^ 32 % 4) 32 else max 1 (min 32 count)
    [count / columns, columns]

def elementsOf (case : Case) (seed size : Nat) : Tensor UInt64 :=
  let shape := shapeOf case seed size
  let overflow := overflowWords case
  { shape
    words := Array.ofFn (n := elementCount shape) fun i =>
      judgedWord case overflow seed (elementCount shape) i
    size_eq := by simp }

/-- `2 ^ k` consecutive lines contain every case when there are at most `2 ^ k` of them, because the
low bits of the seeds that `gen` passes run through all their values. -/
def pickCase (cases : Array Case) (first : Fin cases.size) (seed : Nat) : Fin cases.size :=
  let judged := (List.finRange cases.size).toArray.filter (cases[·].knownDefect ≠ .everyInput)
  judged.getD (seed % 2 ^ judged.size.log2.succ % judged.size) first

def generate (cases : Array Case) (first : Fin cases.size) (seed size : Nat) : CaseInput cases :=
  let index := pickCase cases first seed
  { index, elements := elementsOf cases[index] seed size }

/-- The patterns of a case that a known defect covers, at most `size` of them. -/
def defectElements (case : Case) (seed size : Nat) : Tensor UInt64 :=
  let overflow := overflowWords case
  let full := fullCount case
  let words := ((Array.range full).filterMap fun position =>
    let word := fittedWord case overflow seed full position
    if case.knownDefect.Covers case.source case.target word then some (UInt64.ofNat word) else none).extract 0 size
  { shape := [words.size], words, size_eq := by simp [elementCount] }

/-- One input for each case with a known defect. -/
def generateDefects (cases : Array Case) (seed size : Nat) : List (CaseInput cases) :=
  ((List.finRange cases.size).filter (cases[·].knownDefect ≠ .none)).map fun index =>
    { index, elements := defectElements cases[index] seed size }

end ArcModel.Generator
