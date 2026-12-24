module

public import F32Add.Definition

@[expose] public section

namespace F32Add

open ArcModel

/-- Both signs of zero, the smallest and largest subnormal, the smallest normal, one, the largest
finite number and infinity, followed by a quiet and a signalling NaN. -/
def boundaryWords : Array UInt32 := #[
  0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
  0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0x7f800001]

def boundaryPairCount : Nat := boundaryWords.size * boundaryWords.size

def nextState (state : UInt64) : UInt64 := state * 6364136223846793005 + 1442695040888963407

/-- Replaces the exponent of `right` by one at most 16 away from that of `left`. Independent
patterns mostly lie so far apart that the smaller one does not take part in the rounding. -/
def withNearbyExponent (left right : UInt32) (choice : Nat) : UInt32 :=
  let exponent := min 254 (Binary32.exponentField left + choice % 33 - 16)
  (right &&& (0x807fffff : UInt32)) ||| (exponent.toUInt32 <<< 23)

def wordsFrom (seed count : Nat) : Array UInt32 × Array UInt32 := Id.run do
  let mut state := seed.toUInt64
  let mut left := Array.mkEmpty count
  let mut right := Array.mkEmpty count
  for i in [0:count] do
    if i < boundaryPairCount then
      let pair := (seed + i) % boundaryPairCount
      left := left.push (boundaryWords.getD (pair / boundaryWords.size) 0)
      right := right.push (boundaryWords.getD (pair % boundaryWords.size) 0)
    else
      state := nextState state
      let leftWord := (state >>> 32).toUInt32
      state := nextState state
      let rightWord := (state >>> 32).toUInt32
      left := left.push leftWord
      right := right.push
        (if i % 2 = 0 then rightWord else withNearbyExponent leftWord rightWord (i / 2))
  return (left, right)

/-- A shape of one of several ranks with at most `size` elements. -/
def shapeFrom (seed size : Nat) : Shape :=
  match seed / 2 ^ 32 % 3 with
  | 0 => [size]
  | 1 => if size = 1 then [] else [2, size / 2]
  | _ => [size / 6, 3, 2]

/-- Fits the array to the element count of `shape`. -/
def tensorOf (shape : Shape) (words : Array UInt32) : Tensor UInt32 where
  shape := shape
  words := Array.ofFn (n := elementCount shape) fun i => words.getD i 0
  size_eq := by simp

/-- With at least `boundaryPairCount` elements, every pair of boundary words occurs. -/
def generate (seed size : Nat) : Input :=
  let shape := shapeFrom seed size
  let (left, right) := wordsFrom seed (elementCount shape)
  { left := tensorOf shape left, right := tensorOf shape right, shape_eq := rfl }

end F32Add
