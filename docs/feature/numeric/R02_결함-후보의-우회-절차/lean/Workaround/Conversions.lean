module

public import Workaround.Program

@[expose] public section

/-! Programs for the conversions with one result. A value narrower than 32 bits is held in the lowest
bits of a word whose other bits are zero, and a 64-bit value in two words, the lower one first. -/

namespace ArcModel.Workaround

open Builder

/-- `word / 2 ^ amount` rounded to nearest, ties to even. `amount` is from 1 to 31 and `word` is less
than `2 ^ 32 - 2 ^ (amount - 1)`. -/
def roundOff (word amount : Operand) : Builder Operand := do
  let quotient ← shiftRight word amount
  let odd ← bitAnd quotient 1
  let half ← shiftLeft 1 (← subtract amount 1)
  let raised ← add (← add word (← subtract half 1)) odd
  shiftRight raised amount

/-- The fraction of a `binary32` magnitude with the bit in front of it. -/
def significandOf (magnitude : Operand) : Builder Operand := do
  bitOr (← bitAnd magnitude 0x7fffff) 0x800000

def f32ToE5m2 : Program := .unary fun word => do
  let sign ← bitAnd (← shiftRight word 24) 0x80
  let magnitude ← bitAnd word 0x7fffffff
  let normal ← roundOff (← subtract magnitude 0x38000000) 21
  let exponent ← minimum (← shiftRight magnitude 23) 112
  let distance ← minimum (← subtract 134 exponent) 31
  let subnormal ← roundOff (← significandOf magnitude) distance
  let limited ← minimum normal 0x7c
  let number ← selectLess magnitude 0x38800000 subnormal limited
  let result ← selectLess 0x7f800000 magnitude 0x7e number
  return [← bitOr sign result]

def f16ToE5m2 : Program := .unary fun word => do
  let sign ← bitAnd (← shiftRight word 8) 0x80
  let magnitude ← bitAnd word 0x7fff
  let result ← selectLess 0x7c00 magnitude 0x7e (← roundOff magnitude 8)
  return [← bitOr sign result]

def f32ToBf16 : Program := .unary fun word => do
  let sign ← bitAnd (← shiftRight word 16) 0x8000
  let magnitude ← bitAnd word 0x7fffffff
  let result ← selectLess 0x7f800000 magnitude 0x7fc0 (← roundOff magnitude 16)
  return [← bitOr sign result]

def e5m2ToBf16 : Program := .unary fun word => do
  let sign ← shiftLeft (← bitAnd word 0x80) 8
  let magnitude ← bitAnd word 0x7f
  let normal ← add (← shiftLeft magnitude 5) 0x3800
  let one ← selectEqual magnitude 1 0x3780 0
  let two ← selectEqual magnitude 2 0x3800 one
  let subnormal ← selectEqual magnitude 3 0x3840 two
  let number ← selectLess magnitude 4 subnormal normal
  let special ← selectEqual magnitude 0x7c 0x7f80 0x7fc0
  let result ← selectLess magnitude 0x7c number special
  return [← bitOr sign result]

def f32ToBool : Program := .unary fun word => do
  return [← selectEqual (← bitAnd word 0x7fffffff) 0 0 1]

def f16ToBool : Program := .unary fun word => do
  return [← selectEqual (← bitAnd word 0x7fff) 0 0 1]

/-- For integers of up to 32 bits. -/
def integerToBool : Program := .unary fun word => do
  return [← selectEqual word 0 0 1]

def integer64ToBool : Program := .binary fun low high => do
  return [← selectEqual (← bitOr low high) 0 0 1]

/-- For integers of up to 32 bits. -/
def integerToByte : Program := .unary fun word => do
  return [← bitAnd word 0xff]

def integer64ToByte : Program := .binary fun low _ => do
  return [← bitAnd low 0xff]

def s8ToU16 : Program := .unary fun word => do
  return [← selectLess word 0x80 word (← add word 0xff00)]

def f32ToS64 : Program := .unary fun word => do
  let magnitude ← bitAnd word 0x7fffffff
  let exponent ← shiftRight magnitude 23
  let significand ← significandOf magnitude
  let rightDistance ← minimum (← subtract 150 (← minimum exponent 150)) 31
  let shortened ← shiftRight significand rightDistance
  let leftDistance ← subtract exponent 150
  let withinWord ← bitAnd leftDistance 31
  let moved ← shiftLeft significand withinWord
  let carried ← shiftRight (← shiftRight significand 1) (← subtract 31 withinWord)
  let lengthenedLow ← selectLess leftDistance 32 moved 0
  let lengthenedHigh ← selectLess leftDistance 32 carried moved
  let low ← selectLess exponent 151 shortened lengthenedLow
  let high ← selectLess exponent 151 0 lengthenedHigh
  let borrow ← selectEqual low 0 0 1
  let negatedLow ← subtract 0 low
  let negatedHigh ← subtract (← subtract 0 high) borrow
  return [← selectLess word 0x80000000 low negatedLow, ← selectLess word 0x80000000 high negatedHigh]

end ArcModel.Workaround
