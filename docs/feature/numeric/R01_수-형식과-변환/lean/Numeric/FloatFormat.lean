module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Floating-point formats and the numbers their bit patterns stand for. -/

namespace ArcModel

open Float.Model

/-- `core` gives the field widths. In a format without infinities every exponent field holds
numbers, and only the pattern with all magnitude bits set is a NaN. -/
structure FloatFormat where
  core : Format
  hasInfinity : Bool := true

namespace FloatFormat

def binary16 : FloatFormat := { core := { mantissaBitsWithoutImplicit := 10, exponentBits := 5 } }
def bfloat16 : FloatFormat := { core := { mantissaBitsWithoutImplicit := 7, exponentBits := 8 } }
def tensorFloat32 : FloatFormat :=
  { core := { mantissaBitsWithoutImplicit := 10, exponentBits := 8 } }
def float8E5M2 : FloatFormat := { core := { mantissaBitsWithoutImplicit := 2, exponentBits := 5 } }
def float8E4M3 : FloatFormat :=
  { core := { mantissaBitsWithoutImplicit := 3, exponentBits := 4 }, hasInfinity := false }
def binary32 : FloatFormat := { core := Format.binary32 }
def binary64 : FloatFormat := { core := Format.binary64 }

def all : List FloatFormat :=
  [binary16, bfloat16, tensorFloat32, float8E5M2, float8E4M3, binary32, binary64]

variable (format : FloatFormat)

def fractionBits : Nat := format.core.mantissaBitsWithoutImplicit

def width : Nat := format.core.numBits

/-- Exponent of the last place of the subnormal numbers. -/
def minExponent : Int := format.core.minExponent

/-- The bits below the sign bit. -/
def magnitudeOf (bits : Nat) : Nat := bits % 2 ^ (format.width - 1)

def isNegative (bits : Nat) : Bool := bits / 2 ^ (format.width - 1) % 2 == 1

def withSign (negative : Bool) (magnitude : Nat) : Nat :=
  if negative then 2 ^ (format.width - 1) + magnitude else magnitude

def infinityMagnitude : Nat := (2 ^ format.core.exponentBits - 1) * 2 ^ format.fractionBits

def maxFiniteMagnitude : Nat :=
  if format.hasInfinity then format.infinityMagnitude - 1 else 2 ^ (format.width - 1) - 2

def nanMagnitude : Nat :=
  if format.hasInfinity then format.infinityMagnitude + 2 ^ (format.fractionBits - 1)
  else 2 ^ (format.width - 1) - 1

def minNormalMagnitude : Nat := 2 ^ format.fractionBits

/-- Splits the magnitude into the significand and the exponent of its last place, reading every
exponent field as a number. -/
def splitMagnitude (magnitude : Nat) : Nat × Int :=
  let field := magnitude / 2 ^ format.fractionBits
  let fraction := magnitude % 2 ^ format.fractionBits
  if field = 0 then (fraction, format.minExponent)
  else (2 ^ format.fractionBits + fraction, format.minExponent + (field - 1 : Nat))

def decode (bits : Nat) : UnpackedFloat :=
  if format.hasInfinity then UnpackedFloat.unpack format.core (BitVec.ofNat _ bits)
  else
    let sign : UnpackedFloat.Sign := if format.isNegative bits then .negative else .positive
    let magnitude := format.magnitudeOf bits
    if magnitude = format.nanMagnitude then .notANumber
    else
      let (significand, exponent) := format.splitMagnitude magnitude
      if positive : 0 < significand then .finite sign significand exponent positive
      else .zero sign

def IsNaN (bits : Nat) : Prop := format.maxFiniteMagnitude + 1 ≤ format.magnitudeOf bits ∧
  ¬(format.hasInfinity ∧ format.magnitudeOf bits = format.infinityMagnitude)

instance (bits : Nat) : Decidable (format.IsNaN bits) := by unfold IsNaN; infer_instance

end FloatFormat

/-- What a pattern stands for. A zero keeps its sign. -/
inductive Meaning where
  | nan
  | infinity (negative : Bool)
  | number (negative : Bool) (magnitude : ℝ)

namespace FloatFormat

/-- The nonnegative number with the given magnitude bits, reading every exponent field as a number.
The sequence goes on beyond the largest finite number of the format. -/
noncomputable def gridValue (format : FloatFormat) (magnitude : Nat) : ℝ :=
  (format.splitMagnitude magnitude).1 * (2 : ℝ) ^ (format.splitMagnitude magnitude).2

noncomputable def meaning (format : FloatFormat) (bits : Nat) : Meaning :=
  match format.decode bits with
  | .notANumber => .nan
  | .infinity sign => .infinity (sign == .negative)
  | .zero sign => .number (sign == .negative) 0
  | .finite sign mantissa exponent _ => .number (sign == .negative) (mantissa * (2 : ℝ) ^ exponent)

end FloatFormat

end ArcModel
