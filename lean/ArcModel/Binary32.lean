module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The IEEE 754 `binary32` reading of a 32-bit pattern. -/

namespace ArcModel.Binary32

def signField (bits : UInt32) : Nat := bits.toNat / 2 ^ 31

def exponentField (bits : UInt32) : Nat := bits.toNat / 2 ^ 23 % 2 ^ 8

def fractionField (bits : UInt32) : Nat := bits.toNat % 2 ^ 23

def IsFinite (bits : UInt32) : Prop := exponentField bits ≠ 255

def IsNaN (bits : UInt32) : Prop := exponentField bits = 255 ∧ fractionField bits ≠ 0

instance (bits : UInt32) : Decidable (IsNaN bits) := by unfold IsNaN; infer_instance

def significand (bits : UInt32) : Nat :=
  if exponentField bits = 0 then fractionField bits else 2 ^ 23 + fractionField bits

/-- Exponent of the last place: subnormal numbers share the one of the smallest normal numbers. -/
def lastPlaceExponent (bits : UInt32) : Int := max (exponentField bits : Int) 1 - 150

/-- The number a finite pattern stands for. -/
noncomputable def toReal (bits : UInt32) : ℝ :=
  (-1) ^ signField bits * significand bits * (2 : ℝ) ^ lastPlaceExponent bits

/-- Distance between neighbouring numbers with the exponent of a finite pattern. -/
noncomputable def ulp (bits : UInt32) : ℝ := (2 : ℝ) ^ lastPlaceExponent bits

end ArcModel.Binary32
