import Submission.Phi41Data
import Submission.QPowerData41_01
import Mathlib.Tactic.Eval

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41LeadingCoeff (i j : Nat) : Int :=
  if (i = 42 && j = 0) || (i = 0 && j = 42) then 1 else 0

def phi41CoeffStep (i j : Nat) (s : Int) (t : Phi41Coeff) : Int :=
  if t.i = t.j then
    if i = t.i && j = t.j then s + t.c else s
  else if (i = t.i && j = t.j) || (i = t.j && j = t.i) then s + t.c else s

def phi41CoeffOf (coeffs : Array Phi41Coeff) (i j : Nat) : Int :=
  coeffs.foldl (phi41CoeffStep i j) (phi41LeadingCoeff i j)

def phi41CoeffFromData (i j : Nat) : Int :=
  phi41CoeffOf phi41Coeffs i j

def phi41CoeffTable : Array Int :=
  eval% ((List.range 43).flatMap fun i =>
    (List.range (43 - i)).map fun offset =>
      phi41CoeffFromData i (i + offset)).toArray

def phi41CoefficientBound : Nat := 10 ^ 609

def phi41CoeffIndex (i j : Nat) : Nat :=
  let low := min i j
  let high := max i j
  low * 43 - low * (low - 1) / 2 + (high - low)

def phi41CoeffRaw (i j : Nat) : Int :=
  phi41CoeffTable[phi41CoeffIndex i j]!

def phi41CoeffPart (positive : Bool) (i j : Nat) : Nat :=
  min (if positive then (phi41CoeffRaw i j).toNat
    else (-phi41CoeffRaw i j).toNat) (phi41CoefficientBound - 1)

def phi41Coeff (i j : Nat) : Int :=
  (phi41CoeffPart true i j : Int) - (phi41CoeffPart false i j : Int)

lemma phi41CoeffPart_comm (positive : Bool) (i j : Nat) :
    phi41CoeffPart positive i j = phi41CoeffPart positive j i := by
  simp [phi41CoeffPart, phi41CoeffRaw, phi41CoeffIndex, min_comm, max_comm]

lemma phi41Coeff_comm (i j : Nat) : phi41Coeff i j = phi41Coeff j i := by
  simp only [phi41Coeff, phi41CoeffPart_comm]

lemma phi41CoeffPart_lt (positive : Bool) (i j : Nat) :
    phi41CoeffPart positive i j < phi41CoefficientBound := by
  exact (Nat.min_le_right _ _).trans_lt
    (Nat.sub_one_lt (by norm_num [phi41CoefficientBound]))

end Submission.Helpers
