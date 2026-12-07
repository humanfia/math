-- Adapted from: here:o005
import Submission.Lib.LeeComputation.LeeCircles
import Submission.Lib.LeeComputation.MatrixRank
import Submission.Lib.LeeFiltered

namespace Submission.Lib.LeeComputation

open Lib.BraidLee Lib.LeeFiltered

variable {b : KnotBraid}

local instance enumCircle (s : Resolution b) : Fintype (Circle s) :=
  Fintype.ofEquiv _ (circleEquiv s).symm

local instance decideCircle (s : Resolution b) : DecidableEq (Circle s) :=
  (circleEquiv s).decidableEq

private def countOnes (s : Resolution b) := Fintype.card {j : Crossing b // s j = true}

private def countX (a : Enhancement b) := Fintype.card {c : Circle a.1 // a.2 c = true}

private def degreeH (a : Enhancement b) : ℤ :=
  (countOnes a.1 : ℤ) - (b.word.countP (· < 0) : ℤ)

private def degreeQ (a : Enhancement b) : ℤ :=
  (Fintype.card (Circle a.1) : ℤ) - 2 * (countX a : ℤ) + (countOnes a.1 : ℤ) +
    (b.word.countP (· > 0) : ℤ) - 2 * (b.word.countP (· < 0) : ℤ)

private theorem h_eq (a : Enhancement b) : degreeH a = homDegree a := by
  delta homDegree ones degreeH countOnes
  simp only [Nat.card_eq_fintype_card]

private theorem q_eq (a : Enhancement b) : degreeQ a = quantumDegree a := by
  delta quantumDegree ones xCount degreeQ countX countOnes
  simp only [Nat.card_eq_fintype_card]

local instance decBasis (a : Enhancement b) (i : ℤ) : Decidable (homDegree a = i) :=
  decidable_of_iff (degreeH a = i) (by rw [h_eq])

local instance decHigh (a : Enhancement b) : Decidable (1 ≤ quantumDegree a) :=
  decidable_of_iff (1 ≤ degreeQ a) (by rw [q_eq])

local instance decLow (a : Enhancement b) : Decidable (quantumDegree a < 1) :=
  decidable_of_iff (degreeQ a < 1) (by rw [q_eq])

private def saddleTest (j : Crossing b) (a z : Enhancement b) : Prop :=
  (∀ p : Node b, (∀ q : Node b, incident j q → circleOf a.1 p ≠ circleOf a.1 q) →
    a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p)) ∧
  ((Fintype.card (Circle a.1) = Fintype.card (Circle z.1) + 1 ∧ countX a % 2 = countX z % 2) ∨
    (Fintype.card (Circle z.1) = Fintype.card (Circle a.1) + 1 ∧ countX a % 2 ≠ countX z % 2))

local instance decIncident (j : Crossing b) (q : Node b) : Decidable (incident j q) := by
  delta incident atCrossing
  infer_instance

local instance decSaddle (j : Crossing b) (a z : Enhancement b) : Decidable (saddleTest j a z) := by
  delta saddleTest
  infer_instance

private theorem saddle_iff (j : Crossing b) (a z : Enhancement b) :
    saddleTest j a z ↔ saddleLabels j a z := by
  delta saddleTest saddleLabels countX xCount
  simp only [Nat.card_eq_fintype_card]

local instance decEdge (j : Crossing b) (s t : Resolution b) : Decidable (cubeEdge j s t) := by
  delta cubeEdge
  infer_instance

/-- The finite signed coefficient on enhanced resolutions, evaluated using
representative nodes and the two parity tests for the Lee saddle. -/
def exactCoefficient (a z : Enhancement b) : ℚ :=
  ∑ j : Crossing b, if cubeEdge j a.1 z.1 ∧ saddleTest j a z then
      (-1 : ℚ) ^ Fintype.card {k : Crossing b // k < j ∧ a.1 k = true}
    else 0

theorem exactCoefficient_eq (a z : Enhancement b) : exactCoefficient a z = coefficient a z := by
  delta exactCoefficient coefficient
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : cubeEdge j a.1 z.1 ∧ saddleTest j a z
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, (saddle_iff _ _ _).mp h.2⟩, Nat.card_eq_fintype_card]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, (saddle_iff _ _ _).mpr h'.2⟩)]

/-- The four integers in the rank formula, as separate checkable outputs. -/
structure RankTerms where
  highDimension : ℕ
  outgoingOnHigh : ℕ
  incoming : ℕ
  projectionToLow : ℕ
  deriving Repr, DecidableEq

def RankTerms.value (t : RankTerms) : ℤ :=
  (t.highDimension : ℤ) - t.outgoingOnHigh - t.incoming + t.projectionToLow

def evaluateRank (b : KnotBraid) : RankTerms where
  highDimension := Fintype.card (High b)
  outgoingOnHigh := (computedMatrixRank (I := Basis b 1) (J := High b) fun z a =>
    exactCoefficient a.val.val z.val).val
  incoming := (computedMatrixRank (I := Basis b 0) (J := Basis b (-1)) fun z a =>
    exactCoefficient a.val z.val).val
  projectionToLow := (computedMatrixRank (I := Low b) (J := Basis b (-1)) fun z a =>
    exactCoefficient a.val z.val.val).val

/-- Agreement with the three matrix ranks and the cardinality in the frozen definition. -/
theorem evaluateRank_eq (b : KnotBraid) : (evaluateRank b).value = rankAtOne b := by
  let B : Matrix (Basis b 1) (High b) ℚ := fun z a => exactCoefficient a.val.val z.val
  let A : Matrix (Basis b 0) (Basis b (-1)) ℚ := fun z a => exactCoefficient a.val z.val
  let L : Matrix (Low b) (Basis b (-1)) ℚ := fun z a => exactCoefficient a.val z.val.val
  have hB : B = (differential b 0).submatrix id Subtype.val :=
    Matrix.ext fun z a => exactCoefficient_eq a.val.val z.val
  have hA : A = inMatrix b := Matrix.ext fun z a => exactCoefficient_eq a.val z.val
  have hL : L = (inMatrix b).submatrix Subtype.val id :=
    Matrix.ext fun z a => exactCoefficient_eq a.val z.val.val
  change (Fintype.card (High b) : ℤ) - (computedMatrixRank B).val - (computedMatrixRank A).val +
    (computedMatrixRank L).val = _
  rw [(computedMatrixRank B).property, (computedMatrixRank A).property,
    (computedMatrixRank L).property, hB, hA, hL]
  delta rankAtOne
  dsimp only
  rw [← Nat.card_eq_fintype_card (α := High b)]
  have hi : Fintype.ofFinite (Basis b (-1)) = (inferInstance : Fintype (Basis b (-1))) :=
    Subsingleton.elim _ _
  have hh : Fintype.ofFinite (High b) = (inferInstance : Fintype (High b)) :=
    Subsingleton.elim _ _
  rw [hi, hh]
  rfl

end Submission.Lib.LeeComputation
