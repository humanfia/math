-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ClosedBraid.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawEnhancements
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SignedCoordinates

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle Matrix
open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Submission.Obl.Piccirillo__leeKnotHomologyDimension
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteState Pattern.finiteInside ColorBundle.finiteGen
  ColorBundle.fiberFinite packetCircleFintype

namespace SignedChart
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
  (s : SignedChart A I) (P : FilteredProblem I)

theorem differential_at (z a : A) :
    (s.problem P).D z a = s.sign z * P.D (s.index z) (s.index a) * s.sign a := by
  rw [s.differential,diag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

theorem evaluation_at (z : Unit) (a : A) :
    (s.problem P).U z a = P.U z (s.index a) * s.sign a := by
  rw [s.evaluation,diag,Matrix.mul_diagonal]
  rfl

end SignedChart

namespace CircleChart
variable {B : Type} [IsEmpty B] {b : KnotBraid} {n : ℕ} {A : RawWord B}
  (K : CircleChart A.shape b) (C : CornerChart b) (order : Crossing b ≃ Fin n) (φ : B → Bool)

def signed : SignedChart (A.shape.bundle.Fiber φ) (Enhancement b) where
  index := K.closedIndex φ
  sign z := CornerChart.sign order (K.states z.val.1)
  square _ := CornerChart.sign_sq _ _

private def weight : Matrix (A.shape.bundle.Fiber φ) (A.shape.bundle.Fiber φ) ℂ :=
  Matrix.diagonal fun i => ((K.signed order φ).sign i : ℂ)

private theorem weight_commutes : K.weight order φ * A.shape.characters φ =
    A.shape.characters φ * K.weight order φ := by
  ext z a
  rw [weight,Matrix.diagonal_mul,Matrix.mul_diagonal]
  obtain ⟨⟨s,y⟩,hy⟩ := z
  obtain ⟨⟨t,x⟩,hx⟩ := a
  change (CornerChart.sign order (K.states s) : ℂ) * A.shape.coefficient ⟨s,y⟩ ⟨t,x⟩ =
    A.shape.coefficient ⟨s,y⟩ ⟨t,x⟩ * (CornerChart.sign order (K.states t) : ℂ)
  by_cases h : s = t
  · subst t; exact mul_comm _ _
  · rw [A.shape.coefficient_diff h,mul_zero,zero_mul]

private theorem signed_full :
    complexMatrix ((K.signed order φ).problem (FilteredProblem.braidProblem b)).D =
      K.weight order φ * (leeMatrix b).submatrix (K.closedIndex φ) (K.closedIndex φ) * K.weight order φ := by
  ext z a
  change (((K.signed order φ).problem (FilteredProblem.braidProblem b)).D z a : ℂ) = _
  rw [SignedChart.differential_at,weight,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Rat.cast_mul]
  rfl

/-- The standard differential of the scanned raw cube is a signed rational
reindexing of the frozen differential, once each colored leaf has been read
on its four original arcs. -/
theorem full_agrees
    (reads : ∀ z : A.shape.bundle.Fiber φ, A.leaves z = List.ofFn (C.leaf order (K.closedIndex φ z))) :
    complexMatrix ((K.signed order φ).problem (FilteredProblem.braidProblem b)).D = A.cube.full φ := by
  let e := K.closedIndex φ
  let S := A.shape.characters φ
  let G := K.weight order φ
  let M := (leeMatrix b).submatrix e e
  let N := (coloredMatrix b).submatrix e e
  have hs : S = (characters b).submatrix e e := K.characters_closed φ
  have hMN : M * S = S * N := by
    rw [hs]
    change (leeMatrix b).submatrix e e * (characters b).submatrix e e =
      (characters b).submatrix e e * (coloredMatrix b).submatrix e e
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,leeMatrix_characters]
  have hG : G * S = S * G := K.weight_commutes order φ
  have hC : A.cube.color φ = G * N * G := by
    ext z a
    rw [A.color_entry,reads z,reads a,C.value]
    dsimp only [G,weight]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  have he : A.cube.full φ * S = S * A.cube.color φ := by
    have h := congrFun A.cube.differential φ
    rw [A.cube.basis] at h
    exact h
  have u : IsUnit S := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨A.cube.frame.color φ,?_⟩
    have h := congrFun A.cube.frame.right_inv φ
    rw [A.cube.basis] at h
    exact h
  apply u.mul_right_cancel
  rw [K.signed_full,he,hC]
  change G*M*G*S = S*(G*N*G)
  calc
    _ = G*(M*S)*G := by rw [Matrix.mul_assoc (G*M),hG]; simp only [Matrix.mul_assoc]
    _ = G*(S*N)*G := by rw [hMN]
    _ = _ := by rw [← Matrix.mul_assoc G S,hG]; simp only [Matrix.mul_assoc]

def realization (o : (A.shape.orientation A.oriented).Fiber φ)
    (grade : ∀ z, quantumDegree (K.closedIndex φ z) = A.shape.bundle.q z.val)
    (ori : K.states A.oriented = (allUnit b).1)
    (reads : ∀ z : A.shape.bundle.Fiber φ, A.leaves z = List.ofFn (C.leaf order (K.closedIndex φ z))) :
    Realization A.marked φ o where
  problem := (K.signed order φ).problem (FilteredProblem.braidProblem b)
  grade := funext grade
  differential := K.full_agrees C order φ reads
  evaluation := by
    ext u z
    change (((K.signed order φ).problem (FilteredProblem.braidProblem b)).U u z : ℂ) = _
    rw [SignedChart.evaluation_at]
    change (((if K.closedIndex φ z = allUnit b then 1 else 0 : ℚ) *
       CornerChart.sign order (K.states z.val.1) : ℚ) : ℂ) =
      ((if z.val = A.shape.unitGen A.oriented then 1 else 0 : ℚ) : ℂ)
    have huv := K.unit_closed φ _ ori z
    by_cases hz : z.val = A.shape.unitGen A.oriented
    · have e : K.states z.val.1 = CornerChart.negative (b := b) := by rw [hz]; exact ori
      rw [ite_eq_left (huv.mpr hz),ite_eq_left hz,e]
      simp [CornerChart.sign,TangleSigns.marked_vertical]
    · simp [hz,mt huv.mp hz]

end CircleChart
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
