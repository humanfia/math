-- From this LOT tree, o064/x0166 at 150d5db, FixedQuadraticModel.lean.
-- Adapted from this LOT tree, o060/x0158 at a9727dc, FixedQuadraticModel.lean.
import Mathlib
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature

/-! # Positive and negative circle representations at a regular fixed field -/

noncomputable section
namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedDiagonal

open Submission.Lib.FiniteMorseApproximation FixedBlocks Set
open scoped ContDiff Classical

private def splitCoords {ι : Type*} [Fintype ι] (K : Type*) [RCLike K] (N : Set ι) :
    (ι → K) ≃L[K] EuclideanSpace K N × EuclideanSpace K ↥(Nᶜ) :=
  let E : (ι → K) ≃ₗ[K] (N → K) × (↥(Nᶜ) → K) := {
    toEquiv := Equiv.piEquivPiSubtypeProd (· ∈ N) (fun _ => K)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  E.toContinuousLinearEquiv.trans ((EuclideanSpace.equiv N K).symm.prodCongr (EuclideanSpace.equiv ↥(Nᶜ) K).symm)

private theorem split_norm {ι : Type*} [Fintype ι] (K : Type*) [RCLike K] (w : ι → ℝ)
    (unit : ∀ i, w i = -1 ∨ w i = 1) (z : ι → K) :
    let E := splitCoords K {i | w i < 0}
    (∑ i, w i * ‖z i‖^2) = ‖(E z).2‖^2 - ‖(E z).1‖^2 := by
  let N := {i | w i < 0}
  have neg (i : N) : w i = -1 := (unit i).resolve_right (fun e => by
    have h : w i < 0 := i.property
    rw [e] at h
    norm_num at h)
  have pos (i : ↥(Nᶜ)) : w i = 1 := (unit i).resolve_left (fun e => i.property (show w i < 0 from by rw [e]; norm_num))
  dsimp only
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change (∑ i, w i * ‖z i‖^2) = (∑ i : ↥(Nᶜ), ‖z i‖^2) - ∑ i : N, ‖z i‖^2
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ N) (fun i => w i * ‖z i‖^2)]
  change (∑ i : N, w i * ‖z i‖^2) + (∑ i : ↥(Nᶜ), w i * ‖z i‖^2) = _
  simp only [neg,pos,neg_one_mul,one_mul,Finset.sum_neg_distrib]
  abel

/-- The signed Euclidean model for any finite real normal slice. -/
theorem real_model {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (sym : ∀ x y, B x y = B y x) (inj : Function.Injective B) :
    ∃ (D : Set (Fin (Module.finrank ℝ V))) (r : V ≃L[ℝ] EuclideanSpace ℝ D × EuclideanSpace ℝ ↥(Dᶜ)),
      (∀ v, B v v = ‖(r v).2‖^2 - ‖(r v).1‖^2) ∧ sigNeg (FixedSignature.quadratic B) = D.ncard := by
  obtain ⟨w,hw,⟨e⟩⟩ := (FixedSignature.quadratic B).equivalent_one_zero_neg_one_weighted_sum_squared
  have diag (v : V) : B v v = ∑ i, w i * (e v i)^2 := by
    change FixedSignature.quadratic B v = _
    rw [← e.map_app,QuadraticMap.weightedSumSquares_apply]
    simp only [sq,smul_eq_mul]
  have nz := FixedSignature.diagonal_ne B sym inj e.toLinearEquiv w diag
  have unit (i) := (hw i).imp_right (fun h => h.resolve_left (nz i))
  let D := {i | w i < 0}
  refine ⟨D,e.toLinearEquiv.toContinuousLinearEquiv.trans (splitCoords ℝ D),fun v => ?_,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩⟩
  have split := split_norm ℝ w unit (e v)
  simp only [Real.norm_eq_abs,sq_abs] at split
  exact (diag v).trans split

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedDiagonal
