-- From this LOT tree, o064/x0166 at 150d5db, FixedSignature.lean.
-- Adapted from this LOT tree, o060/x0158 at a9727dc, FixedSignature.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
import Submission.Lib.FiniteMorseApproximation.Family
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # The frozen Morse index in real and complex diagonal coordinates -/

noncomputable section
namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature

open Module Function Set
open scoped ContDiff
open Submission.Lib.FiniteMorseApproximation FixedBlocks

variable {b c : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev quadratic (B : V →L[ℝ] V →L[ℝ] ℝ) : QuadraticForm ℝ V := LinearMap.BilinMap.toQuadraticMap B.toLinearMap₁₂

/-- The negative signature is the supremum of dimensions of subspaces on
which the diagonal of the bilinear form is strictly negative off zero. -/
theorem negative_dimension [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) :
    sSup {n | ∃ W : Submodule ℝ V, finrank ℝ W = n ∧ ∀ v ∈ W, v ≠ 0 → B v v < 0} = sigNeg (quadratic B) := by
  let Q := quadratic B
  rw [← (sigNeg_isGreatest Q).csSup_eq]
  congr 1
  ext n
  constructor
  · rintro ⟨W,rfl,neg⟩
    refine ⟨W,rfl,fun v hv => ?_⟩
    exact neg_pos.mpr (neg v v.property (by simpa using hv))
  · rintro ⟨W,rfl,neg⟩
    refine ⟨W,rfl,fun v hv nz => ?_⟩
    exact neg_pos.mp (neg ⟨v,hv⟩ (fun h => nz (congrArg Subtype.val h)))

/-- The frozen Morse index equals the negative signature of the Hessian. -/
theorem index_eq_sigNeg (f : State b c → ℝ) (x : State b c) :
    index f x = sigNeg (quadratic (Hess f x)) := negative_dimension _

private def parts (c : ℕ) : (Fin c → ℂ) ≃ₗ[ℝ] (Fin c ⊕ Fin c → ℝ) where
  toFun z := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
  invFun f i := ⟨f (.inl i),f (.inr i)⟩
  left_inv _ := rfl
  right_inv f := funext fun i => by cases i <;> rfl
  map_add' x y := funext fun i => by cases i <;> rfl
  map_smul' r x := funext fun i => by cases i <;> simp [Pi.smul_apply]

private def combined (b c : ℕ) : State b c ≃ₗ[ℝ] (Fin b ⊕ (Fin c ⊕ Fin c) → ℝ) :=
  ((LinearEquiv.refl ℝ _).prodCongr (parts c)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm

private theorem combined_energy (w : Fin b → ℝ) (q : Fin c → ℝ) (v : State b c) :
    QuadraticMap.weightedSumSquares ℝ (Sum.elim w (Sum.elim q q)) (combined b c v) =
      (∑ i, w i * (v.1 i)^2) + ∑ i, q i * ‖v.2 i‖^2 := by
  rw [QuadraticMap.weightedSumSquares_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i, w i * (v.1 i * v.1 i)) +
    ((∑ i, q i * ((v.2 i).re * (v.2 i).re)) + ∑ i, q i * ((v.2 i).im * (v.2 i).im)) = _
  rw [← Finset.sum_add_distrib]
  simp only [sq,Complex.norm_mul_self_eq_normSq,Complex.normSq_apply,mul_add]

private theorem negatives_sum {ι κ : Type*} [Finite ι] [Finite κ] (w : ι → ℝ) (q : κ → ℝ) :
    {i | Sum.elim w q i < 0}.ncard = {i | w i < 0}.ncard + {i | q i < 0}.ncard := by
  have h : {i | Sum.elim w q i < 0} = Sum.inl '' {i | w i < 0} ∪ Sum.inr '' {i | q i < 0} := by
    ext i
    cases i <;> simp
  rw [h,ncard_union_eq disjoint_image_inl_image_inr,ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

/-- A complex negative weight contributes two to the ordinary real Morse index. -/
theorem index_diagonal (f : State b c → ℝ) (x : State b c)
    (eR : (Fin b → ℝ) ≃ₗ[ℝ] (Fin b → ℝ)) (eC : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ))
    (w : Fin b → ℝ) (q : Fin c → ℝ)
    (diag : ∀ v : State b c, Hess f x v v = (∑ i, w i * (eR v.1 i)^2) + ∑ i, q i * ‖eC v.2 i‖^2) :
    index f x = {i | w i < 0}.ncard + 2 * {i | q i < 0}.ncard := by
  let e := (eR.prodCongr (eC.restrictScalars ℝ)).trans (combined b c)
  have iso : (quadratic (Hess f x)).Equivalent (QuadraticMap.weightedSumSquares ℝ (Sum.elim w (Sum.elim q q))) :=
    ⟨{toLinearEquiv := e, map_app' := fun v => (combined_energy w q (eR v.1,eC v.2)).trans (diag v).symm}⟩
  rw [index_eq_sigNeg, QuadraticForm.sigNeg_of_equiv_weightedSumSquares iso,negatives_sum,negatives_sum,two_mul]

/-- An injective symmetric form has no zero coefficient in any diagonalization. -/
theorem diagonal_ne {ι : Type*} [Fintype ι] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (sym : ∀ u v, B u v = B v u) (inj : Injective B) (e : V ≃ₗ[ℝ] (ι → ℝ))
    (w : ι → ℝ) (diag : ∀ v, B v v = ∑ i, w i * (e v i)^2) (i : ι) : w i ≠ 0 := by
  classical
  intro hzero
  let v := e.symm (Pi.single i 1)
  have same (u : V) : B (u+v) (u+v) = B u u := by
    rw [diag,diag]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,hzero]
    · simp [v,hj]
  have bv : B v v = 0 := by simpa using same 0
  have null : B v = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have eq := same u
    simp only [map_add,add_apply,bv,add_zero,← sym v u] at eq
    change B v u = 0
    linarith only [eq]
  have vz := congrArg e (inj (null.trans (map_zero _).symm))
  have ii := congrFun vz i
  simp [v] at ii

/-- For a regular fixed orbit every coordinate weight is nonzero. -/
theorem regular_weights (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f) (u : Fin b → ℝ)
    (reg : regularOrbit f (u,0)) (eR : (Fin b → ℝ) ≃ₗ[ℝ] (Fin b → ℝ))
    (eC : (Fin c → ℂ) ≃ₗ[ℂ] (Fin c → ℂ)) (w : Fin b → ℝ) (q : Fin c → ℝ)
    (diag : ∀ v : State b c, Hess f (u,0) v v = (∑ i, w i * (eR v.1 i)^2) + ∑ i, q i * ‖eC v.2 i‖^2) :
    (∀ i, w i ≠ 0) ∧ ∀ i, q i ≠ 0 := by
  let e := (eR.prodCongr (eC.restrictScalars ℝ)).trans (combined b c)
  have inj : Injective (Hess f (u,0)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := (reg v).mp hv
    have fixed_phase : phase ((u,0) : State b c) = 0 := by simp [phase]
    simpa only [fixed_phase,Submodule.span_zero_singleton,Submodule.mem_bot] using h
  have h := diagonal_ne (Hess f (u,0)) (hf.contDiffAt.isSymmSndFDerivAt (by simp)) inj e
    (Sum.elim w (Sum.elim q q)) (fun v => by
      change Hess f (u,0) v v = ∑ i, Sum.elim w (Sum.elim q q) i * ((combined b c) (eR v.1,eC v.2) i)^2
      have eq := (diag v).trans (combined_energy w q (eR v.1,eC v.2)).symm
      simpa only [QuadraticMap.weightedSumSquares_apply,smul_eq_mul,sq] using eq)
  exact ⟨fun i => h (.inl i),fun i => h (.inr (.inl i))⟩

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature
