import Mathlib
import Submission.Lib.ForrelationSupport.Forrelation
import Submission.Lib.ForrelationSupport.GaussianExtension

namespace Submission.Obl.Forrelation__gaussian_block_gradient_moment

open Submission.Lib.ForrelationSupport

/-- The literal normalized path polynomial, in block coordinates. -/
noncomputable def smoothForm (k t : ℕ)
    (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), z (h, p h)) * pathWeight k t p) /
      ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

lemma smoothForm_eq_extension (k t : ℕ)
    (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) :
    smoothForm k t z =
      extensionDerivative (forrelation k t) (fun i => z (finProdFinEquiv.symm i)) ∅ := by
  classical
  have hpath (p : Fin (k + 2) → Fin (4 ^ t)) :
      (∑ a : Input k t,
        roundingDensity (fun i => z (finProdFinEquiv.symm i)) a *
          ∏ h, bitSign (a (finProdFinEquiv (h, p h)))) = ∏ h, z (h, p h) := by
    let S : Finset (Fin (k + 2) × Fin (4 ^ t)) :=
      Finset.univ.image (fun h => (h, p h))
    have hi : Function.Injective (fun h : Fin (k + 2) => (h, p h)) :=
      fun _ _ h => congrArg Prod.fst h
    have hh := roundingDensity_character_sum_equiv
      (finProdFinEquiv : Fin (k + 2) × Fin (4 ^ t) ≃ Fin ((k + 2) * 4 ^ t)) z S
    simp only [S, Finset.prod_image hi.injOn] at hh
    simp_rw [roundingDensity_pullback finProdFinEquiv] at hh
    simpa only [bitSign] using hh
  rw [extensionDerivative_empty]
  simp only [forrelation, ← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  unfold smoothForm
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hpath]

lemma differentiable_smoothForm (k t : ℕ) : Differentiable ℝ (smoothForm k t) := by
  unfold smoothForm
  fun_prop


lemma fderiv_smoothForm (k t : ℕ)
    (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) (hj : Fin (k + 2) × Fin (4 ^ t)) :
    fderiv ℝ (smoothForm k t) z (Pi.single hj 1) =
      extensionDerivative (forrelation k t) (fun i => z (finProdFinEquiv.symm i))
        {finProdFinEquiv hj} := by
  classical
  let y : Fin ((k + 2) * 4 ^ t) → ℝ := fun i => z (finProdFinEquiv.symm i)
  have hu (s : ℝ) :
      (fun i => Function.update z hj s (finProdFinEquiv.symm i)) =
        Function.update y (finProdFinEquiv hj) s := by
    funext i
    by_cases hi : i = finProdFinEquiv hj
    · subst i
      simp [y]
    · have hn : finProdFinEquiv.symm i ≠ hj := by
        intro he
        exact hi (by rw [← he, Equiv.apply_symm_apply])
      rw [Function.update_of_ne hn, Function.update_of_ne hi]
  have heq : (fun s => smoothForm k t (Function.update z hj s)) =
      (fun s => extensionDerivative (forrelation k t)
        (Function.update y (finProdFinEquiv hj) s) ∅) := by
    funext s
    rw [smoothForm_eq_extension, hu]
  have hext := hasDerivAt_extensionDerivative_update (forrelation k t) y ∅
    (finProdFinEquiv hj)
  rw [← heq] at hext
  have hext' : HasDerivAt (fun s => smoothForm k t (Function.update z hj s))
      (extensionDerivative (forrelation k t) y {finProdFinEquiv hj}) (z hj) := by
    have hy : y (finProdFinEquiv hj) = z hj := by
      change z (finProdFinEquiv.symm (finProdFinEquiv hj)) = z hj
      rw [Equiv.symm_apply_apply]
    simpa only [Finset.notMem_empty, ↓reduceIte, Finset.insert_empty, hy] using hext
  have hcomp := ((differentiable_smoothForm k t z).hasFDerivAt).comp_hasDerivAt_of_eq
    (z hj) (hasDerivAt_update z hj (z hj)) (by simp)
  exact hcomp.unique hext'

end Submission.Obl.Forrelation__gaussian_block_gradient_moment
