import Submission.Obl.Forrelation__gaussian_rounding_noise.Glue

namespace Submission.Obl.Forrelation__gaussian_block_gradient_moment

open Submission.Lib.ForrelationSupport

private lemma signs_update (k t : ℕ) (a : Input k t)
    (x : Fin (k + 2) × Fin (4 ^ t)) (v : Bool) :
    Submission.Obl.Forrelation__gaussian_rounding_noise.signs k t
      (Function.update a (finProdFinEquiv x) v) =
      Function.update (Submission.Obl.Forrelation__gaussian_rounding_noise.signs k t a)
        x (if v then -1 else 1) := by
  classical
  funext y
  by_cases hy : y = x
  · subst y
    simp only [Submission.Obl.Forrelation__gaussian_rounding_noise.signs, Function.update_self]
  · have hn : finProdFinEquiv y ≠ finProdFinEquiv x :=
      fun he => hy (finProdFinEquiv.injective he)
    simp only [Submission.Obl.Forrelation__gaussian_rounding_noise.signs,
      Function.update_of_ne hn, Function.update_of_ne hy]

lemma halfDifference_eq_coordinateDifference (k t : ℕ)
    (a : Input k t) (x : Fin (k + 2) × Fin (4 ^ t)) :
    (forrelation k t (Function.update a (finProdFinEquiv x) false) -
      forrelation k t (Function.update a (finProdFinEquiv x) true)) / 2 =
      Submission.Obl.Forrelation__gaussian_rounding_noise.coordinateDifference k t x.1 x.2 a := by
  change (Submission.Obl.Forrelation__gaussian_rounding_noise.pathForm k t
      (Submission.Obl.Forrelation__gaussian_rounding_noise.signs k t
        (Function.update a (finProdFinEquiv x) false)) -
    Submission.Obl.Forrelation__gaussian_rounding_noise.pathForm k t
      (Submission.Obl.Forrelation__gaussian_rounding_noise.signs k t
        (Function.update a (finProdFinEquiv x) true))) / 2 = _
  rw [signs_update, signs_update]
  rfl

/-- The rounded Gaussian law has the exact uniform total discrete derivative energy. -/
lemma gaussianLaw_halfDifference_energy (k t : ℕ) :
    (∑ a : Input k t, gaussianLaw k t a *
      ∑ i : Fin ((k + 2) * 4 ^ t),
        ((forrelation k t (Function.update a i false) -
          forrelation k t (Function.update a i true)) / 2) ^ 2) =
      (k + 2 : ℝ) / (4 : ℝ) ^ t := by
  classical
  have hsum (a : Input k t) :
      (∑ i : Fin ((k + 2) * 4 ^ t),
        ((forrelation k t (Function.update a i false) -
          forrelation k t (Function.update a i true)) / 2) ^ 2) =
      ∑ x : Fin (k + 2) × Fin (4 ^ t),
        (Submission.Obl.Forrelation__gaussian_rounding_noise.coordinateDifference k t x.1 x.2 a) ^ 2 := by
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin (k + 2) × Fin (4 ^ t) ≃
      Fin ((k + 2) * 4 ^ t))]
    simp_rw [halfDifference_eq_coordinateDifference]
  simp_rw [hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmean (x : Fin (k + 2) × Fin (4 ^ t)) :
      (∑ a : Input k t, gaussianLaw k t a *
        (Submission.Obl.Forrelation__gaussian_rounding_noise.coordinateDifference k t x.1 x.2 a) ^ 2) =
      cubeMean (fun a : Input k t =>
        (Submission.Obl.Forrelation__gaussian_rounding_noise.coordinateDifference k t x.1 x.2 a) ^ 2) := by
    apply Submission.Obl.Forrelation__gaussian_rounding_noise.gaussianLaw_expectation_missing_block
      k t x.1
    intro a b hab
    rw [Submission.Obl.Forrelation__gaussian_rounding_noise.coordinateDifference_ignores_block
      k t x.1 x.2 a b hab]
  simp_rw [hmean]
  simpa only [cubeMean, Fintype.card_fin] using
    Submission.Obl.Forrelation__gaussian_rounding_noise.uniform_influence_sum k t

end Submission.Obl.Forrelation__gaussian_block_gradient_moment
