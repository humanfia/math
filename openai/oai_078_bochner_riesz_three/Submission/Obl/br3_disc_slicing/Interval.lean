import Mathlib

open MeasureTheory Set

namespace Submission.Obl.br3_disc_slicing

/-- The one-dimensional positive-part profile is supported in `[-1,1]`. -/
theorem integral_pospart_mul_eq_interval {p : ℝ} (hp : 0 < p) (g : ℝ → ℂ) :
    (∫ z : ℝ, ((max (1 - z ^ 2) 0 ^ p : ℝ) : ℂ) * g z) =
      ∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ p : ℝ) : ℂ) * g z := by
  have hs : ∀ z : ℝ, z ∉ Ioc (-1 : ℝ) 1 →
      ((max (1 - z ^ 2) 0 ^ p : ℝ) : ℂ) * g z = 0 := by
    intro z hz
    have hz' : 1 - z ^ 2 ≤ 0 := by
      by_cases h : -1 < z
      · have h' : 1 < z := lt_of_not_ge (fun h' => hz ⟨h, h'⟩)
        nlinarith
      · have h' : z ≤ -1 := le_of_not_gt h
        nlinarith
    rw [max_eq_right hz', Real.zero_rpow hp.ne']
    simp
  calc
    _ = ∫ z in Ioc (-1 : ℝ) 1, ((max (1 - z ^ 2) 0 ^ p : ℝ) : ℂ) * g z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ = ∫ z in (-1 : ℝ)..1, ((max (1 - z ^ 2) 0 ^ p : ℝ) : ℂ) * g z := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      dsimp only
      have hz' : 0 ≤ 1 - z ^ 2 := by
        have := mul_nonneg (sub_nonneg.mpr hz.2) (by linarith [hz.1] : 0 ≤ z + 1)
        nlinarith
      rw [max_eq_left hz']

end Submission.Obl.br3_disc_slicing
