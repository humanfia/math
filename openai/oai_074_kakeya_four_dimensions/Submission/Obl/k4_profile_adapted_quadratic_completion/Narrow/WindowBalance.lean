import Mathlib

/-! The original-window band count balances the light-group bound and the
regular-fiber slab bound at the SAME amplitude chosen before the class. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

theorem window_light_slab_balance {N d a γ : ℝ} (hN : 1 ≤ N)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    min (N ^ (d * γ) * N ^ (-a)) (N ^ (d * γ) * N ^ (-γ)) ≤
      N ^ (-((1 - d) * a)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  by_cases hγ : γ ≤ a
  · apply (min_le_left _ _).trans
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  · apply (min_le_right _ _).trans
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [le_of_not_ge hγ]

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
