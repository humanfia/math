import Mathlib

namespace Submission.Obl.k4_raw_localized_native_systems

/-- Source depths and the scalar window are fixed before the later atlas
accuracy and thinness parameters. The stronger time-angle margin pays every
nearby actual source depth. -/
theorem exists_localization_scales {S η kr : ℝ} (hS : 0 < S) (hη : 0 < η)
    (hkr : 0 ≤ kr) :
    ∃ s m U u : ℝ, 0 < s ∧ s < 1 ∧ s < m ∧ 0 < U ∧ U < m ∧
      m = s + 4 ∧ U = 1 ∧ 0 < u ∧ u < η ∧ u ≤ 1 ∧ 2 * s < 1 ∧
      (1 + 2 * kr) * (2 * s) < S * u / 4 := by
  let u := min (η / 2) (1 / 2)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have huη : u < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu1 : u ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hC : 0 < 1 + 2 * kr := by linarith
  have hSu : 0 < S * u := mul_pos hS hu
  let s := min (1 / 32) (S * u / (64 * (1 + 2 * kr)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs32 : s ≤ 1 / 32 := min_le_left _ _
  have hsB : s * (64 * (1 + 2 * kr)) ≤ S * u := by
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨s, s + 4, 1, u, hs, by linarith, by linarith, by norm_num,
    by linarith, rfl, rfl, hu, huη, hu1, by linarith, ?_⟩
  nlinarith

end Submission.Obl.k4_raw_localized_native_systems
