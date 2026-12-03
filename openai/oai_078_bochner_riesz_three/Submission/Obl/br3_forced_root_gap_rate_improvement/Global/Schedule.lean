-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Schedule.lean
import Submission.Obl.br3_forced_root_gap_rate_improvement.Growth

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- The forced-root window determines one early time and one positive step
for any prescribed finite number of cuts. They are fixed before every
accuracy and precision choice. -/
theorem exists_forced_backward_schedule (q : ℕ) {α γ M : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ r h : ℝ, 0 < r ∧ r < α ∧ r < 1 / 4 ∧ 0 < h ∧ h ≤ α / 16 ∧
      M * h / γ ≤ α / 4 ∧
      ∀ i : ℕ, i ≤ q →
        2 * h < r - 2 * (i : ℝ) * h ∧
        r - 2 * (i : ℝ) * h ≤ α ∧
        h < (1 - (r - 2 * (i : ℝ) * h)) / 2 := by
  let r := min (α / 2) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrα : r ≤ α / 2 := min_le_left _ _
  have hr8 : r ≤ 1 / 8 := min_le_right _ _
  let h := min (r / (8 * ((q : ℝ) + 1)))
    (min (γ * α / (16 * (M + 1))) (α / 16))
  have hden : 0 < 8 * ((q : ℝ) + 1) := by positivity
  have hMden : 0 < 16 * (M + 1) := by positivity
  have hh : 0 < h := lt_min (div_pos hr hden)
    (lt_min (div_pos (mul_pos hγ hα) hMden) (by positivity))
  have hhq : h ≤ r / (8 * ((q : ℝ) + 1)) := min_le_left _ _
  have hhe : h ≤ γ * α / (16 * (M + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hhα : h ≤ α / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hq : h * (8 * ((q : ℝ) + 1)) ≤ r := (le_div_iff₀ hden).mp hhq
  have hM' : h * (16 * (M + 1)) ≤ γ * α := (le_div_iff₀ hMden).mp hhe
  have hqnonneg : 0 ≤ (q : ℝ) * h := mul_nonneg (by positivity) hh.le
  refine ⟨r, h, hr, by linarith, by linarith, hh, hhα, ?_, ?_⟩
  · rw [div_le_iff₀ hγ]
    nlinarith
  · intro i hi
    have hiq : (i : ℝ) * h ≤ (q : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
    have hinonneg : 0 ≤ (i : ℝ) * h := mul_nonneg (by positivity) hh.le
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement
