import Submission.Obl.k4_critical_derivative_evaluation_lists.Model

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

/-- The depth may be fixed before any positive list or mass loss is chosen. -/
theorem exists_small_depth {U e₀ : ℝ} (hU : 0 < U) (he : 0 < e₀) :
    ∃ s : ℝ, 0 < s ∧ 1000 * s < U ∧ 1000 * s < e₀ ∧ s < 1 := by
  let u := min U (min e₀ 1)
  have hu : 0 < u := lt_min hU (lt_min he (by norm_num))
  have huU : u ≤ U := min_le_left _ _
  have hue : u ≤ e₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hu1 : u ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u / 2000, by positivity, ?_, ?_, ?_⟩ <;> linarith

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

theorem Valid.lists_of_fixed_depth (h : cfg.Valid)
    (hfixed : ∀ s : ℝ, 0 < s → 1000 * s < cfg.U → 1000 * s < cfg.e₀ → s < 1 →
      ∀ η : ℝ, 0 < η → ∀ᶠ k in Filter.atTop, cfg.ListAt k s η) : cfg.Lists := by
  obtain ⟨s, hs, hsU, hse, hs1⟩ := exists_small_depth h.depth_pos h.defect_pos
  exact ⟨s, hs, hsU, hse, hs1, fun η hη => (hfixed s hs hsU hse hs1 η hη).frequently⟩

end Data
end Submission.Obl.k4_critical_derivative_evaluation_lists
