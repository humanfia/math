import Mathlib

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs

open Set MeasureTheory

/-- If every fixed-width slice of an entry is null, the whole entry is
null. This handles zero palette-weight keys without dividing by them. -/
theorem measure_entry_eq_zero_of_interval_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) (C : Set α) (I : Set ℝ) (yf : α → ℝ)
    {w : ℝ} (hw : 0 < w)
    (h : ∀ x : ℝ, μ ((C ∩ {l | yf l ∈ Icc (x - w) x}) ×ˢ I) = 0) :
    μ (C ×ˢ I) = 0 := by
  let S : ℤ → Set (α × ℝ) := fun n =>
    (C ∩ {l | yf l ∈ Icc (((n : ℝ) + 1) * w - w) (((n : ℝ) + 1) * w)}) ×ˢ I
  have hcover : C ×ˢ I ⊆ ⋃ n : ℤ, S n := by
    intro p hp
    let n : ℤ := ⌊yf p.1 / w⌋
    have hlow : (n : ℝ) * w ≤ yf p.1 := by
      have hh := Int.floor_le (yf p.1 / w)
      exact (le_div_iff₀ hw).mp hh
    have hhigh : yf p.1 ≤ ((n : ℝ) + 1) * w := by
      exact ((div_lt_iff₀ hw).mp (Int.lt_floor_add_one (yf p.1 / w))).le
    exact mem_iUnion.mpr ⟨n, ⟨⟨hp.1, ⟨by linarith, hhigh⟩⟩, hp.2⟩⟩
  apply le_antisymm _ bot_le
  calc μ (C ×ˢ I) ≤ μ (⋃ n : ℤ, S n) := measure_mono hcover
    _ ≤ ∑' n : ℤ, μ (S n) := measure_iUnion_le _
    _ = 0 := by simp only [S, h, tsum_zero]

end Submission.Obl.k4_wide_three_layer_scalar_inputs
