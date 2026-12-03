import Submission.Obl.br3_regular_iterated_sumset_saturation.Grid

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

/-- Every point with the prescribed block label lies in its half-open real cell. -/
theorem blockCell_bounds (m l j : ℕ) {a z : ℤ} (ha : blockIndex m l j a = z) :
    (z : ℝ) * (2 : ℝ) ^ (m * (l - j)) ≤ (a : ℝ) ∧
      (a : ℝ) < ((z : ℝ) + 1) * (2 : ℝ) ^ (m * (l - j)) := by
  have hR : 0 < (2 : ℝ) ^ (m * (l - j)) := by positivity
  have hlo := Int.floor_le ((a : ℝ) / (2 : ℝ) ^ (m * (l - j)))
  have hhi := Int.lt_floor_add_one ((a : ℝ) / (2 : ℝ) ^ (m * (l - j)))
  rw [← blockIndex_floor, ha] at hlo hhi
  exact ⟨(le_div_iff₀ hR).mp hlo, (div_lt_iff₀ hR).mp hhi⟩

/-- Replace sample values outside a prescribed cell by its left endpoint. This
keeps every sample value in that cell, including samples of zero probability. -/
noncomputable def clippedValue (m l j : ℕ) (z a : ℤ) : ℝ :=
  if blockIndex m l j a = z then (a : ℝ)
  else (z : ℝ) * (2 : ℝ) ^ (m * (l - j))

theorem clippedValue_eq (m l j : ℕ) {z a : ℤ} (ha : blockIndex m l j a = z) :
    clippedValue m l j z a = (a : ℝ) := by simp [clippedValue, ha]

theorem clippedValue_bounds (m l j : ℕ) (z a : ℤ) :
    (z : ℝ) * (2 : ℝ) ^ (m * (l - j)) ≤ clippedValue m l j z a ∧
      clippedValue m l j z a < ((z : ℝ) + 1) * (2 : ℝ) ^ (m * (l - j)) := by
  by_cases ha : blockIndex m l j a = z
  · rw [clippedValue_eq m l j ha]
    exact blockCell_bounds m l j ha
  · simp only [clippedValue, ha, ↓reduceIte, le_refl, true_and]
    have hR : 0 < (2 : ℝ) ^ (m * (l - j)) := by positivity
    nlinarith only [hR]

/-- The concentration hypothesis's diameter assumption holds on the entire
alphabet after replacing values outside the conditioning cell. -/
theorem clippedValue_diameter (m l j : ℕ) (z a b : ℤ) :
    |clippedValue m l j z a - clippedValue m l j z b| ≤
      (2 : ℝ) ^ (m * (l - j)) := by
  have ha := clippedValue_bounds m l j z a
  have hb := clippedValue_bounds m l j z b
  rw [abs_le]
  constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2]

end Submission.Obl.br3_regular_iterated_sumset_saturation
