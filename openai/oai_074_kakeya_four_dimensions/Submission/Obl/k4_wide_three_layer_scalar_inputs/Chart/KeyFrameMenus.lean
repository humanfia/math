/- Adapted from this LOT tree o218, branch x0950, commit 5227dd4c,
Submission/Obl/k4_horizontal_endpoint_wide_return/Wide/KeyFrameMenus.lean. Original attribution, when present, is preserved below. -/

import Submission.Obl.k4_wide_three_layer_scalar_inputs.Chart.KeyFrameCoordinates

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs
namespace KeyFrame

noncomputable section

/-- The original short key's affine/constant transverse coefficient triple. -/
def chartTriple (F : CellFrame) (Zk Vk Yk : ℝ) (r : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![chartF1 F Zk Vk Yk r 0, chartF1 F Zk Vk Yk r 1, f2 r]

/-- Short native lists are mapped to their actual coefficient triples. -/
def chartMenu (F : CellFrame) (Zk Vk Yk : ℝ) (R : Finset (Fin 6 → ℝ)) :
    Finset (Fin 3 → ℝ) := by
  classical
  exact R.image (chartTriple F Zk Vk Yk)

theorem chartMenu_card (F : CellFrame) (Zk Vk Yk : ℝ) (R : Finset (Fin 6 → ℝ)) :
    (chartMenu F Zk Vk Yk R).card ≤ R.card := by
  classical
  exact Finset.card_image_le

/-- All menu coefficients have a fixed polynomial bound in the original
losses and occupied-key beta bound. No inverse geometric scale occurs. -/
theorem chartTriple_sum_bound (F : CellFrame) {Zk Vk Yk K H : ℝ}
    (hK : 1 ≤ K) (hH : 0 ≤ H)
    (hβ : |chartBeta F Zk Vk Yk 0| + |chartBeta F Zk Vk Yk 1| ≤ 8 * K ^ 4)
    (r : Fin 6 → ℝ) (hr : ∀ i, |r i| ≤ H) :
    |chartTriple F Zk Vk Yk r 0| + |chartTriple F Zk Vk Yk r 1| +
      |chartTriple F Zk Vk Yk r 2| ≤ 10 * H * K ^ 4 := by
  have hzero : |chartF1 F Zk Vk Yk r 0| ≤ H / 2 + H * |chartBeta F Zk Vk Yk 0| := by
    change |r 2 / 2 + r 5 * chartBeta F Zk Vk Yk 0| ≤ _
    calc
      _ ≤ |r 2| / 2 + |r 5| * |chartBeta F Zk Vk Yk 0| := by
        simpa only [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), abs_mul] using abs_add_le (r 2 / 2) (r 5 * chartBeta F Zk Vk Yk 0)
      _ ≤ _ := by gcongr; exact hr 2; exact hr 5
  have hone : |chartF1 F Zk Vk Yk r 1| ≤ H / 2 + H * |chartBeta F Zk Vk Yk 1| := by
    change |r 4 / 2 + r 5 * chartBeta F Zk Vk Yk 1| ≤ _
    calc
      _ ≤ |r 4| / 2 + |r 5| * |chartBeta F Zk Vk Yk 1| := by
        simpa only [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), abs_mul] using abs_add_le (r 4 / 2) (r 5 * chartBeta F Zk Vk Yk 1)
      _ ≤ _ := by gcongr; exact hr 4; exact hr 5
  have htwo : |f2 r| ≤ H / 4 := by
    unfold f2
    rw [abs_div, abs_of_pos (by norm_num : 0 < (4 : ℝ))]
    exact div_le_div_of_nonneg_right (hr 5) (by norm_num)
  have hK₂ : 1 ≤ K ^ 2 := by nlinarith
  have hK₄ : 1 ≤ K ^ 4 := by nlinarith [sq_nonneg (K ^ 2 - 1)]
  change |chartF1 F Zk Vk Yk r 0| + |chartF1 F Zk Vk Yk r 1| + |f2 r| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hβ hH,
    mul_le_mul_of_nonneg_left hK₄ hH]

theorem chartTriple_bound (F : CellFrame) {Zk Vk Yk K H : ℝ}
    (hK : 1 ≤ K) (hH : 0 ≤ H)
    (hβ : |chartBeta F Zk Vk Yk 0| + |chartBeta F Zk Vk Yk 1| ≤ 8 * K ^ 4)
    (r : Fin 6 → ℝ) (hr : ∀ i, |r i| ≤ H) :
    ∀ i, |chartTriple F Zk Vk Yk r i| ≤ 10 * H * K ^ 4 := by
  have h := chartTriple_sum_bound F hK hH hβ r hr
  intro i
  fin_cases i
  · change |chartTriple F Zk Vk Yk r 0| ≤ _
    linarith [abs_nonneg (chartTriple F Zk Vk Yk r 1), abs_nonneg (chartTriple F Zk Vk Yk r 2)]
  · change |chartTriple F Zk Vk Yk r 1| ≤ _
    linarith [abs_nonneg (chartTriple F Zk Vk Yk r 0), abs_nonneg (chartTriple F Zk Vk Yk r 2)]
  · change |chartTriple F Zk Vk Yk r 2| ≤ _
    linarith [abs_nonneg (chartTriple F Zk Vk Yk r 0), abs_nonneg (chartTriple F Zk Vk Yk r 1)]

theorem chartMenu_bound (F : CellFrame) {Zk Vk Yk K H : ℝ}
    (hK : 1 ≤ K) (hH : 0 ≤ H)
    (hβ : |chartBeta F Zk Vk Yk 0| + |chartBeta F Zk Vk Yk 1| ≤ 8 * K ^ 4)
    (R : Finset (Fin 6 → ℝ)) (hR : ∀ r ∈ R, ∀ i, |r i| ≤ H) :
    ∀ a ∈ chartMenu F Zk Vk Yk R, ∀ i, |a i| ≤ 10 * H * K ^ 4 := by
  classical
  intro a ha
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
  exact chartTriple_bound F hK hH hβ r (hR r hr)

/-- Every actual short comparison option supplies one original affine/constant
menu option, without adding labels or asserting a new mass floor. -/
theorem chartMenu_fits (F : CellFrame) (hq : F.q ≠ 0) (hg : F.g ≠ 0)
    (Zk Vk Yk : ℝ) (R : Finset (Fin 6 → ℝ)) (r : Fin 6 → ℝ) (hr : r ∈ R) :
    ∃ a ∈ chartMenu F Zk Vk Yk R, (∀ τ : ℝ,
      f1 r τ (beta F Zk Yk (F.t₀ + F.q * τ) (keyZ Zk Vk (F.t₀ + F.q * τ))) =
        a 0 + a 1 * τ) ∧ f2 r = a 2 := by
  classical
  refine ⟨chartTriple F Zk Vk Yk r, Finset.mem_image.mpr ⟨r, hr, rfl⟩, ?_, rfl⟩
  intro τ
  rw [f1_chart F hq hg]
  simp only [chartTriple, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end
end KeyFrame
end Submission.Obl.k4_wide_three_layer_scalar_inputs
