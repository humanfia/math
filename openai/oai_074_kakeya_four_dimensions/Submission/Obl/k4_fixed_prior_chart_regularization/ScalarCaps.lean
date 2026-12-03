import Submission.Obl.k4_fixed_prior_chart_regularization.Defs
import Submission.Obl.k4_critical_switching_state_preparation.NativeCellCaps
import Submission.Obl.k4_scalar_coefficient_clustering.Evaluation

namespace Submission.Obl.k4_fixed_prior_chart_regularization

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

/-- In one parameter square the scalar band is an interval of only a bounded
number of original affine-signal bins. -/
theorem scalar_band_parameter_cap {ν : Measure Ω} {y : Ω → Fin 2 → ℝ}
    {β γ : Ω → ℝ} {F : ℝ → Fin 2 → ℝ} {E : Set (Ω × ℝ)}
    {ζ d K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hζr : ζ ≤ r) (hr1 : r ≤ 1)
    (hF : ∀ t i, |F t i| ≤ K) (hcaps : MixedCaps ν y β γ E ζ d K)
    (t a A : ℝ) (hA : 0 ≤ A) (z : Fin 2 → ℤ) :
    ν {l | (l, t) ∈ E ∧ ⌊y l 0 / r⌋ = z 0 ∧ ⌊y l 1 / r⌋ = z 1 ∧
      |scalar y β γ F l t - a| ≤ A * r} ≤
      ENNReal.ofReal ((2 * A + 4 * K + 2) * (K * r ^ 2 * r ^ d)) := by
  classical
  let center : ℝ := a + F t 0 * (r * (z 0 : ℝ)) + F t 1 * (r * (z 1 : ℝ))
  obtain ⟨J, hJ, hcover⟩ :=
    Submission.Obl.k4_critical_switching_state_preparation.scalar_interval_bin_cover
      center r (A + 2 * K) hr (by positivity)
  let cell (j : ℤ) : Set Ω := {l | (l, t) ∈ E ∧ ⌊xbar β γ l t / r⌋ = j ∧
    ⌊y l 0 / r⌋ = z 0 ∧ ⌊y l 1 / r⌋ = z 1}
  have hsub : {l | (l, t) ∈ E ∧ ⌊y l 0 / r⌋ = z 0 ∧ ⌊y l 1 / r⌋ = z 1 ∧
      |scalar y β γ F l t - a| ≤ A * r} ⊆ ⋃ j ∈ J, cell j := by
    intro l hl
    have h0 := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hr (y l 0)
    have h1 := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hr (y l 1)
    rw [hl.2.1] at h0
    rw [hl.2.2.1] at h1
    have hid : xbar β γ l t - center = (scalar y β γ F l t - a) +
        F t 0 * (y l 0 - r * (z 0 : ℝ)) + F t 1 * (y l 1 - r * (z 1 : ℝ)) := by
      dsimp [center, scalar]; ring
    have hgap : |xbar β γ l t - center| ≤ (A + 2 * K) * r := by
      rw [hid]
      calc _ ≤ |scalar y β γ F l t - a| +
          |F t 0 * (y l 0 - r * (z 0 : ℝ))| + |F t 1 * (y l 1 - r * (z 1 : ℝ))| :=
            abs_add_three _ _ _
        _ ≤ A * r + K * r + K * r := by
          rw [abs_mul, abs_mul]
          gcongr
          · exact hl.2.2.2
          · exact hF t 0
          · exact hF t 1
        _ = (A + 2 * K) * r := by ring
    exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr
      ⟨hcover _ hgap, hl.1, rfl, hl.2.1, hl.2.2.1⟩⟩
  calc _ ≤ ν (⋃ j ∈ J, cell j) := measure_mono hsub
    _ ≤ ∑ j ∈ J, ν (cell j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal (K * r ^ 2 * r ^ d) :=
      Finset.sum_le_sum fun j _ => hcaps t r r hζr hr1 hζr hr1 z j
    _ = (J.card : ℝ≥0∞) * ENNReal.ofReal (K * r ^ 2 * r ^ d) := by simp
    _ ≤ ENNReal.ofReal (2 * A + 4 * K + 2) * ENNReal.ofReal (K * r ^ 2 * r ^ d) := by
      gcongr
      exact_mod_cast ENNReal.ofReal_le_ofReal (by linarith : (J.card : ℝ) ≤ 2 * A + 4 * K + 2)
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The mixed ceilings and bounded row imply scalar interval ceilings after
summing over all static parameter squares. -/
theorem scalar_band_cap {ν : Measure Ω} {y : Ω → Fin 2 → ℝ}
    {β γ : Ω → ℝ} {F : ℝ → Fin 2 → ℝ} {E : Set (Ω × ℝ)}
    {ζ d K r : ℝ} (hK : 1 ≤ K) (hr : 0 < r) (hζr : ζ ≤ r) (hr1 : r ≤ 1)
    (hy : ∀ l i, |y l i| ≤ K) (hF : ∀ t i, |F t i| ≤ K)
    (hcaps : MixedCaps ν y β γ E ζ d K) (t a : ℝ) :
    ν {l | (l, t) ∈ E ∧ |scalar y β γ F l t - a| ≤ 2 * r} ≤
      ENNReal.ofReal (160 * K ^ 4 * r ^ d) := by
  classical
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨Y, hY, hYcover⟩ :=
    Submission.Obl.k4_critical_switching_state_preparation.scalar_interval_bin_cover
      0 r (K / r) hr (by positivity)
  let cell (z : ℤ × ℤ) : Set Ω := {l | (l, t) ∈ E ∧ ⌊y l 0 / r⌋ = z.1 ∧
    ⌊y l 1 / r⌋ = z.2 ∧ |scalar y β γ F l t - a| ≤ 2 * r}
  have hsub : {l | (l, t) ∈ E ∧ |scalar y β γ F l t - a| ≤ 2 * r} ⊆
      ⋃ z ∈ Y ×ˢ Y, cell z := by
    intro l hl
    have hy0 : ⌊y l 0 / r⌋ ∈ Y := hYcover _ (by simpa [div_mul_cancel₀ K hr.ne'] using hy l 0)
    have hy1 : ⌊y l 1 / r⌋ ∈ Y := hYcover _ (by simpa [div_mul_cancel₀ K hr.ne'] using hy l 1)
    exact mem_iUnion.mpr ⟨(⌊y l 0 / r⌋, ⌊y l 1 / r⌋), mem_iUnion.mpr
      ⟨Finset.mem_product.mpr ⟨hy0, hy1⟩, hl.1, rfl, rfl, hl.2⟩⟩
  have hcard : ((Y ×ˢ Y).card : ℝ) * r ^ 2 ≤ (2 * K + 2) ^ 2 := by
    have hYr : (Y.card : ℝ) * r ≤ 2 * K + 2 := by
      have := mul_le_mul_of_nonneg_right hY hr.le
      have heq : (2 * (K / r) + 2) * r = 2 * K + 2 * r := by field_simp <;> ring
      rw [heq] at this
      linarith
    rw [Finset.card_product, Nat.cast_mul]
    have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg Y.card) hr.le) hYr 2
    convert hs using 1 <;> ring
  have hconst : ((Y ×ˢ Y).card : ℝ) * ((2 * (2 : ℝ) + 4 * K + 2) *
      (K * r ^ 2 * r ^ d)) ≤ 160 * K ^ 4 * r ^ d := by
    have hcc : (2 * K + 2) ^ 2 ≤ 16 * K ^ 2 := by nlinarith [sq_nonneg (K - 1)]
    have hsum : 2 * (2 : ℝ) + 4 * K + 2 ≤ 10 * K := by linarith
    calc _ = (((Y ×ˢ Y).card : ℝ) * r ^ 2) * (2 * 2 + 4 * K + 2) * K * r ^ d := by ring
      _ ≤ (16 * K ^ 2) * (10 * K) * K * r ^ d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul (hcard.trans hcc) hsum (by positivity)
            (by positivity)) hK0) (Real.rpow_nonneg hr.le _)
      _ = _ := by ring
  calc _ ≤ ν (⋃ z ∈ Y ×ˢ Y, cell z) := measure_mono hsub
    _ ≤ ∑ z ∈ Y ×ˢ Y, ν (cell z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ Y ×ˢ Y, ENNReal.ofReal ((2 * (2 : ℝ) + 4 * K + 2) *
        (K * r ^ 2 * r ^ d)) := by
      apply Finset.sum_le_sum
      intro z _
      exact scalar_band_parameter_cap hK0 hr hζr hr1 hF hcaps t a 2 (by norm_num) ![z.1, z.2]
    _ = ENNReal.ofReal (((Y ×ˢ Y).card : ℝ) * ((2 * (2 : ℝ) + 4 * K + 2) *
        (K * r ^ 2 * r ^ d))) := by rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hconst

end Submission.Obl.k4_fixed_prior_chart_regularization
