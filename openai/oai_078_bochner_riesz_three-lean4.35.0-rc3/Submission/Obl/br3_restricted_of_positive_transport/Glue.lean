import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Submission.Obl.br3_restricted_of_positive_transport

/-- A restricted input on a null set contributes zero to every kernel integral. -/
theorem integral_eq_zero_of_null_restricted
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Set E} (hF : μ F = 0) {f : E → ℂ}
    (hf : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) (K : E → ℂ) :
    (∫ v, K v * f v ∂μ) = 0 := by
  have hnot : ∀ᵐ v ∂μ, v ∉ F := by
    rw [ae_iff]
    simpa using hF
  have hz : f =ᵐ[μ] 0 := by
    filter_upwards [hnot] with v hv
    have h := hf v
    rw [Set.indicator_of_notMem hv] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  calc
    _ = ∫ v, (0 : ℂ) ∂μ := integral_congr_ae (hz.mono fun v hv => by simp [hv])
    _ = 0 := by simp

/-- The scalar cube-root calculation after endpoint sampling and packet growth. -/
theorem cube_bound_to_restricted {x : ℝ≥0∞} {a b lam ν s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam)
    (h : x ^ (3 : ℕ) ≤ ENNReal.ofReal (a * lam ^ (-3 : ℝ)) *
      ENNReal.ofReal (b * lam ^ (3 * ν) * s)) :
    x ≤ ENNReal.ofReal ((a * b) ^ ((1 : ℝ) / 3) * lam ^ (-1 + ν)) *
      ENNReal.ofReal s ^ ((1 : ℝ) / 3) := by
  have hcombine : ENNReal.ofReal (a * lam ^ (-3 : ℝ)) *
      ENNReal.ofReal (b * lam ^ (3 * ν) * s) =
      (ENNReal.ofReal (a * b) * ENNReal.ofReal lam ^ (-3 + 3 * ν) *
        ENNReal.ofReal s) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (Real.rpow_nonneg hlam.le _))]
    have heq : a * lam ^ (-3 : ℝ) * (b * lam ^ (3 * ν) * s) =
        (a * b) * lam ^ (-3 + 3 * ν) * s := by
      rw [Real.rpow_add hlam]
      ring
    rw [heq, ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg ha hb) (Real.rpow_nonneg hlam.le _)),
      ENNReal.ofReal_mul (mul_nonneg ha hb), ← ENNReal.ofReal_rpow_of_pos hlam]
  calc
    x = (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (ENNReal.ofReal (a * lam ^ (-3 : ℝ)) *
        ENNReal.ofReal (b * lam ^ (3 * ν) * s)) ^ ((1 : ℝ) / 3) :=
      ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by
      rw [hcombine, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (-3 + 3 * ν) * ((1 : ℝ) / 3) = -1 + ν by ring,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha hb) (by norm_num),
        ENNReal.ofReal_rpow_of_pos hlam,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg ha hb) _)]

end Submission.Obl.br3_restricted_of_positive_transport
