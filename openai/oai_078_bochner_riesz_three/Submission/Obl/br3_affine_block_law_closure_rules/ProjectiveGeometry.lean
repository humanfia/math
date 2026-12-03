import Submission.Obl.br3_affine_block_law_closure_rules.DirectionCoding

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem inverse_dist_le_four {a b : ℝ} (ha : (1 : ℝ) / 2 ≤ |a|) (hb : (1 : ℝ) / 2 ≤ |b|) :
    |a⁻¹ - b⁻¹| ≤ 4 * |a - b| := by
  have ha0 : a ≠ 0 := abs_pos.mp (by linarith : 0 < |a|)
  have hb0 : b ≠ 0 := abs_pos.mp (by linarith : 0 < |b|)
  have heq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [heq, abs_div, abs_mul, abs_sub_comm]
  apply (div_le_iff₀ (mul_pos (abs_pos.mpr ha0) (abs_pos.mpr hb0))).mpr
  have hden : (1 : ℝ) ≤ 4 * (|a| * |b|) := by nlinarith
  have h := mul_le_mul_of_nonneg_left hden (abs_nonneg (a - b))
  nlinarith

/-- Equal dyadic bounded-chart codes keep ordinary slopes close, even
when the canonical chart is the reciprocal chart. -/
theorem slope_close_of_projective_code {a b a' b' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hw : |b / a| ≤ 2) (hw' : |b' / a'| ≤ 2) (N : ℕ)
    (hcode : ProjectiveDirection.dyadicCode N (projectiveDirection a b) =
      ProjectiveDirection.dyadicCode N (projectiveDirection a' b')) :
    |b / a - b' / a'| ≤ 4 / (2 : ℝ) ^ N := by
  have hchart := congrArg (fun c : ProjectiveDirection.Code N => c.1) hcode
  have hscalar := congrArg (fun c : ProjectiveDirection.Code N => c.2.1) hcode
  have hgrid {v w : ℝ} (h : scalarPrefix 2 N v = scalarPrefix 2 N w) :
      |v - w| ≤ 1 / (2 : ℝ) ^ N := by
    have hc := Int.abs_sub_lt_one_of_floor_eq_floor h
    simp only [scalarPrefix, Nat.cast_ofNat] at hc
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)] at hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)).mpr
    nlinarith
  by_cases h : |b| ≤ |a|
  · by_cases h' : |b'| ≤ |a'|
    · simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_left h,
        dite_eq_left h', scalarPrefix] at hscalar
      have hc := hgrid hscalar
      have hp : 0 < (2 : ℝ) ^ N := by positivity
      exact hc.trans (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) hp.le)
    · simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_left h,
        dite_eq_right h', Bool.false_eq_true] at hchart
  · by_cases h' : |b'| ≤ |a'|
    · simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_right h,
        dite_eq_left h', Bool.true_eq_false] at hchart
    · have hb : b ≠ 0 := by
        intro hb
        simp only [hb, abs_zero, not_le] at h
        exact (not_lt_of_ge (abs_nonneg a)) h
      have hb' : b' ≠ 0 := by
        intro hb'
        simp only [hb', abs_zero, not_le] at h'
        exact (not_lt_of_ge (abs_nonneg a')) h'
      have hu : (1 : ℝ) / 2 ≤ |a / b| := by
        have hba : |b| ≤ 2 * |a| := (div_le_iff₀ (abs_pos.mpr ha)).mp (by
          simpa only [abs_div] using hw)
        rw [abs_div, le_div_iff₀ (abs_pos.mpr hb)]
        linarith
      have hv : (1 : ℝ) / 2 ≤ |a' / b'| := by
        have hba : |b'| ≤ 2 * |a'| := (div_le_iff₀ (abs_pos.mpr ha')).mp (by
          simpa only [abs_div] using hw')
        rw [abs_div, le_div_iff₀ (abs_pos.mpr hb')]
        linarith
      simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_right h,
        dite_eq_right h'] at hscalar
      have hc := hgrid hscalar
      have hinv := inverse_dist_le_four hu hv
      simp only [inv_div] at hinv
      calc
        _ ≤ 4 * |a / b - a' / b'| := hinv
        _ ≤ 4 * (1 / (2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = _ := by ring

end Submission.Obl.br3_affine_block_law_closure_rules
