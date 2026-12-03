import Submission.Obl.br3_affine_block_law_closure_rules.ProjectiveCounts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem projective_scalar_close {v w : ℝ} {N : ℕ}
    (h : scalarPrefix 2 N v = scalarPrefix 2 N w) :
    |v - w| ≤ 1 / (2 : ℝ) ^ N := by
  have hc := Int.abs_sub_lt_one_of_floor_eq_floor h
  simp only [scalarPrefix, Nat.cast_ofNat] at hc
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)] at hc
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)).mpr
  nlinarith

/-- The vertical affine chart uses the original canonical codes too;
there is no recoding at the boundary between the two bounded charts. -/
theorem reciprocal_slope_close_of_projective_code {a b a' b' : ℝ}
    (hb : b ≠ 0) (hb' : b' ≠ 0) (hw : |a / b| ≤ 2) (hw' : |a' / b'| ≤ 2)
    (N : ℕ)
    (hcode : ProjectiveDirection.dyadicCode N (projectiveDirection a b) =
      ProjectiveDirection.dyadicCode N (projectiveDirection a' b')) :
    |a / b - a' / b'| ≤ 4 / (2 : ℝ) ^ N := by
  have hchart := congrArg (fun c : ProjectiveDirection.Code N => c.1) hcode
  have hscalar := congrArg (fun c : ProjectiveDirection.Code N => c.2.1) hcode
  by_cases h : |b| ≤ |a|
  · by_cases h' : |b'| ≤ |a'|
    · have ha : a ≠ 0 := by
        intro ha
        have := abs_pos.mpr hb
        simp only [ha, abs_zero] at h
        linarith
      have ha' : a' ≠ 0 := by
        intro ha'
        have := abs_pos.mpr hb'
        simp only [ha', abs_zero] at h'
        linarith
      have hu : (1 : ℝ) / 2 ≤ |b / a| := by
        have hab : |a| ≤ 2 * |b| := (div_le_iff₀ (abs_pos.mpr hb)).mp (by
          simpa only [abs_div] using hw)
        rw [abs_div, le_div_iff₀ (abs_pos.mpr ha)]
        linarith
      have hv : (1 : ℝ) / 2 ≤ |b' / a'| := by
        have hab : |a'| ≤ 2 * |b'| := (div_le_iff₀ (abs_pos.mpr hb')).mp (by
          simpa only [abs_div] using hw')
        rw [abs_div, le_div_iff₀ (abs_pos.mpr ha')]
        linarith
      simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_left h,
        dite_eq_left h'] at hscalar
      have hc := projective_scalar_close hscalar
      have hi := inverse_dist_le_four hu hv
      simp only [inv_div] at hi
      exact hi.trans (by simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))
    · simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_left h,
        dite_eq_right h', Bool.false_eq_true] at hchart
  · by_cases h' : |b'| ≤ |a'|
    · simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_right h,
        dite_eq_left h', Bool.true_eq_false] at hchart
    · simp only [ProjectiveDirection.dyadicCode, projectiveDirection, dite_eq_right h,
        dite_eq_right h'] at hscalar
      exact (projective_scalar_close hscalar).trans
        (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) (by positivity))

theorem canonical_scalar_close_of_vertical_chart_eq {a b a' b' : ℝ}
    (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hc : (projectiveDirection a b).chart = (projectiveDirection a' b').chart) :
    |(projectiveDirection a b).value - (projectiveDirection a' b').value| ≤
      |a / b - a' / b'| := by
  by_cases h : |b| ≤ |a|
  · by_cases h' : |b'| ≤ |a'|
    · have hw : 1 ≤ |a / b| := by
        rw [abs_div, one_le_div (abs_pos.mpr hb)]
        exact h
      have hw' : 1 ≤ |a' / b'| := by
        rw [abs_div, one_le_div (abs_pos.mpr hb')]
        exact h'
      simpa only [projectiveDirection, dite_eq_left h, dite_eq_left h', inv_div] using
        inverse_dist_le_one hw hw'
    · simp only [projectiveDirection, dite_eq_left h, dite_eq_right h', Bool.false_eq_true] at hc
  · by_cases h' : |b'| ≤ |a'|
    · simp only [projectiveDirection, dite_eq_right h, dite_eq_left h', Bool.true_eq_false] at hc
    · simp only [projectiveDirection, dite_eq_right h, dite_eq_right h']
      exact le_rfl

/-- The frame may exchange coordinates; the codes still refer to the
original parameter plane. -/
noncomputable def directionInFrame (vertical : Bool) (u v : ℝ) : ProjectiveDirection :=
  if vertical then projectiveDirection v u else projectiveDirection u v

theorem frame_slope_close_of_code {vertical : Bool} {u v u' v' : ℝ}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hw : |v / u| ≤ 2) (hw' : |v' / u'| ≤ 2)
    (b : ℕ) (hc : ProjectiveDirection.dyadicCode b (directionInFrame vertical u v) =
      ProjectiveDirection.dyadicCode b (directionInFrame vertical u' v')) :
    |v / u - v' / u'| ≤ 4 / (2 : ℝ) ^ b := by
  cases vertical
  · exact slope_close_of_projective_code hu hu' hw hw' b hc
  · exact reciprocal_slope_close_of_projective_code hu hu' hw hw' b hc

theorem frame_scalar_close_of_chart_eq {vertical : Bool} {u v u' v' : ℝ}
    (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hc : (directionInFrame vertical u v).chart = (directionInFrame vertical u' v').chart) :
    |(directionInFrame vertical u v).value - (directionInFrame vertical u' v').value| ≤
      |v / u - v' / u'| := by
  cases vertical
  · exact canonical_scalar_close_of_chart_eq hu hu' hc
  · exact canonical_scalar_close_of_vertical_chart_eq hu hu' hc

theorem frame_code_count_in_interval {Ω : Type*} (S : Finset Ω)
    (vertical : Bool) (u v : Ω → ℝ) (b : ℕ) {t R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ k ∈ S, u k ≠ 0) (hnear : ∀ k ∈ S, |v k / u k - t| ≤ R) :
    ((S.image (fun k => ProjectiveDirection.dyadicCode b
      (directionInFrame vertical (u k) (v k)))).card : ℝ) ≤
      8 * R * (2 : ℝ) ^ b + 4 := by
  apply (projective_code_card S (fun k => directionInFrame vertical (u k) (v k)) b
    (show 0 ≤ 2 * R by positivity) (by
      intro k hk l hl hc
      apply (frame_scalar_close_of_chart_eq (hu k hk) (hu l hl) hc).trans
      calc
        _ = |(v k / u k - t) - (v l / u l - t)| := by congr 1; ring
        _ ≤ |v k / u k - t| + |v l / u l - t| := abs_sub _ _
        _ ≤ R + R := add_le_add (hnear k hk) (hnear l hl)
        _ = 2 * R := by ring)).trans_eq
  ring

end Submission.Obl.br3_affine_block_law_closure_rules
