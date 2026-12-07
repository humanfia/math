import Submission.Obl.br3_weighted_graph_separation.Scales

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

/-- The five numerical budgets used by the finite construction. -/
structure ScaleBounds (a h θ t : ℝ) : Prop where
  rich : 2560 * (t/16)^(-a+h) ≤ t^(-a+θ)
  cap : 256 * t^(-a-θ) ≤ (t/16)^(-a-2*h)
  density : (t/16)^h ≤ t^θ/131072
  spatial : 18*t^(-θ)/(t^θ/65536) ≤ (t/16)^(-5*h)
  angular : 16*t^(-θ)/(t^θ/131072) ≤ (t/16)^(-5*h)

/-- A single power reserve pays for all fixed partition and conditioning costs,
uniformly in `0 ≤ a ≤ 1`. -/
theorem choose_scale_bounds (h : ℝ) (hh : 0 < h) :
    ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧ ∀ a t : ℝ, 0 ≤ a → a ≤ 1 →
      0 < t → t < D → t < 1 → ScaleBounds a h θ t := by
  let θ := h/100
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨D, hD, hsmall⟩ := br3_weighted_graph_separation.exists_small_power
    (t := h/2) (C := 100000000) (by positivity) (by norm_num)
  refine ⟨θ, D, hθ, hD, ?_⟩
  intro a t ha ha1 ht htD ht1
  have hr : 0 < t/16 := by positivity
  have hrt : t/16 ≤ t := by linarith
  have htp : 0 < t^θ := Real.rpow_pos_of_pos ht _
  have hbudget := hsmall t ht htD
  have habsorb (C p q : ℝ) (hC : 0 ≤ C) (hC' : C ≤ 100000000)
      (hgap : h/2 ≤ p-q) : C*t^p ≤ t^q := by
    have hgap' := Real.rpow_le_rpow_of_exponent_ge ht ht1.le hgap
    have hb : C*t^(p-q) ≤ 1 := calc
      _ ≤ C*t^(h/2) := mul_le_mul_of_nonneg_left hgap' hC
      _ ≤ 100000000*t^(h/2) := mul_le_mul_of_nonneg_right hC'
        (Real.rpow_nonneg ht.le _)
      _ ≤ 1 := hbudget
    rw [Real.rpow_sub ht, ← mul_div_assoc] at hb
    simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos ht q)).mp hb
  have hrichpow : (t/16)^(-a+h) ≤ 16*t^(-a+h) := by
    have h16 : (1/16 : ℝ)^(-a+h) ≤ 16 := by
      have he := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1/16)
        (by norm_num : (1/16 : ℝ) ≤ 1) (show (-1 : ℝ) ≤ -a+h by linarith)
      norm_num at he
      exact he
    rw [show t/16 = t*(1/16) by ring, Real.mul_rpow ht.le (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg ht.le (-a+h))]
  have he : t^(-2*θ) = t^(-θ)/t^θ := by
    rw [← Real.rpow_sub ht]
    congr 1
    ring
  have hspaceeq : 18*t^(-θ)/(t^θ/65536) = 1179648*t^(-2*θ) := by
    rw [he]
    field_simp [htp.ne']
    <;> ring
  have hangleeq : 16*t^(-θ)/(t^θ/131072) = 2097152*t^(-2*θ) := by
    rw [he]
    field_simp [htp.ne']
    <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hb := habsorb 40960 (-a+h) (-a+θ) (by norm_num) (by norm_num)
      (by dsimp [θ]; linarith)
    nlinarith
  · apply le_trans (habsorb 256 (-a-θ) (-a-2*h) (by norm_num) (by norm_num)
      (by dsimp [θ]; linarith))
    exact Real.rpow_le_rpow_of_nonpos hr hrt (by linarith)
  · have hb := habsorb 131072 h θ (by norm_num) (by norm_num) (by dsimp [θ]; linarith)
    have hp := Real.rpow_le_rpow hr.le hrt hh.le
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 131072)).mpr
    nlinarith
  · rw [hspaceeq]
    apply le_trans (habsorb 1179648 (-2*θ) (-5*h) (by norm_num) (by norm_num)
      (by dsimp [θ]; linarith))
    exact Real.rpow_le_rpow_of_nonpos hr hrt (by linarith)
  · rw [hangleeq]
    apply le_trans (habsorb 2097152 (-2*θ) (-5*h) (by norm_num) (by norm_num)
      (by dsimp [θ]; linarith))
    exact Real.rpow_le_rpow_of_nonpos hr hrt (by linarith)

end Submission.Obl.br3_averaged_raw_chart_normalization
