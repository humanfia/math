import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ModelEndpoints
import Submission.Obl.transit_gate_passage.ModelEstimates
import Submission.Obl.transit_gate_passage.LogBranches

/-! The inherited analytic one-step bound in normalized model coordinates. -/

open Complex Metric

namespace Submission.Obl.transit_gate_passage

/-- Exact residue coefficients of the affine reciprocal model. -/
theorem model_residue_weights (A : ℝ) {h : ℝ} (hh : h ≠ 0) :
    modelReciprocal A (Complex.I * (h : ℂ)) /
        (Complex.I * (h : ℂ) - -Complex.I * (h : ℂ)) + 1 / 2 =
      (A : ℂ) - Complex.I / (2 * (h : ℂ)) ∧
    -modelReciprocal A (-Complex.I * (h : ℂ)) /
        (Complex.I * (h : ℂ) - -Complex.I * (h : ℂ)) + 1 / 2 =
      (A : ℂ) + Complex.I / (2 * (h : ℂ)) := by
  have hhn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have he : Complex.I * (h : ℂ) - -Complex.I * (h : ℂ) = 2 * (h : ℂ) * Complex.I := by ring
  constructor <;> unfold modelReciprocal <;> rw [he] <;> field_simp <;> ring_nf <;> simp <;> ring

/-- The exact model is the logarithmic residue coordinate used by the analytic estimate. -/
theorem modelCoordinate_eq_logarithmic {P : ℂ → ℂ} {A h : ℝ} (hh : h ≠ 0)
    (hs : (P (Complex.I * (h : ℂ)))⁻¹ = modelReciprocal A (Complex.I * (h : ℂ)))
    (ht : (P (-Complex.I * (h : ℂ)))⁻¹ = modelReciprocal A (-Complex.I * (h : ℂ))) (v : ℂ) :
    modelCoordinate A h v = logarithmicCoordinate
      (fun v => Complex.log (Complex.I * (v - Complex.I * (h : ℂ))))
      (fun v => Complex.log (-Complex.I * (v - -Complex.I * (h : ℂ))))
      (Complex.I * (h : ℂ)) (-Complex.I * (h : ℂ))
      (P (Complex.I * (h : ℂ)))⁻¹ (P (-Complex.I * (h : ℂ)))⁻¹
      (-(Real.pi : ℂ) / (2 * (h : ℂ))) v := by
  obtain ⟨h₁, h₂⟩ := model_residue_weights A hh
  have he₁ : Complex.I * (v - Complex.I * (h : ℂ)) = (h : ℂ) + Complex.I * v := by ring_nf; simp
  have he₂ : -Complex.I * (v - -Complex.I * (h : ℂ)) = (h : ℂ) - Complex.I * v := by ring_nf; simp
  rw [logarithmicCoordinate, hs, ht, h₁, h₂, he₁, he₂, modelCoordinate]
  ring

/-- Uniform quadratic model-coordinate error, without a root-separation loss. -/
theorem norm_modelCoordinate_step {F P : ℂ → ℂ} {A h R : ℝ} {v : ℂ}
    (hh : 0 < h) (hR : 0 < R) (hhR : h ≤ R) (hvR : ‖v‖ ≤ R)
    (hP : ∀ w ∈ closedBall (0 : ℂ) (4 * R),
      DifferentiableAt ℂ (fun x => (P x)⁻¹) w)
    (hPb : ∀ w ∈ closedBall (0 : ℂ) (4 * R), ‖(P w)⁻¹‖ ≤ 2)
    (hPv : P v ≠ 0) (hPnorm : ‖P v‖ ≤ 2)
    (hs : (P (Complex.I * (h : ℂ)))⁻¹ = modelReciprocal A (Complex.I * (h : ℂ)))
    (ht : (P (-Complex.I * (h : ℂ)))⁻¹ = modelReciprocal A (-Complex.I * (h : ℂ)))
    (hsmall : 2 * (‖v‖ + h) ≤ 1 / 2)
    (hF : F v = v + (v ^ 2 + (h : ℂ) ^ 2) * P v)
    (hcut : |v.im| + ‖F v - v‖ ≤ (|v.re| + h) / 4) :
    ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤
      ((3 + 2 * (2 * (2 / R ^ 2)) + 3 * (2 / R)) * 2 ^ 2) * (‖v‖ + h) ^ 2 := by
  have hst : Complex.I * (h : ℂ) ≠ -Complex.I * (h : ℂ) := by
    intro he
    have he' := congrArg Complex.im he
    simp at he'
    linarith
  have hnorms : ‖Complex.I * (h : ℂ)‖ = h := by simp [norm_mul, hh.le]
  have hnormt : ‖-Complex.I * (h : ℂ)‖ = h := by simp [norm_mul, hh.le]
  have hvs : ‖v - Complex.I * (h : ℂ)‖ ≤ ‖v‖ + h := by
    simpa only [hnorms] using norm_sub_le v (Complex.I * (h : ℂ))
  have hvt : ‖v - -Complex.I * (h : ℂ)‖ ≤ ‖v‖ + h := by
    simpa only [hnormt] using norm_sub_le v (-Complex.I * (h : ℂ))
  have he₁ : Complex.I * (v - Complex.I * (h : ℂ)) = (h : ℂ) + Complex.I * v := by ring_nf; simp
  have he₂ : -Complex.I * (v - -Complex.I * (h : ℂ)) = (h : ℂ) - Complex.I * v := by ring_nf; simp
  have hm : splitMap P (Complex.I * (h : ℂ)) (-Complex.I * (h : ℂ)) v = F v := by
    rw [hF, splitMap]
    ring_nf
    simp
  have hball₁ : ∀ y : ℂ, ‖y - Complex.I * (v - Complex.I * (h : ℂ))‖ ≤
      ‖Complex.I * (splitMap P (Complex.I * (h : ℂ)) (-Complex.I * (h : ℂ)) v - v)‖ →
      y ∈ Complex.slitPlane := by
    intro y hy
    rw [he₁, hm, norm_mul, norm_I, one_mul] at hy
    exact slitPlane_of_near_model_left hh hcut hy
  have hball₂ : ∀ y : ℂ, ‖y - -Complex.I * (v - -Complex.I * (h : ℂ))‖ ≤
      ‖-Complex.I * (splitMap P (Complex.I * (h : ℂ)) (-Complex.I * (h : ℂ)) v - v)‖ →
      y ∈ Complex.slitPlane := by
    intro y hy
    rw [he₂, hm, norm_mul, norm_neg, norm_I, one_mul] at hy
    exact slitPlane_of_near_model_right hh hcut hy
  have hne₁ : v ≠ Complex.I * (h : ℂ) := by
    intro he
    have hc := hball₁ (Complex.I * (v - Complex.I * (h : ℂ))) (by simp)
    simpa [he] using hc
  have hne₂ : v ≠ -Complex.I * (h : ℂ) := by
    intro he
    have hc := hball₂ (-Complex.I * (v - -Complex.I * (h : ℂ))) (by simp)
    simpa [he] using hc
  have hsp₁ : ‖(v - -Complex.I * (h : ℂ)) * P v‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have hb := mul_le_mul hvt hPnorm (norm_nonneg _) (by positivity : 0 ≤ ‖v‖ + h)
    nlinarith only [hb, hsmall]
  have hsp₂ : ‖(v - Complex.I * (h : ℂ)) * P v‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have hb := mul_le_mul hvs hPnorm (norm_nonneg _) (by positivity : 0 ≤ ‖v‖ + h)
    nlinarith only [hb, hsmall]
  have hlog₁ := log_left_root_increment Complex.I_ne_zero hne₁ hsp₁ hball₁
  have hlog₂ := log_right_root_increment (neg_ne_zero.mpr Complex.I_ne_zero) hne₂ hsp₂ hball₂
  rw [hm] at hlog₁ hlog₂
  rw [modelCoordinate_eq_logarithmic hh.ne' hs ht (F v),
    modelCoordinate_eq_logarithmic hh.ne' hs ht v]
  exact norm_logarithmicCoordinate_step_sub_one_le hR (by norm_num) (by norm_num)
    (by positivity) hP hPb
    (by simpa only [mem_closedBall_zero_iff, hnorms] using hhR)
    (by simpa only [mem_closedBall_zero_iff, hnormt] using hhR)
    (by simpa only [mem_closedBall_zero_iff] using hvR)
    hst hPv hPnorm hvs hvt hsmall hlog₁ hlog₂

/-- The local analytic estimates satisfy the two hypotheses of the channel construction. -/
theorem model_step_in_thin_tube {F P : ℂ → ℂ} {A h R r L : ℝ} {v : ℂ}
    (hh : 0 < h) (hR : 0 < R) (hr : 0 < r) (hrsmall : r ≤ 1 / 12)
    (hhr : h ≤ r) (hrR : 2 * r ≤ R) (hL : 6 ≤ L)
    (hsize : 2 * L * (r + h) ≤ 1 / 16)
    (hv : |v.re| ≤ r) (hthin : |v.im| ≤ L * (v.re ^ 2 + h ^ 2))
    (hP : ∀ w ∈ closedBall (0 : ℂ) (4 * R),
      DifferentiableAt ℂ (fun x => (P x)⁻¹) w)
    (hPb : ∀ w ∈ closedBall (0 : ℂ) (4 * R), ‖(P w)⁻¹‖ ≤ 2)
    (hPv : P v ≠ 0) (hPnorm : ‖P v‖ ≤ 2) (hPclose : ‖P v - 1‖ ≤ 1 / 16)
    (hs : (P (Complex.I * (h : ℂ)))⁻¹ = modelReciprocal A (Complex.I * (h : ℂ)))
    (ht : (P (-Complex.I * (h : ℂ)))⁻¹ = modelReciprocal A (-Complex.I * (h : ℂ)))
    (hF : F v = v + (v ^ 2 + (h : ℂ) ^ 2) * P v) :
    ‖F v - v - ((v.re ^ 2 + h ^ 2 : ℝ) : ℂ)‖ ≤ (v.re ^ 2 + h ^ 2) / 2 ∧
    ‖modelCoordinate A h (F v) - modelCoordinate A h v - 1‖ ≤
      (3 * ((3 + 2 * (2 * (2 / R ^ 2)) + 3 * (2 / R)) * 2 ^ 2)) * (v.re ^ 2 + h ^ 2) := by
  have hL0 : 0 ≤ L := by linarith only [hL]
  let S := v.re ^ 2 + h ^ 2
  let W := |v.re| + h
  have hS : 0 < S := by dsimp [S]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hsz : L * (|v.re| + h) ≤ 1 / 16 := by
    have hcmp := mul_le_mul_of_nonneg_left (add_le_add_right hv h) hL0
    have hpos : 0 ≤ L * (r + h) := by positivity
    nlinarith only [hcmp, hpos, hsize]
  have hden := thin_tube_denominator_bound hh.le hL0 hsz hthin
  have hstep := norm_model_step_sub_scale hh hPclose (norm_model_denominator_sub.trans hden)
  have hstep' : ‖F v - v - (S : ℂ)‖ ≤ S / 2 := by
    rw [hF]
    simpa only [add_sub_cancel_left] using hstep
  refine ⟨hstep', ?_⟩
  have hwidth : L * S ≤ W / 16 := by
    have hm := mul_le_mul_of_nonneg_right hsz hW.le
    have hxx := congrArg (fun x : ℝ => L * x) (sq_abs v.re)
    have hcross := mul_nonneg hL0 (mul_nonneg (abs_nonneg v.re) hh.le)
    dsimp [S, W] at *
    nlinarith only [hm, hxx, hcross]
  have hnormv : ‖v‖ ≤ 2 * r := by
    have hn := Complex.norm_le_abs_re_add_abs_im v
    have hWbound : W ≤ 2 * r := by dsimp [W]; linarith only [hv, hhr]
    nlinarith only [hn, hwidth, hthin, hv, hWbound, hr]
  have hsmall : 2 * (‖v‖ + h) ≤ 1 / 2 := by
    linarith only [hnormv, hhr, hrsmall]
  have hcut : |v.im| + ‖F v - v‖ ≤ W / 4 := by
    have hn := (model_step_bounds hS.le hstep').2.2
    have hsz' : (L + 2) * W ≤ 1 / 16 := by
      have hWbound : W ≤ r + h := by dsimp [W]; linarith only [hv]
      have hm := mul_le_mul_of_nonneg_left hWbound (by positivity : 0 ≤ 2 * L)
      have hc : (L + 2) * W ≤ 2 * L * W := by nlinarith only [hL, hW.le]
      linarith only [hm, hc, hsize]
    have hsW : S ≤ W ^ 2 := by
      dsimp [S, W]
      nlinarith only [sq_abs v.re, mul_nonneg (abs_nonneg v.re) hh.le]
    have hm₁ := mul_le_mul_of_nonneg_left hsW (by linarith only [hL] : 0 ≤ L + 2)
    have hm₂ := mul_le_mul_of_nonneg_right hsz' hW.le
    nlinarith only [hn, hthin, hm₁, hm₂, hW.le, hS.le]
  have hdist2 : (‖v‖ + h) ^ 2 ≤ 3 * S := by
    have hcross := mul_nonneg (abs_nonneg v.re) (abs_nonneg v.im)
    have hn := Complex.sq_norm_sub_sq_re v
    have hsquare := sq_nonneg (‖v‖ - h)
    dsimp [S]
    nlinarith only [hden, hcross, hn, hsquare, sq_nonneg v.re, sq_nonneg h]
  have he := norm_modelCoordinate_step hh hR (hhr.trans (by linarith only [hrR, hr]))
    (hnormv.trans hrR) hP hPb hPv hPnorm hs ht hsmall hF hcut
  apply he.trans
  have hC : 0 ≤ (3 + 2 * (2 * (2 / R ^ 2)) + 3 * (2 / R)) * 2 ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hdist2 hC
  nlinarith only [hm]

end Submission.Obl.transit_gate_passage
