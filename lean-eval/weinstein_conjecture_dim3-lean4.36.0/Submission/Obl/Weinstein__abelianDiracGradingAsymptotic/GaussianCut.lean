import Mathlib

/-! # Gaussian smoothing at a spectral cut -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open Real Set Metric

/-- Zero belongs to the positive half of the spectrum. -/
def stepAt (w x : ℝ) : ℝ := if w ≤ x then 1 else 0

def gaussianWeight (x : ℝ) : ℝ := exp (-(x ^ 2) / 4)

private theorem gaussianWeight_pos (x : ℝ) : 0 < gaussianWeight x := exp_pos _

private theorem gaussian_le_weight (x : ℝ) : exp (-(x ^ 2)) ≤ gaussianWeight x :=
  exp_le_exp.mpr (by nlinarith [sq_nonneg x])

private theorem density_deriv (c x : ℝ) :
    HasDerivAt (fun z : ℝ => c * exp (-(z ^ 2))) (c * (-2*x) * exp (-(x ^ 2))) x := by
  convert ((((hasDerivAt_id x).pow 2).neg.exp).const_mul c) using 1 <;> simp
  ring

private theorem density_deriv_bound (c x z : ℝ) (hz : |z-x| ≤ 1) :
    |c * (-2*z) * exp (-(z ^ 2))| ≤ (2 * |c| * exp 1) * gaussianWeight x := by
  have h1 : |z| ≤ exp (z^2/2) := by
    have := add_one_le_exp (z^2/2)
    nlinarith [sq_nonneg (|z|-1), sq_abs z]
  have h2 : exp (-(z^2)/2) ≤ exp 1 * gaussianWeight x := by
    unfold gaussianWeight
    rw [← exp_add, exp_le_exp]
    have he := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).2 hz
    rw [sq_abs] at he
    nlinarith [sq_nonneg (2*z-x)]
  have h3 : |z| * exp (-(z ^ 2)) ≤ exp (-(z^2)/2) := by
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  calc
    _ = (2 * |c|) * (|z| * exp (-(z^2))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      norm_num
      ring
    _ ≤ (2 * |c|) * (exp 1 * gaussianWeight x) :=
      mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
    _ = _ := by ring

private theorem gaussian_taylor {G : ℝ → ℝ} {c : ℝ}
    (hG : ∀ z, HasDerivAt G (c * exp (-(z^2))) z) (x y : ℝ) (hxy : |y-x| ≤ 1) :
    |G y - G x - c * exp (-(x^2)) * (y-x)| ≤
      (2 * |c| * exp 1) * gaussianWeight x * (y-x)^2 := by
  let d (z : ℝ) := c * exp (-(z^2))
  let K := (2 * |c| * exp 1) * gaussianWeight x
  have hK : 0 ≤ K := mul_nonneg (by positivity) (gaussianWeight_pos _).le
  let S := closedBall x |y-x|
  have hx : x ∈ S := mem_closedBall_self (abs_nonneg _)
  have hy : y ∈ S := by simp [S, mem_closedBall, Real.dist_eq]
  have hd (z) (hz : z ∈ S) : ‖d z - d x‖ ≤ K * |y-x| := by
    have h := (convex_closedBall x |y-x|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (density_deriv c u).hasDerivWithinAt)
      (fun u hu => density_deriv_bound c x u ((mem_closedBall.mp hu).trans hxy))
      hx hz
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hK)
  have h := (convex_closedBall x |y-x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => G z - z * d x)
    (fun z _ => ((hG z).sub ((hasDerivAt_id z).mul_const (d x))).hasDerivWithinAt)
    (by simpa only [one_mul] using hd) hx hy
  convert h using 1
  · rw [Real.norm_eq_abs]
    congr 1
    dsimp [d]
    ring
  · change K * (y-x)^2 = K * |y-x| * |y-x|
    rw [mul_assoc K, ← sq, sq_abs]

/-- Moving the subtracted step to a fixed positive cut changes the smoothing
error only on the bounded interval between the two cuts. -/
theorem shifted_step_bound {G : ℝ → ℝ} {D w : ℝ} (hw : 0 ≤ w)
    (htail : ∀ x, |G x - stepAt 0 x| ≤ D * gaussianWeight x) (x : ℝ) :
    |G x - stepAt w x| ≤ (D + exp (w^2/4)) * gaussianWeight x := by
  calc
    _ ≤ |G x - stepAt 0 x| + |stepAt 0 x - stepAt w x| := abs_sub_le _ _ _
    _ ≤ D * gaussianWeight x + exp (w^2/4) * gaussianWeight x := by
      apply add_le_add (htail x)
      by_cases hx : 0 ≤ x
      · by_cases h : w ≤ x
        · simp [stepAt, hx, h]
          exact mul_nonneg (exp_pos _).le (gaussianWeight_pos x).le
        · simp only [stepAt, hx, h, ite_true, ite_false, sub_zero, abs_one]
          unfold gaussianWeight
          rw [← exp_add, ← Real.exp_zero]
          apply exp_le_exp.mpr
          nlinarith [sq_le_sq₀ hx hw |>.2 (le_of_not_ge h)]
      · simp [stepAt, hx, not_le.mpr ((lt_of_not_ge hx).trans_le hw)]
        exact mul_nonneg (exp_pos _).le (gaussianWeight_pos x).le
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Two endpoint Gaussian weights control the Taylor remainder of the
regularized step. Only the old eigenvalue must be separated from the cut. -/
theorem gaussian_cut_remainder {G : ℝ → ℝ} {D c w δ : ℝ}
    (hG : ∀ x, HasDerivAt G (c * exp (-(x^2))) x)
    (htail : ∀ x, |G x - stepAt w x| ≤ D * gaussianWeight x)
    (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ K ≥ (0 : ℝ), ∀ x y, δ ≤ |x-w| →
      |(G y - stepAt w y) - (G x - stepAt w x) - c * exp (-(x^2)) * (y-x)| ≤
        (K * gaussianWeight x + K * gaussianWeight y) * (y-x)^2 := by
  let ε := min 1 δ
  have hε : 0 < ε := lt_min zero_lt_one hδ
  let K := 2 * |c| * exp 1 + D / ε^2 + |c| / ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun x y hx => ?_⟩
  have h0x := (gaussianWeight_pos x).le
  have h0y := (gaussianWeight_pos y).le
  by_cases hsmall : |y-x| < ε
  · have hstep : stepAt w y = stepAt w x := by
      have hlt := hsmall.trans_le (min_le_right 1 δ)
      by_cases hxw : w ≤ x
      · rw [abs_of_nonneg (sub_nonneg.mpr hxw)] at hx
        have hl := (abs_lt.mp hlt).1
        simp [stepAt, hxw, show w ≤ y by linarith]
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hxw))] at hx
        have hl := (abs_lt.mp hlt).2
        simp [stepAt, hxw, show ¬ w ≤ y by linarith]
    rw [hstep, sub_sub_sub_cancel_right]
    apply (gaussian_taylor hG x y (hsmall.le.trans (min_le_left 1 δ))).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hle : 2 * |c| * exp 1 ≤ K := by
      dsimp only [K]
      linarith [show 0 ≤ D / ε^2 by positivity, show 0 ≤ |c| / ε by positivity]
    linarith [mul_le_mul_of_nonneg_right hle h0x, mul_nonneg hK h0y]
  · have he : ε ≤ |y-x| := le_of_not_gt hsmall
    have hs : ε^2 ≤ (y-x)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le he 2
    have hb : D ≤ D / ε^2 * (y-x)^2 := by
      calc
        _ = D / ε^2 * ε^2 := (div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hε))).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    have hc : |c| * |y-x| ≤ |c| / ε * (y-x)^2 := by
      calc
        _ = |c| / ε * ε * |y-x| := by rw [div_mul_cancel₀ _ hε.ne']
        _ ≤ |c| / ε * |y-x| * |y-x| := by gcongr
        _ = _ := by rw [mul_assoc, ← sq, sq_abs]
    calc
      _ ≤ (|G y - stepAt w y| + |G x - stepAt w x|) +
          |c * exp (-(x^2))| * |y-x| := by
        rw [← abs_mul]
        exact (abs_sub _ _).trans (add_le_add_left (abs_sub (G y - stepAt w y) (G x - stepAt w x)) _)
      _ ≤ D * gaussianWeight y + D * gaussianWeight x + (|c| * |y-x|) * gaussianWeight x := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        apply add_le_add (add_le_add (htail _) (htail _))
        rw [mul_right_comm]
        gcongr
        exact gaussian_le_weight x
      _ ≤ (K * gaussianWeight x + K * gaussianWeight y) * (y-x)^2 := by
        dsimp only [K]
        nlinarith [mul_le_mul_of_nonneg_right hb h0x, mul_le_mul_of_nonneg_right hb h0y,
          mul_le_mul_of_nonneg_right hc h0x,
          mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * |c| * exp 1)
            (add_nonneg h0x h0y)) (sq_nonneg (y-x)),
          mul_nonneg (mul_nonneg (by positivity : 0 ≤ |c| / ε) h0y) (sq_nonneg (y-x))]

end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
