import Mathlib

open Finset Polynomial Topology Filter Metric MeasureTheory

private noncomputable def putnam_1968_b4_phi (x : ℝ) : ℝ := x - 1 / x

private noncomputable def putnam_1968_b4_negInv (x : ℝ) : ℝ := -1 / x

private lemma putnam_1968_b4_phi_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt putnam_1968_b4_phi (1 + (x ^ 2)⁻¹) x := by
  unfold putnam_1968_b4_phi
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using (hasDerivAt_inv hx)
  have h := (hasDerivAt_id' x).sub h1
  convert h using 1 <;> first | ring | (funext t; ring) | (funext t; simp [neg_div])

private lemma putnam_1968_b4_negInv_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt putnam_1968_b4_negInv ((x ^ 2)⁻¹) x := by
  unfold putnam_1968_b4_negInv
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using (hasDerivAt_inv hx)
  have h := (hasDerivAt_inv hx).const_mul (-1 : ℝ)
  convert h using 1
  · funext t
    ring
  · ring

private lemma putnam_1968_b4_phi_negInv {x : ℝ} (hx : x ≠ 0) :
    putnam_1968_b4_phi (putnam_1968_b4_negInv x) = putnam_1968_b4_phi x := by
  unfold putnam_1968_b4_phi putnam_1968_b4_negInv
  field_simp [hx]
  ring_nf

private lemma putnam_1968_b4_phi_continuousOn_pos {a b : ℝ} (ha : 0 < a) :
    ContinuousOn putnam_1968_b4_phi (Set.Icc a b) := by
  unfold putnam_1968_b4_phi
  exact continuousOn_id.sub (continuousOn_const.div continuousOn_id (by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)))

private lemma putnam_1968_b4_negInv_continuousOn_pos {a b : ℝ} (ha : 0 < a) :
    ContinuousOn putnam_1968_b4_negInv (Set.Icc a b) := by
  unfold putnam_1968_b4_negInv
  exact continuousOn_const.div continuousOn_id (by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1))

private lemma putnam_1968_b4_phi_continuousOn_neg {a b : ℝ} (hb : b < 0) :
    ContinuousOn putnam_1968_b4_phi (Set.Icc a b) := by
  unfold putnam_1968_b4_phi
  exact continuousOn_id.sub (continuousOn_const.div continuousOn_id (by
    intro x hx
    exact ne_of_lt (lt_of_le_of_lt hx.2 hb)))

private lemma putnam_1968_b4_phi_monoOn_pos {a b : ℝ} (ha : 0 < a) :
    MonotoneOn putnam_1968_b4_phi (Set.Icc a b) := by
  intro x hx z hz hxz
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hzpos : 0 < z := lt_of_lt_of_le ha hz.1
  unfold putnam_1968_b4_phi
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hzne : z ≠ 0 := ne_of_gt hzpos
  have hprod : 0 < x * z := mul_pos hxpos hzpos
  have hdiff : 0 ≤ z - x := sub_nonneg.mpr hxz
  have hcalc : 0 ≤ (z - x) * (1 + 1 / (x * z)) := by positivity
  have heq : z - 1 / z - (x - 1 / x) = (z - x) * (1 + 1 / (x * z)) := by
    field_simp [hxne, hzne]
    ring_nf
  nlinarith

private lemma putnam_1968_b4_negInv_monoOn_pos {a b : ℝ} (ha : 0 < a) :
    MonotoneOn putnam_1968_b4_negInv (Set.Icc a b) := by
  intro x hx z hz hxz
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hzpos : 0 < z := lt_of_lt_of_le ha hz.1
  unfold putnam_1968_b4_negInv
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hzne : z ≠ 0 := ne_of_gt hzpos
  have hprod : 0 < x * z := mul_pos hxpos hzpos
  have hdiff : 0 ≤ z - x := sub_nonneg.mpr hxz
  have hcalc : 0 ≤ (z - x) / (x * z) := div_nonneg hdiff hprod.le
  have heq : (-1 / z) - (-1 / x) = (z - x) / (x * z) := by
    field_simp [hxne, hzne]
    ring_nf
  nlinarith

private lemma putnam_1968_b4_one_div_le_self_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    1 / y ≤ y := by
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [div_le_iff₀ hypos]
  have hmul : (1 : ℝ) * y ≤ y * y := mul_le_mul_of_nonneg_right hy hypos.le
  nlinarith

private lemma putnam_1968_b4_phi_image_pos {y : ℝ} (hy : 1 < y) :
    putnam_1968_b4_phi '' Set.Icc (1 / y) y =
      Set.Icc (1 / y - y) (y - 1 / y) := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hle : 1 / y ≤ y := putnam_1968_b4_one_div_le_self_of_one_le hy.le
  have hcont : ContinuousOn putnam_1968_b4_phi (Set.Icc (1 / y) y) :=
    putnam_1968_b4_phi_continuousOn_pos (one_div_pos.mpr hypos)
  have hmono : MonotoneOn putnam_1968_b4_phi (Set.Icc (1 / y) y) :=
    putnam_1968_b4_phi_monoOn_pos (one_div_pos.mpr hypos)
  have h := hcont.image_Icc_of_monotoneOn hle hmono
  convert h using 1
  all_goals
    unfold putnam_1968_b4_phi
    field_simp [ne_of_gt hypos]

private lemma putnam_1968_b4_negInv_image_pos {y : ℝ} (hy : 1 < y) :
    putnam_1968_b4_negInv '' Set.Icc (1 / y) y = Set.Icc (-y) (-(1 / y)) := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hle : 1 / y ≤ y := putnam_1968_b4_one_div_le_self_of_one_le hy.le
  have hcont : ContinuousOn putnam_1968_b4_negInv (Set.Icc (1 / y) y) :=
    putnam_1968_b4_negInv_continuousOn_pos (one_div_pos.mpr hypos)
  have hmono : MonotoneOn putnam_1968_b4_negInv (Set.Icc (1 / y) y) :=
    putnam_1968_b4_negInv_monoOn_pos (one_div_pos.mpr hypos)
  have h := hcont.image_Icc_of_monotoneOn hle hmono
  convert h using 1
  all_goals
    unfold putnam_1968_b4_negInv
    field_simp [ne_of_gt hypos]

private lemma putnam_1968_b4_annulus_eq_half_open {y : ℝ} (hy : 0 < y) :
    ball (0 : ℝ) y \ ball 0 (1 / y) =
      (Set.Ioc (-y) (-(1 / y)) ∪ Set.Ico (1 / y) y : Set ℝ) := by
  ext x
  constructor
  · intro hx
    rw [Set.mem_diff, mem_ball, mem_ball] at hx
    simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs] at hx
    rw [Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
    have hxy : |x| < y := hx.1
    have hxsmall : ¬ |x| < 1 / y := hx.2
    have hle_abs : 1 / y ≤ |x| := le_of_not_gt hxsmall
    rcases le_total 0 x with hx0 | hxle0
    · right
      constructor
      · simpa [abs_of_nonneg hx0] using hle_abs
      · exact (abs_lt.mp hxy).2
    · have hxneg : x < 0 := lt_of_le_of_ne hxle0 (by
        intro h0
        have : (1 / y : ℝ) ≤ 0 := by simpa [h0] using hle_abs
        linarith [one_div_pos.mpr hy])
      left
      constructor
      · exact (abs_lt.mp hxy).1
      · have hneg_abs : |x| = -x := abs_of_neg hxneg
        have : 1 / y ≤ -x := by simpa [hneg_abs] using hle_abs
        linarith
  · intro hx
    rw [Set.mem_diff, mem_ball, mem_ball]
    simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs]
    rw [Set.mem_union, Set.mem_Ioc, Set.mem_Ico] at hx
    constructor
    · rcases hx with hx | hx
      · exact abs_lt.mpr ⟨hx.1, by linarith [hy, one_div_pos.mpr hy, hx.2]⟩
      · exact abs_lt.mpr ⟨by linarith [hy, one_div_pos.mpr hy, hx.1], hx.2⟩
    · intro hsmall
      rcases hx with hx | hx
      · have hneg : x < 0 := lt_of_le_of_lt hx.2 (neg_lt_zero.mpr (one_div_pos.mpr hy))
        have hle : 1 / y ≤ |x| := by
          rw [abs_of_neg hneg]
          linarith
        exact not_lt_of_ge hle hsmall
      · have hle : 1 / y ≤ |x| := le_trans hx.1 (le_abs_self x)
        exact not_lt_of_ge hle hsmall

private lemma putnam_1968_b4_annulus_ae_eq_closed {y : ℝ} (hy : 0 < y) :
    ball (0 : ℝ) y \ ball 0 (1 / y) =ᵐ[volume]
      (Set.Icc (-y) (-(1 / y)) ∪ Set.Icc (1 / y) y : Set ℝ) := by
  calc
    ball (0 : ℝ) y \ ball 0 (1 / y) =ᵐ[volume]
        (Set.Ioc (-y) (-(1 / y)) ∪ Set.Ico (1 / y) y : Set ℝ) := by
      rw [putnam_1968_b4_annulus_eq_half_open hy]
    _ =ᵐ[volume] (Set.Icc (-y) (-(1 / y)) ∪ Set.Icc (1 / y) y : Set ℝ) :=
      (Ioc_ae_eq_Icc (μ := volume)).union (Ico_ae_eq_Icc (μ := volume))

private lemma putnam_1968_b4_ball_ae_eq_closed (a : ℝ) :
    ball (0 : ℝ) a =ᵐ[volume] Set.Icc (-a) a := by
  rw [Real.ball_zero_eq_Ioo]
  exact Ioo_ae_eq_Icc (μ := volume)

private lemma putnam_1968_b4_integral_closed_identity
    (f : ℝ → ℝ) (hfcont : Continuous f) {y : ℝ} (hy : 1 < y) :
    (∫ x in (Set.Icc (-y) (-(1 / y)) ∪ Set.Icc (1 / y) y : Set ℝ),
        f (putnam_1968_b4_phi x) ∂volume)
      = ∫ x in Set.Icc (1 / y - y) (y - 1 / y), f x ∂volume := by
  let pos : Set ℝ := Set.Icc (1 / y) y
  let neg : Set ℝ := Set.Icc (-y) (-(1 / y))
  let whole : Set ℝ := Set.Icc (1 / y - y) (y - 1 / y)
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hpos0 : 0 < 1 / y := one_div_pos.mpr hypos
  have hpos_meas : MeasurableSet pos := measurableSet_Icc
  have hwhole_image : putnam_1968_b4_phi '' pos = whole := by
    simpa [pos, whole] using putnam_1968_b4_phi_image_pos hy
  have hneg_image : putnam_1968_b4_negInv '' pos = neg := by
    simpa [pos, neg] using putnam_1968_b4_negInv_image_pos hy
  have hpos_int : IntegrableOn (fun x => f (putnam_1968_b4_phi x)) pos := by
    have hcont : ContinuousOn (fun x => f (putnam_1968_b4_phi x)) pos := by
      simpa [Function.comp_def, pos] using
        hfcont.comp_continuousOn
          (putnam_1968_b4_phi_continuousOn_pos (a := 1 / y) (b := y) hpos0)
    exact hcont.integrableOn_compact isCompact_Icc
  have hneg_int : IntegrableOn (fun x => f (putnam_1968_b4_phi x)) neg := by
    have hbneg : -(1 / y) < 0 := neg_lt_zero.mpr hpos0
    have hcont : ContinuousOn (fun x => f (putnam_1968_b4_phi x)) neg := by
      simpa [Function.comp_def, neg] using
        hfcont.comp_continuousOn
          (putnam_1968_b4_phi_continuousOn_neg (a := -y) (b := -(1 / y)) hbneg)
    exact hcont.integrableOn_compact isCompact_Icc
  have hweight_int :
      IntegrableOn (fun x => (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x)) pos := by
    have hweight_cont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) pos := by
      exact (continuousOn_id.pow 2).inv₀ (by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hpos0 hx.1
        exact pow_ne_zero 2 (ne_of_gt hxpos))
    have hcomp_cont : ContinuousOn (fun x => f (putnam_1968_b4_phi x)) pos := by
      simpa [Function.comp_def, pos] using
        hfcont.comp_continuousOn
          (putnam_1968_b4_phi_continuousOn_pos (a := 1 / y) (b := y) hpos0)
    exact (hweight_cont.mul hcomp_cont).integrableOn_compact isCompact_Icc
  have hphi_cv :
      (∫ u in whole, f u ∂volume)
        = ∫ x in pos, (1 + (x ^ 2)⁻¹) * f (putnam_1968_b4_phi x) ∂volume := by
    have h := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      (s := pos) (f := putnam_1968_b4_phi) (f' := fun x : ℝ => 1 + (x ^ 2)⁻¹)
      hpos_meas
      (fun x hx => (putnam_1968_b4_phi_hasDerivAt (by
        have hxpos : 0 < x := lt_of_lt_of_le hpos0 hx.1
        exact ne_of_gt hxpos)).hasDerivWithinAt)
      (by
        simpa [pos] using
          putnam_1968_b4_phi_monoOn_pos (a := 1 / y) (b := y) hpos0)
      f
    simpa [hwhole_image, smul_eq_mul] using h
  have hneg_cv :
      (∫ u in neg, f (putnam_1968_b4_phi u) ∂volume)
        = ∫ x in pos, (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x) ∂volume := by
    have h := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      (s := pos) (f := putnam_1968_b4_negInv) (f' := fun x : ℝ => (x ^ 2)⁻¹)
      hpos_meas
      (fun x hx => (putnam_1968_b4_negInv_hasDerivAt (by
        have hxpos : 0 < x := lt_of_lt_of_le hpos0 hx.1
        exact ne_of_gt hxpos)).hasDerivWithinAt)
      (by
        simpa [pos] using
          putnam_1968_b4_negInv_monoOn_pos (a := 1 / y) (b := y) hpos0)
      (fun u => f (putnam_1968_b4_phi u))
    rw [hneg_image] at h
    refine h.trans ?_
    refine setIntegral_congr_fun hpos_meas ?_
    intro x hx
    have hxne : x ≠ 0 := by
      have hxpos : 0 < x := lt_of_lt_of_le hpos0 hx.1
      exact ne_of_gt hxpos
    simp [smul_eq_mul, putnam_1968_b4_phi_negInv hxne]
  have hsplit :
      (∫ x in pos, (1 + (x ^ 2)⁻¹) * f (putnam_1968_b4_phi x) ∂volume)
        = (∫ x in pos, f (putnam_1968_b4_phi x) ∂volume)
          + ∫ x in pos, (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x) ∂volume := by
    calc
      (∫ x in pos, (1 + (x ^ 2)⁻¹) * f (putnam_1968_b4_phi x) ∂volume)
          = ∫ x in pos, f (putnam_1968_b4_phi x)
              + (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x) ∂volume := by
            refine setIntegral_congr_fun hpos_meas ?_
            intro x hx
            ring_nf
      _ = (∫ x in pos, f (putnam_1968_b4_phi x) ∂volume)
            + ∫ x in pos, (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x) ∂volume := by
            simpa using (integral_add hpos_int hweight_int)
  have hdisj : Disjoint neg pos := by
    rw [Set.disjoint_left]
    intro x hxneg hxpos
    have hxle : x ≤ -(1 / y) := hxneg.2
    have hxge : 1 / y ≤ x := hxpos.1
    linarith [hpos0]
  calc
    (∫ x in (Set.Icc (-y) (-(1 / y)) ∪ Set.Icc (1 / y) y : Set ℝ),
        f (putnam_1968_b4_phi x) ∂volume)
        = ∫ x in neg ∪ pos, f (putnam_1968_b4_phi x) ∂volume := by simp [neg, pos]
    _ = (∫ x in neg, f (putnam_1968_b4_phi x) ∂volume)
        + ∫ x in pos, f (putnam_1968_b4_phi x) ∂volume := by
        simpa using (setIntegral_union hdisj hpos_meas hneg_int hpos_int)
    _ = (∫ x in pos, (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x) ∂volume)
        + ∫ x in pos, f (putnam_1968_b4_phi x) ∂volume := by
        exact congrArg (fun t => t + ∫ x in pos, f (putnam_1968_b4_phi x) ∂volume) hneg_cv
    _ = (∫ x in pos, f (putnam_1968_b4_phi x) ∂volume)
        + ∫ x in pos, (x ^ 2)⁻¹ * f (putnam_1968_b4_phi x) ∂volume := by
        exact add_comm _ _
    _ = ∫ x in pos, (1 + (x ^ 2)⁻¹) * f (putnam_1968_b4_phi x) ∂volume := hsplit.symm
    _ = ∫ x in whole, f x ∂volume := hphi_cv.symm
    _ = ∫ x in Set.Icc (1 / y - y) (y - 1 / y), f x ∂volume := by simp [whole]

private lemma putnam_1968_b4_annulus_integral_eq_ball
    (f : ℝ → ℝ) (hfcont : Continuous f) {y : ℝ} (hy : 1 < y) :
    (∫ x in (ball (0 : ℝ) y \ ball 0 (1 / y)), f (x - 1 / x) ∂volume)
      = ∫ x in ball 0 (y - 1 / y), f x ∂volume := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hball :
      (∫ x in ball (0 : ℝ) (y - 1 / y), f x ∂volume)
        = ∫ x in Set.Icc (-(y - 1 / y)) (y - 1 / y), f x ∂volume :=
    setIntegral_congr_set (putnam_1968_b4_ball_ae_eq_closed (y - 1 / y))
  calc
    (∫ x in (ball (0 : ℝ) y \ ball 0 (1 / y)), f (x - 1 / x) ∂volume)
        = ∫ x in (ball (0 : ℝ) y \ ball 0 (1 / y)),
            f (putnam_1968_b4_phi x) ∂volume := by
        simp [putnam_1968_b4_phi]
    _ = ∫ x in (Set.Icc (-y) (-(1 / y)) ∪ Set.Icc (1 / y) y : Set ℝ),
          f (putnam_1968_b4_phi x) ∂volume := by
        exact setIntegral_congr_set (putnam_1968_b4_annulus_ae_eq_closed hypos)
    _ = ∫ x in Set.Icc (1 / y - y) (y - 1 / y), f x ∂volume :=
        putnam_1968_b4_integral_closed_identity f hfcont hy
    _ = ∫ x in Set.Icc (-(y - 1 / y)) (y - 1 / y), f x ∂volume := by
        congr 1
        ring_nf
    _ = ∫ x in ball (0 : ℝ) (y - 1 / y), f x ∂volume := hball.symm

private lemma putnam_1968_b4_tendsto_sub_one_div_atTop :
    Tendsto (fun y : ℝ => y - 1 / y) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max (1 : ℝ) (b + 1), ?_⟩
  intro y hy
  have hy1 : (1 : ℝ) ≤ y := le_trans (le_max_left _ _) hy
  have hyb : b + 1 ≤ y := le_trans (le_max_right _ _) hy
  have hone : 1 / y ≤ 1 := by
    simpa [one_div] using inv_le_one_of_one_le₀ hy1
  linarith

/--
Suppose that $f : \mathbb{R} \to \mathbb{R}$ is continuous on $(-\infty, \infty)$ and that $\int_{-\infty}^{\infty} f(x) dx$ exists. Prove that $$\int_{-\infty}^{\infty} f\left(x - \frac{1}{x}\right) dx = \int_{-\infty}^{\infty} f(x) dx.$$
-/
theorem putnam_1968_b4
(f : ℝ → ℝ)
(hf : Continuous f ∧ ∃ r : ℝ, Tendsto (fun y => ∫ x in ball 0 y, f x) atTop (𝓝 r))
: ∃ r : ℝ, Tendsto (fun y => ∫ x in (ball 0 y \ ball 0 (1 / y)), f (x - 1/x)) atTop (𝓝 r) ∧ Tendsto (fun y => ∫ x in ball 0 y, f x) atTop (𝓝 r) :=
by
  rcases hf.2 with ⟨r, hr⟩
  refine ⟨r, ?_, hr⟩
  have hcomp :
      Tendsto (fun y : ℝ => ∫ x in ball 0 (y - 1 / y), f x) atTop (𝓝 r) := by
    simpa [Function.comp_def] using
      hr.comp putnam_1968_b4_tendsto_sub_one_div_atTop
  have heq :
      (fun y : ℝ => ∫ x in (ball 0 y \ ball 0 (1 / y)), f (x - 1 / x))
        =ᶠ[atTop] (fun y : ℝ => ∫ x in ball 0 (y - 1 / y), f x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    simpa using putnam_1968_b4_annulus_integral_eq_ball f hf.1 hy
  exact hcomp.congr' heq.symm
