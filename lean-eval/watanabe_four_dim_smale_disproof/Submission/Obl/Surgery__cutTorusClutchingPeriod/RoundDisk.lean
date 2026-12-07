import Mathlib
import Submission.Lib.TetrahedronIntegral

/- Adapted from this LOT tree, o020, x0089 at f23bbde, RoundDisk.lean. -/

/-!
# The square chart on a round clutching disk

The segment from the marked boundary point to the moving boundary point
sweeps out the disk once. Its open segments are disjoint and have positive
Jacobian. The three stationary edges of the closed square map to the marked
point, as required by the frozen clutching chart.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.RoundDisk

open Submission.Lib.TetrahedronIntegral
open Real Set MeasureTheory Matrix
open scoped ContDiff

noncomputable section

def rim (t : ℝ) : Base := (cos (2 * π * t), sin (2 * π * t))
def mark : Base := (1,0)
def chart (q : Base) : Base := (1 + q.1 * ((rim q.2).1 - 1), q.1 * (rim q.2).2)

def openSquare : Set Base := Ioo 0 1 ×ˢ Ioo 0 1
def openDisk : Set Base := {w | w.1 ^ 2 + w.2 ^ 2 < 1}
def closedDisk : Set Base := {w | w.1 ^ 2 + w.2 ^ 2 ≤ 1}

theorem smooth_chart : ContDiff ℝ ∞ chart := by unfold chart rim; fun_prop

theorem chart_base (t : ℝ) : chart (0,t) = mark := by simp [chart,mark]
theorem chart_seam (t : ℝ) : chart (1,t) = rim t := by simp [chart]
theorem chart_at_zero (s : ℝ) : chart (s,0) = mark := by simp [chart,rim,mark]
theorem chart_at_one (s : ℝ) : chart (s,1) = mark := by simp [chart,rim,mark]

private theorem norm_identity (s t : ℝ) :
    (chart (s,t)).1 ^ 2 + (chart (s,t)).2 ^ 2 =
      1 - 2 * s * (1-s) * (1-cos (2*π*t)) := by
  simp only [chart,rim]
  linear_combination s^2 * cos_sq_add_sin_sq (2*π*t)

private theorem rim_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : cos (2*π*t) < 1 := by
  have hp : 0 < 2*π*t := mul_pos two_pi_pos ht.1
  have hlt : 2*π*t < 2*π := mul_lt_of_lt_one_right two_pi_pos ht.2
  exact lt_of_le_of_ne (cos_le_one _) (fun h ↦ hp.ne' <|
    (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hlt).1 h)

theorem chart_closed : MapsTo chart square closedDisk := by
  rintro ⟨s,t⟩ ⟨hs,_⟩
  change (chart (s,t)).1 ^ 2 + (chart (s,t)).2 ^ 2 ≤ 1
  rw [norm_identity]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2))
    (sub_nonneg.mpr (cos_le_one _)))

theorem chart_open : MapsTo chart openSquare openDisk := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  change (chart (s,t)).1 ^ 2 + (chart (s,t)).2 ^ 2 < 1
  rw [norm_identity]
  exact sub_lt_self _ (mul_pos (mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)) (sub_pos.mpr (rim_lt ht)))

private def segmentParameter (w : Base) : ℝ := ((w.1-1)^2 + w.2^2) / (2*(1-w.1))

private theorem segmentParameter_chart {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    segmentParameter (chart (s,t)) = s := by
  have h := sub_neg.mpr (rim_lt ht)
  have hd : 2*(1 - (chart (s,t)).1) ≠ 0 := by
    change 2*(1 - (1 + s * (cos (2*π*t)-1))) ≠ 0
    nlinarith [mul_neg_of_pos_of_neg hs h]
  apply (div_eq_iff hd).2
  simp only [chart,rim]
  linear_combination s^2 * cos_sq_add_sin_sq (2*π*t)

private theorem rim_complex (t : ℝ) :
    (⟨(rim t).1,(rim t).2⟩ : ℂ) = circleMap 0 1 (2*π*t) := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (Complex.re_add_im _).symm

private theorem rim_injOn : InjOn rim (Ioo 0 1) := by
  intro s hs t ht h
  have he := (rim_complex s).symm.trans ((congrArg (fun z : Base ↦ (⟨z.1,z.2⟩ : ℂ)) h).trans (rim_complex t))
  have hd : |2*π*s - 2*π*t| < 2*π := by
    rw [abs_lt]
    constructor <;> nlinarith [mul_pos two_pi_pos hs.1, mul_pos two_pi_pos ht.1,
      mul_lt_of_lt_one_right two_pi_pos hs.2, mul_lt_of_lt_one_right two_pi_pos ht.2]
  exact (mul_right_inj' two_pi_pos.ne').mp (eq_of_circleMap_eq one_ne_zero hd he)

theorem chart_injOn : InjOn chart openSquare := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩ ⟨u,v⟩ ⟨hu,hv⟩ he
  have h := congrArg segmentParameter he
  rw [segmentParameter_chart hs.1 ht, segmentParameter_chart hu.1 hv] at h
  change s = u at h
  subst u
  congr 1
  apply rim_injOn ht hv
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  apply Prod.ext
  · apply sub_left_injective (b := (1 : ℝ))
    exact (mul_right_inj' hs.1.ne').mp (add_left_cancel h₁)
  · exact (mul_right_inj' hs.1.ne').mp h₂

private theorem exists_rim {a b : ℝ} (hab : a^2+b^2=1) (ha : a ≠ 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, rim t = (a,b) := by
  let z : ℂ := ⟨a,b⟩
  have hn : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    nlinarith
  have hz : z ∈ Metric.sphere 0 |(1:ℝ)| := by
    simp only [Metric.mem_sphere, dist_zero_right, abs_one]
    nlinarith [norm_nonneg z]
  rw [← image_circleMap_Ioc] at hz
  obtain ⟨θ,hθ,hz⟩ := hz
  have hθ' : θ < 2*π := lt_of_le_of_ne hθ.2 (fun h ↦ by
    subst θ
    apply ha
    have hc := congrArg Complex.re hz.symm
    simpa [circleMap,z,Complex.exp_mul_I] using hc)
  refine ⟨θ / (2*π), ⟨div_pos hθ.1 two_pi_pos, (div_lt_one two_pi_pos).2 hθ'⟩, ?_⟩
  have he : 2*π * (θ / (2*π)) = θ := by field_simp
  have hc := (rim_complex (θ / (2*π))).trans (by rwa [he] : circleMap 0 1 (2*π*(θ/(2*π))) = z)
  exact Prod.ext (congrArg Complex.re hc) (congrArg Complex.im hc)

theorem chart_surjOn : SurjOn chart openSquare openDisk := by
  rintro ⟨a,b⟩ hab
  change a^2+b^2<1 at hab
  have ha : a < 1 := by nlinarith [sq_nonneg b, sq_nonneg (a-1)]
  let s := segmentParameter (a,b)
  have hd : 0 < 2*(1-a) := by linarith
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by positivity [sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)]) hd
    · exact (div_lt_one hd).2 (by nlinarith)
  have he : s * (2 * (1-a)) = (a-1)^2 + b^2 := div_mul_cancel₀ _ hd.ne'
  have hn : (1 + (a-1)/s)^2 + (b/s)^2 = 1 := by
    field_simp [hs.1.ne']
    nlinarith
  obtain ⟨t,ht,hrt⟩ := exists_rim hn (by
    intro heq
    have : (a-1)/s = 0 := by linarith
    exact (div_ne_zero (sub_ne_zero.mpr ha.ne) hs.1.ne') this)
  refine ⟨(s,t),⟨hs,ht⟩,?_⟩
  apply Prod.ext <;> simp [chart,hrt] <;> field_simp [hs.1.ne']
  ring

/-- The square covers the open disk once. -/
theorem chart_image : chart '' openSquare = openDisk := chart_open.image_subset.antisymm chart_surjOn

/-- The determinant in the standard ordered base coordinates. -/
theorem det_chart (q : Base) :
    (fderiv ℝ chart q).det = 2*π*q.1*(1-cos (2*π*q.2)) := by
  let T := ContinuousLinearMap.snd ℝ ℝ ℝ
  let θ := 2*π*q.2
  have hdθ : HasFDerivAt (fun z : Base ↦ 2*π*z.2) ((2*π) • T) q :=
    hasFDerivAt_snd.const_mul _
  have hc := (hasDerivAt_cos θ).comp_hasFDerivAt q hdθ
  have hs := (hasDerivAt_sin θ).comp_hasFDerivAt q hdθ
  have hd := ((hasFDerivAt_fst.mul (hc.sub_const 1)).const_add 1).prodMk (hasFDerivAt_fst.mul hs)
  have he : fderiv ℝ chart q = _ := hd.fderiv
  rw [he]
  change (LinearMap.det _) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, T, θ]
  linear_combination 2*π*q.1 * cos_sq_add_sin_sq (2*π*q.2)

theorem det_chart_pos {q : Base} (hq : q ∈ openSquare) : 0 < (fderiv ℝ chart q).det := by
  rw [det_chart]
  exact mul_pos (mul_pos two_pi_pos hq.1.1) (sub_pos.mpr (rim_lt hq.2))

/-- Integration on the round disk expressed in the positive square chart. -/
theorem integral_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Base → F) :
    (∫ w in openDisk, f w) = ∫ q in openSquare, (fderiv ℝ chart q).det • f (chart q) := by
  rw [← chart_image, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Ioo) (fun q _ ↦
      (smooth_chart.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt) chart_injOn]
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun q hq ↦ by rw [abs_of_pos (det_chart_pos hq)])

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.RoundDisk
