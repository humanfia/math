-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIMeridians.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIMeridians.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFluxChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Meridian coordinates on the drilled type-II page

The axial coordinate is constant in the half space containing both logarithmic
sheets. The peg coordinate has positive height outside that half space.
Along each sheet these coordinates are the logarithmic chart of the physical
three-space.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians

open Set Metric Filter Topology TypeIISurface TypeIIFlux
open scoped ContDiff ComplexConjugate

noncomputable section

private def gap := Real.exp (-1) / 4

private theorem gap_pos : 0 < gap := div_pos (Real.exp_pos _) (by norm_num)

private theorem gap_small : 2*gap ≤ 1 := by
  have h : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  unfold gap
  linarith

private def pad (x : ℝ) : ℝ := Real.smoothTransition (1-x/gap)

private theorem smooth_pad : ContDiff ℝ ∞ pad :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

private theorem pad_zero {x : ℝ} (h : gap ≤ x) : pad x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have := (one_le_div gap_pos).mpr h
    linarith)

private theorem pad_at_zero : pad 0 = 1 := by simp [pad]

private def forward (x : ℝ) : ℝ := Real.sqrt (x^2 + pad x)

private theorem forward_pos (x : ℝ) : 0 < forward x := by
  apply Real.sqrt_pos_of_pos
  by_cases hx : x = 0
  · simp [hx, pad_at_zero]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (Real.smoothTransition.nonneg _)

private theorem smooth_forward : ContDiff ℝ ∞ forward := by
  refine ((contDiff_id.pow 2).add smooth_pad).sqrt fun x ↦ ?_
  exact (Real.sqrt_pos.mp (forward_pos x)).ne'

private theorem forward_eq {x : ℝ} (hx : gap ≤ x) : forward x = x := by
  simp [forward, pad_zero hx, Real.sqrt_sq (gap_pos.le.trans hx)]

/-- A globally smooth real correction to the phase about the tunnel. -/
def correction (z : ℂ) : ℝ := Real.arctan (z.im / forward z.re)

theorem smooth_correction : ContDiff ℝ ∞ correction :=
  Real.contDiff_arctan.comp (Complex.imCLM.contDiff.div
    (smooth_forward.comp Complex.reCLM.contDiff) (fun z ↦ (forward_pos z.re).ne'))

private def switch (x : ℝ) : ℝ := Real.smoothTransition ((x-gap)/gap)

private theorem smooth_switch : ContDiff ℝ ∞ switch :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem switch_zero {x : ℝ} (h : x ≤ gap) : switch x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) gap_pos.le)

private theorem switch_one {x : ℝ} (h : 2*gap ≤ x) : switch x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div gap_pos).mpr (by linarith))

private def logRadius (z : ℂ) : ℝ := Real.log (‖z‖^2 + pad z.re) / 2

private theorem smooth_logRadius : ContDiff ℝ ∞ logRadius := by
  refine (((contDiff_norm_sq ℝ).add (smooth_pad.comp Complex.reCLM.contDiff)).log ?_).div_const _
  intro z
  by_cases h : (z : ℂ) = 0
  · simp [h, pad_at_zero]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h))
      (Real.smoothTransition.nonneg _)).ne'

private theorem logRadius_eq {z : ℂ} (h : gap ≤ z.re) : logRadius z = Real.log ‖z‖ := by
  simp [logRadius, pad_zero h, Real.log_pow]

private def radial (z : ℂ) : ℝ :=
  switch z.re * (-logRadius z) + (1-switch z.re)*(1-z.re)

private theorem smooth_radial : ContDiff ℝ ∞ radial :=
  ((smooth_switch.comp Complex.reCLM.contDiff).mul smooth_logRadius.neg).add
    ((contDiff_const.sub (smooth_switch.comp Complex.reCLM.contDiff)).mul
      (contDiff_const.sub Complex.reCLM.contDiff))

/-- A meridian vector for the stationary peg, smooth even after filling the axial tunnel. -/
def pegVector (p : V) : ℂ × ℝ :=
  (⟨correction p.fst, radial p.fst⟩, switch p.fst.re * p.snd + (1-switch p.fst.re))

theorem smooth_pegVector : ContDiff ℝ ∞ pegVector := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  have hf : ContDiff ℝ ∞ (fun p : V ↦ p.fst) := contDiff_fst.comp e.contDiff
  have hs : ContDiff ℝ ∞ (fun p : V ↦ p.snd) := contDiff_snd.comp e.contDiff
  have hc := smooth_correction.comp hf
  have hr := smooth_radial.comp hf
  have hb := smooth_switch.comp (Complex.reCLM.contDiff.comp hf)
  have hℂ := (Complex.ofRealCLM.contDiff.comp hc).add
    ((Complex.ofRealCLM.contDiff.comp hr).mul (contDiff_const (c := Complex.I)))
  convert hℂ.prodMk ((hb.mul hs).add (contDiff_const.sub hb)) using 1
  funext p
  apply Prod.ext
  · apply Complex.ext <;> simp [pegVector, Function.comp_def]
  · rfl

/-- Phase of the axial meridian with the smooth correction removed. -/
def axial (z : ℂ) : ℂ := z / (‖z‖ : ℂ) * Complex.exp (-((correction z : ℝ) : ℂ)*Complex.I)

theorem smooth_axial {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ axial z := by
  have hd : ContDiffAt ℝ ∞ (fun v : ℂ ↦ (‖v‖ : ℂ)⁻¹) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ hz)).inv
      (by change (‖z‖ : ℂ) ≠ 0; exact_mod_cast (norm_ne_zero_iff.mpr hz))
  unfold axial
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id.mul hd).mul (Complex.contDiff_exp.contDiffAt.comp _
    (((Complex.ofRealCLM.contDiff.comp smooth_correction).neg.mul contDiff_const).contDiffAt))

private theorem correction_arg {z : ℂ} (hz : gap ≤ z.re) : correction z = z.arg := by
  rw [correction, forward_eq hz]
  rw [← Complex.tan_arg]
  exact Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (gap_pos.trans_le hz)))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (gap_pos.trans_le hz)))

theorem axial_constant {z : ℂ} (hz : gap ≤ z.re) : axial z = 1 := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz; linarith [gap_pos]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
  rw [axial, correction_arg hz, neg_mul, Complex.exp_neg]
  have he := Complex.norm_mul_exp_arg_mul_I z
  field_simp [hn, Complex.exp_ne_zero]
  linear_combination -he

private theorem patch_front {q : ℂ} (hq : ‖q‖ ≤ 1) :
    2*gap ≤ (Complex.exp (q*Complex.I)).re := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm q).trans hq)
  have hr := abs_le.mp ((Complex.abs_re_le_norm q).trans hq)
  have hcos : 1/2 ≤ Real.cos q.re := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := q.re),
      mul_nonneg (by linarith : 0 ≤ 1-q.re) (by linarith : 0 ≤ 1+q.re)]
  have hexp : Real.exp (-1) ≤ Real.exp (-q.im) := Real.exp_le_exp.mpr (by linarith)
  rw [Complex.exp_re]
  simp only [Complex.mul_I_re, Complex.mul_I_im]
  have hh := mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le
  unfold gap
  linarith

private theorem correction_patch {q : ℂ} (hq : ‖q‖ ≤ 1) :
    correction (Complex.exp (q*Complex.I)) = q.re := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm q).trans hq)
  rw [correction, forward_eq (by linarith [patch_front hq, gap_pos]), Complex.exp_im,
    Complex.exp_re, Complex.mul_I_re, Complex.mul_I_im, mul_div_mul_left _ _ (Real.exp_ne_zero _),
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])]

theorem peg_patch {q : ℂ} (hq : ‖q‖ ≤ 1) (h : ℝ) : pegVector (project (q,h)) = (q,h) := by
  have hf := patch_front hq
  have hb := switch_one hf
  have hr : logRadius (Complex.exp (q*Complex.I)) = -q.im := by
    rw [logRadius_eq (by linarith [gap_pos] : gap ≤ _), Complex.norm_exp, Complex.mul_I_re,
      Real.log_exp]
  simp [pegVector, project, radial, hb, hr, correction_patch hq]

private def mix (t a b : ℝ) := (1-t)*a+t*b

private theorem mix_pos {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix t a b := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg ht.1 hb.le)
  · simpa [mix] using hb

private theorem mix_neg {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : a < 0) (hb : b < 0) :
    mix t a b < 0 := by
  have h := mix_pos ht (neg_pos.mpr ha) (neg_pos.mpr hb)
  unfold mix at *
  linarith

private theorem radial_pos {x : ℝ} (hx : x < 1) : 0 < radial (x : ℂ) := by
  rcases le_total x gap with h | h
  · simpa [radial, switch_zero h] using sub_pos.mpr hx
  · have hx0 := gap_pos.trans_le h
    have hl : logRadius (x : ℂ) < 0 := by
      rw [logRadius_eq (by exact h), Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact Real.log_neg hx0 hx
    have hs : switch x ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    simpa [mix, radial, add_comm] using mix_pos hs (sub_pos.mpr hx) (neg_pos.mpr hl)

private theorem radial_neg {x : ℝ} (hx : 1 < x) : radial (x : ℂ) < 0 := by
  have hf : 2*gap ≤ x := gap_small.trans hx.le
  have hr : gap ≤ x := by linarith [gap_pos]
  have hx0 : 0 ≤ x := by linarith
  simp [radial, switch_one hf, logRadius_eq (by exact hr : gap ≤ (x : ℂ).re),
    Real.norm_of_nonneg hx0, Real.log_pos hx]

/-- Rotate the physical transverse coordinates through a right angle so that
the first logarithmic coordinate increases in the positive angular direction. -/
def rotatedPeg (p : V) : ℂ × ℝ := (⟨p.fst.im, 1-p.fst.re⟩, p.snd)

def pegHomotopy (z : ℝ × V) : ℂ × ℝ := (1-z.1) • rotatedPeg z.2 + z.1 • pegVector z.2

theorem pegHomotopy_avoids {p : V} (hp : p ≠ peg) {t : ℝ} (ht : t ∈ Icc 0 1) :
    pegHomotopy (t,p) ≠ 0 := by
  intro he
  have a := congrArg (fun v : ℂ × ℝ ↦ v.1.re) he
  have b := congrArg (fun v : ℂ × ℝ ↦ v.1.im) he
  have c := congrArg (fun v : ℂ × ℝ ↦ v.2) he
  change ((1-t) • (rotatedPeg p).1 + t • (pegVector p).1).re = 0 at a
  change ((1-t) • (rotatedPeg p).1 + t • (pegVector p).1).im = 0 at b
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at a
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at b
  change mix t p.fst.im (correction p.fst) = 0 at a
  change mix t (1-p.fst.re) (radial p.fst) = 0 at b
  change mix t p.snd (switch p.fst.re * p.snd + (1-switch p.fst.re)) = 0 at c
  have him : p.fst.im = 0 := by
    rcases lt_trichotomy p.fst.im 0 with hn | h0 | hn
    · exact ((mix_neg ht hn (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos hn (forward_pos _)))).ne a).elim
    · exact h0
    · exact ((mix_pos ht hn (Real.arctan_pos.mpr (div_pos hn (forward_pos _)))).ne' a).elim
  have hz : p.fst = (p.fst.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hre : p.fst.re = 1 := by
    rw [hz] at b
    rcases lt_trichotomy p.fst.re 1 with hn | h0 | hn
    · exact ((mix_pos ht (sub_pos.mpr hn) (radial_pos hn)).ne' b).elim
    · exact h0
    · exact ((mix_neg ht (sub_neg.mpr hn) (radial_neg hn)).ne b).elim
  have hh : p.snd = 0 := by
    rw [hre, switch_one gap_small] at c
    simp [mix] at c
    linarith
  apply hp
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).injective
    (Prod.ext (hz.trans (by rw [hre]; norm_num [peg])) hh)

theorem pegVector_ne_zero {p : V} (hp : p ≠ peg) : pegVector p ≠ 0 := by
  simpa [pegHomotopy] using pegHomotopy_avoids hp (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)

theorem peg_height_one {p : V} (h : p.snd = 1) : (pegVector p).2 = 1 := by
  simp [pegVector, h]

/-- Wherever the peg meridian can meet the lower hemisphere, the axial
meridian is locally constant on the entire physical page. -/
theorem axial_locally_constant {p : V} (h : (pegVector p).2 ≤ 0) :
    axial =ᶠ[𝓝 p.fst] fun _ ↦ 1 := by
  have hx : gap < p.fst.re := by
    by_contra! hh
    have hy : (pegVector p).2 = 1 := by simp [pegVector, switch_zero hh]
    linarith
  filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hx] with z hz
  exact axial_constant (le_of_lt hz)

theorem project_period (q : ℂ) (h : ℝ) :
    project (((2*Real.pi : ℝ) : ℂ)+q,h) = project (q,h) := by
  simp [project, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

theorem pegVector_left {w : ℂ} (h : ‖left w‖ ≤ 1) : pegVector (surface w) = leaf (left w) := by
  rw [surface, cover_left h]
  exact peg_patch (horiz_le _) _

theorem pegVector_right {w : ℂ} (h : ‖right w‖ ≤ 1) : pegVector (surface w) = leaf (right w) := by
  rw [norm_right] at h
  rw [surface, cover_right h, project_period]
  exact peg_patch (horiz_le _) _

theorem correction_left {w : ℂ} (h : ‖left w‖ ≤ 1) : correction (surface w).fst = (horiz (left w)).re := by
  rw [surface, cover_left h]
  exact correction_patch (horiz_le _)

theorem correction_right {w : ℂ} (h : ‖right w‖ ≤ 1) : correction (surface w).fst = (horiz (right w)).re := by
  rw [norm_right] at h
  rw [surface, cover_right h, project_period]
  exact correction_patch (horiz_le _)

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
