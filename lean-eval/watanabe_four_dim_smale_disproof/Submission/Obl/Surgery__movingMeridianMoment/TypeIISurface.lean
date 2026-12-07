-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIISurface.lean, in this LOT tree.
-- Adapted from o005/x0068, commit 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIISurface.lean.
-- Public meridian coordinates adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIISurface.lean.
import Submission.Obl.Surgery__movingMeridianMoment.BallTransport
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The sphere of centers for the type-II vertex

In the logarithmic cover of the complement of the axial tunnel, the other
stationary ball has a lift at each integral multiple of 2π. The moving ball
sweeps two oppositely oriented spheres around consecutive lifts. The surface
is smooth and constant outside a bounded part of the parameter plane.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIISurface

open Set Metric Filter Topology
open scoped ContDiff unitInterval ComplexConjugate

noncomputable section

abbrev V := WithLp 2 (ℂ × ℝ)
def bump : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
private def wide : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩

private theorem bump_zero : bump 0 = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by norm_num [bump]))

def denom (z : ℂ) := ‖z‖^2 + (bump z)^2

theorem denom_pos (z : ℂ) : 0 < denom z := by
  by_cases hz : z = 0
  · subst z; simp [denom,bump_zero]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hz)) (sq_nonneg _)

def scale (z : ℂ) := 2 * bump z / denom z
def horiz (z : ℂ) := scale z • z
def height (z : ℂ) := (‖z‖^2 - (bump z)^2) / denom z

private theorem smooth_denom : ContDiff ℝ ∞ denom := (contDiff_norm_sq ℝ).add (bump.contDiff.pow 2)
private theorem smooth_scale : ContDiff ℝ ∞ scale :=
  (contDiff_const.mul bump.contDiff).div smooth_denom (fun z ↦ (denom_pos z).ne')
theorem smooth_horiz : ContDiff ℝ ∞ horiz := smooth_scale.smul contDiff_id
theorem smooth_height : ContDiff ℝ ∞ height :=
  ((contDiff_norm_sq ℝ).sub (bump.contDiff.pow 2)).div smooth_denom (fun z ↦ (denom_pos z).ne')

theorem on_sphere (z : ℂ) : ‖horiz z‖^2 + height z^2 = 1 := by
  have hd := (denom_pos z).ne'
  rw [horiz,norm_smul,Real.norm_eq_abs, mul_pow, sq_abs]
  unfold height scale
  field_simp [hd]
  unfold denom
  ring

theorem horiz_le (z : ℂ) : ‖horiz z‖ ≤ 1 := by
  nlinarith [on_sphere z, sq_nonneg (height z), norm_nonneg (horiz z)]

theorem north {z : ℂ} (hz : 1 ≤ ‖z‖) : horiz z = 0 ∧ height z = 1 := by
  have hb : bump z = 0 := bump.zero_of_le_dist (by rwa [dist_zero_right])
  have hd := (denom_pos z).ne'
  constructor
  · simp [horiz,scale,hb]
  · apply (div_eq_iff hd).mpr
    simp [denom,hb]

private theorem south : horiz 0 = 0 ∧ height 0 = -1 := by simp [horiz,height,denom,bump_zero]

private theorem zero_of_south {z : ℂ} (hh : horiz z = 0) (hv : height z < 0) : z = 0 := by
  rcases smul_eq_zero.mp hh with h | h
  · have hb : bump z = 0 := by
      rcases (div_eq_zero_iff.mp h) with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      · exact ((denom_pos z).ne' h).elim
    have hnon : 0 ≤ height z := by
      unfold height
      apply div_nonneg _ (denom_pos z).le
      simp [hb]
    exact (hv.not_ge hnon).elim
  · exact h

def left (w : ℂ) := w+3
def right (w : ℂ) := -conj (w-3)
private def offset (w : ℂ) := (2*Real.pi)*wide (w-3)

/-- Coordinates in the logarithmic cover. The deck translation is a real
shift by 2π in the first (complex) coordinate. -/
def cover (w : ℂ) : ℂ × ℝ :=
  ((offset w : ℂ) + horiz (left w) + horiz (right w), height (left w) + height (right w)-1)

theorem smooth_left : ContDiff ℝ ∞ left := contDiff_id.add contDiff_const
theorem smooth_right : ContDiff ℝ ∞ right :=
  (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).neg

theorem smooth_cover : ContDiff ℝ ∞ cover := by
  have ho : ContDiff ℝ ∞ offset := contDiff_const.mul (wide.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (((Complex.ofRealCLM.contDiff.comp ho).add (smooth_horiz.comp smooth_left)).add
    (smooth_horiz.comp smooth_right)).prodMk (((smooth_height.comp smooth_left).add
    (smooth_height.comp smooth_right)).sub contDiff_const)

theorem separation (w : ℂ) : 6 ≤ ‖left w‖ + ‖w-3‖ := by
  have h := norm_sub_le (left w) (w-3)
  rw [show left w-(w-3) = 6 by unfold left; ring] at h
  simpa using h

theorem norm_right (w : ℂ) : ‖right w‖ = ‖w-3‖ := by simp only [right,norm_neg,Complex.norm_conj]

theorem cover_left {w : ℂ} (hw : ‖left w‖ ≤ 1) : cover w = (horiz (left w),height (left w)) := by
  have h := separation w
  have hn := north (z := right w) (by rw [norm_right]; linarith)
  have ho : wide (w-3) = 0 := wide.zero_of_le_dist (by rw [dist_zero_right]; change 2 ≤ _; linarith)
  simp [cover,offset,ho,hn]

theorem cover_right {w : ℂ} (hw : ‖w-3‖ ≤ 1) :
    cover w = (((2*Real.pi : ℝ) : ℂ)+horiz (right w),height (right w)) := by
  have hn := north (z := left w) (by linarith [separation w])
  have ho : wide (w-3) = 1 := wide.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw)
  simp [cover,offset,ho,hn,add_comm 1 (height (right w))]

theorem cover_else {w : ℂ} (hl : 1 ≤ ‖left w‖) (hr : 1 ≤ ‖w-3‖) : cover w = ((offset w : ℂ),1) := by
  have hn := north (z := right w) (by rwa [norm_right])
  simp [cover,north hl,hn]

theorem cover_exterior {w : ℂ} (hw : 6 ≤ ‖w‖) : cover w = (0,1) := by
  have hl : 1 ≤ ‖left w‖ := by
    have h := norm_sub_le (left w) 3
    rw [show left w - 3 = w by simp [left]] at h
    norm_num at h; linarith
  have hr : 2 ≤ ‖w-3‖ := by
    have h := norm_add_le (w-3) 3
    rw [sub_add_cancel] at h
    norm_num at h; linarith
  have ho : wide (w-3) = 0 := wide.zero_of_le_dist (by rwa [dist_zero_right])
  simp [cover_else hl (by linarith : 1 ≤ ‖w-3‖),offset,ho]

private theorem near_zero_exp {z : ℂ} (hz : ‖z‖ ≤ 1) (he : Complex.exp (z*Complex.I) = 1) : z = 0 := by
  have hi := Complex.abs_re_le_norm z
  have pi := Real.pi_gt_three
  have ha : -Real.pi < (z*Complex.I).im := by simp; linarith [(abs_le.mp (hi.trans hz)).1]
  have hb : (z*Complex.I).im ≤ Real.pi := by simp; linarith [(abs_le.mp (hi.trans hz)).2]
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (y := 0) ha hb (by simp; positivity)
    (by simp; positivity) (by simpa using he)
  exact (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero

/-- Covering projection from logarithmic angular coordinates to physical
three-space, missing the whole axial line. -/
def project (q : ℂ × ℝ) : V := WithLp.toLp 2 (Complex.exp (q.1*Complex.I),q.2)

theorem smooth_project : ContDiff ℝ ∞ project :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp
    ((Complex.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)

def surface (w : ℂ) : V := project (cover w)
def mark : V := WithLp.toLp 2 (1,1)
def peg : V := WithLp.toLp 2 (1,0)

theorem smooth_surface : ContDiff ℝ ∞ surface := smooth_project.comp smooth_cover

theorem surface_exterior {w : ℂ} (h : 6 ≤ ‖w‖) : surface w = mark := by
  simp [surface,cover_exterior h,project,mark]

theorem misses_axis (w : ℂ) : (surface w).fst ≠ 0 := Complex.exp_ne_zero _

private theorem away (v : ℂ) : project (horiz v,height v) ≠ peg := by
  intro h
  have hh := congrArg (fun x : V ↦ x.snd) h
  have he := congrArg (fun x : V ↦ x.fst) h
  change height v = 0 at hh
  have hz := near_zero_exp (horiz_le v) he
  have hs := on_sphere v
  rw [hz, hh] at hs; norm_num at hs

theorem misses_peg (w : ℂ) : surface w ≠ peg := by
  unfold surface
  by_cases hl : ‖left w‖ ≤ 1
  · rw [cover_left hl]; exact away _
  by_cases hr : ‖w-3‖ ≤ 1
  · rw [cover_right hr]
    have hp : project (((2*Real.pi:ℝ):ℂ)+horiz (right w),height (right w)) =
        project (horiz (right w),height (right w)) := by
      unfold project
      simp [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]
    rw [hp]; exact away _
  · rw [cover_else (le_of_not_ge hl) (le_of_not_ge hr)]
    intro h
    have hs := congrArg (fun x : V ↦ x.snd) h
    exact one_ne_zero hs

/-- A downward ray through the first lift of the stationary ball meets
the surface of centers precisely at the center of its left parameter disk. -/
theorem first_ray (w : ℂ) : (cover w).1 = 0 ∧ (cover w).2 < 0 ↔ w = -3 := by
  constructor
  · rintro ⟨hh,hv⟩
    by_cases hl : ‖left w‖ ≤ 1
    · rw [cover_left hl] at hh hv
      have hx := zero_of_south hh hv
      exact eq_neg_of_add_eq_zero_left hx
    by_cases hr : ‖w-3‖ ≤ 1
    · rw [cover_right hr] at hh
      have e : horiz (right w) = -((2*Real.pi:ℝ):ℂ) := eq_neg_of_add_eq_zero_right hh
      have h := horiz_le (right w)
      rw [e,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
      linarith [Real.pi_gt_three]
    · rw [cover_else (le_of_not_ge hl) (le_of_not_ge hr)] at hv
      exact (not_lt_of_ge zero_le_one hv).elim
  · rintro rfl
    rw [cover_left (by simp [left] : ‖left (-3)‖ ≤ 1)]
    simp [left,south.1,south.2]

/-- The next lift detects the other parameter disk. -/
theorem second_ray (w : ℂ) : (cover w).1 = ((2*Real.pi : ℝ) : ℂ) ∧ (cover w).2 < 0 ↔ w = 3 := by
  constructor
  · rintro ⟨hh,hv⟩
    by_cases hl : ‖left w‖ ≤ 1
    · rw [cover_left hl] at hh
      have h := horiz_le (left w)
      change horiz (left w) = _ at hh
      rw [hh,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
      linarith [Real.pi_gt_three]
    by_cases hr : ‖w-3‖ ≤ 1
    · rw [cover_right hr] at hh hv
      have he : horiz (right w) = 0 := by
        change ((2*Real.pi:ℝ):ℂ) + horiz (right w) = _ at hh
        exact add_left_cancel (hh.trans (add_zero _).symm)
      have h := zero_of_south he hv
      have hz : conj (w-3) = 0 := neg_eq_zero.mp h
      exact sub_eq_zero.mp ((map_eq_zero_iff _ (RingHom.injective _)).mp hz)
    · rw [cover_else (le_of_not_ge hl) (le_of_not_ge hr)] at hv
      exact (not_lt_of_ge zero_le_one hv).elim
  · rintro rfl
    rw [cover_right (by norm_num : ‖(3:ℂ)-3‖ ≤ 1)]
    simp [right,south.1,south.2]

private theorem horizontal_derivative : HasFDerivAt horiz ((2:ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h := (smooth_scale.differentiable (by simp) 0).hasFDerivAt.smul
    (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ))
  convert h using 1
  · funext v; rfl
  · ext v; simp [scale,denom,bump_zero]

def projected (w : ℂ) := (cover w).1

theorem derivative_left : fderiv ℝ projected (-3) = (2:ℝ) • ContinuousLinearMap.id ℝ ℂ := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) (-3:ℂ)).add_const (3:ℂ)
  have hz : HasFDerivAt horiz ((2:ℝ) • ContinuousLinearMap.id ℝ ℂ) (left (-3)) := by
    simpa [left] using horizontal_derivative
  have H := hz.comp (-3) he
  have hnear : projected =ᶠ[nhds (-3 : ℂ)] (horiz ∘ left) := by
    filter_upwards [((smooth_left.continuous.norm.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show ‖left (-3)‖ < 1 by norm_num [left]))] with w hw
    exact congrArg Prod.fst (cover_left (le_of_lt hw))
  rw [hnear.fderiv_eq]
  simpa using H.fderiv

theorem derivative_right : fderiv ℝ projected 3 = (2:ℝ) • (-Complex.conjCLE.toContinuousLinearMap) := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) (3:ℂ)).sub_const (3:ℂ)
  have he := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (3:ℂ) hs).neg
  have hz : HasFDerivAt horiz ((2:ℝ) • ContinuousLinearMap.id ℝ ℂ) (right 3) := by
    simpa [right] using horizontal_derivative
  have H := (hz.comp 3 he).const_add (((2*Real.pi:ℝ):ℂ))
  have hnear : projected =ᶠ[nhds (3:ℂ)] (fun w ↦ (((2*Real.pi:ℝ):ℂ)) + horiz (right w)) := by
    have hc : Continuous (fun z : ℂ ↦ ‖z-3‖) := (continuous_id.sub continuous_const).norm
    filter_upwards [(hc.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show ‖(3:ℂ)-3‖ < 1 by norm_num)] with w hw
    exact congrArg Prod.fst (cover_right (le_of_lt hw))
  rw [hnear.fderiv_eq]
  simpa using H.fderiv

/-- The two transverse ray intersections have opposite Jacobian signs in
the oriented real and imaginary coordinate basis of the parameter plane. -/
def rayJacobian (w : ℂ) : ℝ :=
  let D := fderiv ℝ (fun v ↦ (cover v).1) w
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re

theorem ray_signs : rayJacobian (-3) = 4 ∧ rayJacobian 3 = -4 := by
  unfold rayJacobian
  change (let D := fderiv ℝ projected (-3)
          (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re = 4) ∧
    (let D := fderiv ℝ projected 3
     (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re = -4)
  rw [derivative_left,derivative_right]
  norm_num [Complex.real_smul]

/-- The surface with its angular whisker removed. This change is available
after filling the axial tunnel. -/
def unshifted (w : ℂ) : V :=
  project (horiz (left w)+horiz (right w), height (left w)+height (right w)-1)

theorem smooth_unshifted : ContDiff ℝ ∞ unshifted :=
  smooth_project.comp (((smooth_horiz.comp smooth_left).add (smooth_horiz.comp smooth_right)).prodMk
    (((smooth_height.comp smooth_left).add (smooth_height.comp smooth_right)).sub contDiff_const))

private theorem unshifted_left {w : ℂ} (h : ‖left w‖ ≤ 1) : unshifted w = surface w := by
  have hn := north (z := right w) (by rw [norm_right]; linarith [separation w])
  simp [unshifted,surface,cover_left h,hn]

private theorem unshifted_right {w : ℂ} (h : ‖w-3‖ ≤ 1) : unshifted w = surface w := by
  have hn := north (z := left w) (by linarith [separation w])
  simp [unshifted,surface,cover_right h,hn,project,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]

private theorem unshifted_else {w : ℂ} (hl : 1 ≤ ‖left w‖) (hr : 1 ≤ ‖w-3‖) :
    unshifted w = mark := by
  have hn := north (z := right w) (by rwa [norm_right])
  simp [unshifted,north hl,hn,mark,project]

private theorem unshifted_exterior {w : ℂ} (hw : 6 ≤ ‖w‖) : unshifted w = mark := by
  apply unshifted_else
  · have h := norm_sub_le (left w) 3
    rw [show left w-3 = w by simp [left]] at h
    norm_num at h; linarith
  · have h := norm_add_le (w-3) 3
    rw [sub_add_cancel] at h
    norm_num at h; linarith

/-- First half of the contraction with the tunnel filled. Off the two
spherical patches the interpolated points stay at height one. -/
def eraseWhisker (z : ℝ × ℂ) : V := (1-z.1) • surface z.2 + z.1 • unshifted z.2

theorem smooth_eraseWhisker : ContDiff ℝ ∞ eraseWhisker :=
  ((contDiff_const.sub contDiff_fst).smul (smooth_surface.comp contDiff_snd)).add
    (contDiff_fst.smul (smooth_unshifted.comp contDiff_snd))

theorem eraseWhisker_avoids (u : ℝ) (w : ℂ) : eraseWhisker (u,w) ≠ peg := by
  by_cases h : unshifted w = surface w
  · simpa [eraseWhisker,h,← add_smul] using misses_peg w
  · have hl := lt_of_not_ge (mt unshifted_left h)
    have hr := lt_of_not_ge (mt unshifted_right h)
    intro e
    have eq := congrArg (fun x : V ↦ x.snd) e
    change (1-u)*(cover w).2 + u * (unshifted w).snd = 0 at eq
    rw [cover_else hl.le hr.le,unshifted_else hl.le hr.le] at eq
    change (1-u)*1 + u*1 = 0 at eq
    linarith

theorem unshifted_avoids (w : ℂ) : unshifted w ≠ peg := by
  simpa [eraseWhisker] using eraseWhisker_avoids 1 w

private def reflect (w : ℂ) := -conj w

private theorem reflect_left (w : ℂ) : left (reflect w) = right w := by
  norm_num [left,right,reflect,map_sub,map_ofNat]
  ring

private theorem reflect_right (w : ℂ) : right (reflect w) = left w := by
  norm_num [left,right,reflect,map_sub,map_ofNat]
  ring

private theorem unshifted_reflect (w : ℂ) : unshifted (reflect w) = unshifted w := by
  simp only [unshifted,reflect_left,reflect_right]; congr 2 <;> abel

private theorem unshifted_middle {w : ℂ} (hw : |w.re| ≤ 1) : unshifted w = mark := by
  have hl := Complex.abs_re_le_norm (left w)
  have hr := Complex.abs_re_le_norm (w-3)
  change |(w+3).re| ≤ ‖left w‖ at hl
  simp only [Complex.add_re,Complex.sub_re,show (3:ℂ).re = (3:ℝ) by norm_num] at hl hr
  apply unshifted_else
  · linarith [le_abs_self (w.re+3),(abs_le.mp hw).1]
  · linarith [neg_le_abs (w.re-3),(abs_le.mp hw).2]

private def foldReal (x : ℝ) := (2*Real.smoothTransition ((x+1)/2)-1)*x
private def fold (w : ℂ) : ℂ := ⟨foldReal w.re,w.im⟩

private theorem fold_pos {x : ℝ} (hx : 1 ≤ x) : foldReal x = x := by
  norm_num [foldReal,Real.smoothTransition.one_of_one_le (show 1 ≤ (x+1)/2 by linarith)]

private theorem fold_neg {x : ℝ} (hx : x ≤ -1) : foldReal x = -x := by
  simp [foldReal,Real.smoothTransition.zero_of_nonpos (show (x+1)/2 ≤ 0 by linarith)]

private theorem fold_bound (x : ℝ) : |foldReal x| ≤ |x| := by
  rw [foldReal,abs_mul]
  have h : |2*Real.smoothTransition ((x+1)/2)-1| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.smoothTransition.nonneg ((x+1)/2)], by linarith [Real.smoothTransition.le_one ((x+1)/2)]⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg x)

private theorem fold_lower (x : ℝ) : -1 ≤ foldReal x := by
  by_cases hp : 1 ≤ x
  · rw [fold_pos hp]; linarith
  by_cases hn : x ≤ -1
  · rw [fold_neg hn]; linarith
  exact (abs_le.mp ((fold_bound x).trans (abs_le.mpr ⟨by linarith,by linarith⟩))).1

private theorem unshifted_fold (w : ℂ) : unshifted (fold w) = unshifted w := by
  by_cases hp : 1 ≤ w.re
  · have he : fold w = w := Complex.ext (fold_pos hp) rfl
    rw [he]
  by_cases hn : w.re ≤ -1
  · have he : fold w = reflect w := Complex.ext (by simpa [reflect,fold] using fold_neg hn) (by simp [reflect,fold])
    rw [he,unshifted_reflect]
  have hw : |w.re| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (unshifted_middle ((fold_bound _).trans hw)).trans (unshifted_middle hw).symm

private theorem smooth_fold : ContDiff ℝ ∞ fold := by
  have hf : ContDiff ℝ ∞ foldReal := by
    unfold foldReal
    exact ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const).mul contDiff_id
  have H := (Complex.ofRealCLM.contDiff.comp (hf.comp Complex.reCLM.contDiff)).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul (contDiff_const (c := Complex.I)))
  convert H using 1
  funext z
  apply Complex.ext <;> simp [fold]

/-- Slide the two reflected spherical patches together and off the parameter square. -/
def erasePair (p : ℝ × ℂ) : V := unshifted (fold p.2 + ((8*p.1 : ℝ):ℂ))

theorem smooth_erasePair : ContDiff ℝ ∞ erasePair :=
  smooth_unshifted.comp ((smooth_fold.comp contDiff_snd).add
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)))

theorem erasePair_avoids (u : ℝ) (w : ℂ) : erasePair (u,w) ≠ peg := unshifted_avoids _

theorem erasePair_start (w : ℂ) : erasePair (0,w) = unshifted w := by
  simp [erasePair,unshifted_fold]

theorem erasePair_end (w : ℂ) : erasePair (1,w) = mark := by
  apply unshifted_exterior
  have h := Complex.abs_re_le_norm (fold w+((8*(1:ℝ):ℝ):ℂ))
  have he : (fold w+((8*(1:ℝ):ℝ):ℂ)).re = foldReal w.re + 8 := by simp [fold]
  rw [he] at h
  linarith [fold_lower w.re,le_abs_self (foldReal w.re+8)]

/-- After filling the stationary ball the straight contraction in the cover
projects to a homotopy missing the axial tunnel throughout. -/
def erasePeg (p : ℝ × ℂ) : V := project ((1-p.1) • cover p.2 + p.1 • ((0,1) : ℂ × ℝ))

theorem smooth_erasePeg : ContDiff ℝ ∞ erasePeg := smooth_project.comp
  (((contDiff_const.sub contDiff_fst).smul (smooth_cover.comp contDiff_snd)).add
    (contDiff_fst.smul contDiff_const))

theorem erasePeg_avoids (u : ℝ) (w : ℂ) : (erasePeg (u,w)).fst ≠ 0 := Complex.exp_ne_zero _

theorem erasePeg_start (w : ℂ) : erasePeg (0,w) = surface w := by simp [erasePeg,surface]
theorem erasePeg_end (w : ℂ) : erasePeg (1,w) = mark := by simp [erasePeg,project,mark]

private theorem eraseWhisker_start (w : ℂ) : eraseWhisker (0,w) = surface w := by simp [eraseWhisker]
private theorem eraseWhisker_end (w : ℂ) : eraseWhisker (1,w) = unshifted w := by simp [eraseWhisker]

/-- The contraction after filling the tunnel, smooth across the junction
of the two stages. -/
def eraseTunnel (p : ℝ × ℂ) : V :=
  eraseWhisker (Real.smoothTransition (3*p.1),p.2) +
    (erasePair (Real.smoothTransition (3*p.1-2),p.2) - unshifted p.2)

theorem smooth_eraseTunnel : ContDiff ℝ ∞ eraseTunnel :=
  (smooth_eraseWhisker.comp ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).add
    ((smooth_erasePair.comp ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)).sub
        (smooth_unshifted.comp contDiff_snd))

theorem eraseTunnel_start (w : ℂ) : eraseTunnel (0,w) = surface w := by
  simp [eraseTunnel,eraseWhisker_start,erasePair_start,Real.smoothTransition.zero_of_nonpos (show -(2:ℝ) ≤ 0 by norm_num)]

theorem eraseTunnel_end (w : ℂ) : eraseTunnel (1,w) = mark := by
  rw [eraseTunnel, show 3 * (1:ℝ) = 3 by norm_num, show (3:ℝ)-2=1 by norm_num,
    Real.smoothTransition.one_of_one_le (show 1 ≤ (3:ℝ) by norm_num),
    Real.smoothTransition.one_of_one_le le_rfl,eraseWhisker_end,erasePair_end,add_sub_cancel]

theorem eraseTunnel_avoids (u : ℝ) (w : ℂ) : eraseTunnel (u,w) ≠ peg := by
  by_cases h : u ≤ 1/2
  · rw [eraseTunnel, Real.smoothTransition.zero_of_nonpos (show 3*u-2 ≤ 0 by linarith),
      erasePair_start,sub_self,add_zero]; exact eraseWhisker_avoids _ _
  · rw [eraseTunnel, Real.smoothTransition.one_of_one_le (show 1 ≤ 3*u by linarith),
      eraseWhisker_end,add_sub_cancel]; exact erasePair_avoids _ _

theorem erasePeg_border (u : ℝ) {w : ℂ} (h : 6 ≤ ‖w‖) : erasePeg (u,w) = mark := by
  simp [erasePeg,cover_exterior h,project,mark]

theorem eraseTunnel_border (u : ℝ) {w : ℂ} (h : 6 ≤ |w.re| ∨ 6 ≤ |w.im|) :
    eraseTunnel (u,w) = mark := by
  have hw : 6 ≤ ‖w‖ := h.elim (fun h ↦ h.trans (Complex.abs_re_le_norm w))
    (fun h ↦ h.trans (Complex.abs_im_le_norm w))
  let v := Real.smoothTransition (3*u-2)
  have hv := Real.smoothTransition.nonneg (3*u-2)
  have hbig : 6 ≤ ‖fold w + ((8*v:ℝ):ℂ)‖ := by
    rcases h with h | h
    · apply le_trans _ (Complex.abs_re_le_norm _)
      rw [Complex.add_re,Complex.ofReal_re]
      change 6 ≤ |foldReal w.re + 8*v|
      rcases le_abs.mp h with hp | hn
      · rw [fold_pos (by linarith)]
        linarith [le_abs_self (w.re+8*v)]
      · rw [fold_neg (by linarith)]
        linarith [le_abs_self (-w.re+8*v)]
    · apply le_trans _ (Complex.abs_im_le_norm _)
      simpa only [Complex.add_im,Complex.ofReal_im,add_zero,fold] using h
  have hpair : erasePair (v,w) = mark := unshifted_exterior hbig
  simpa [eraseTunnel,eraseWhisker,surface_exterior hw,unshifted_exterior hw,← add_smul] using hpair

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIISurface
