-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/TunnelAxes.lean.
-- Adapted from: here:o050
-- Adapted from o003/x0015, TorusMeridians.lean, through o003/x0008 facff25.
import Submission.Lib.MeridianLinks.PlaneMeridians
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two tunnel coordinates on the type-I page and a square capping
their commutator. The page trace stays in the union of the coordinate axes.
The square meets the product of the two negative real rays once. -/

open Set Metric
open scoped ContDiff Topology
namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelAxes
open Submission.Lib.MeridianLinks.PlaneMeridians
open Submission.Obl.Surgery__stationaryMeridianMoment.Area
noncomputable section

abbrev NZ := {z : ℂ // z ≠ 0}
abbrev Torus := NZ × NZ
def base : NZ := ⟨1,one_ne_zero⟩
abbrev Axes := {z : Torus // z.1 = base ∨ z.2 = base}

private def cut (z : ℂ) := Real.smoothTransition (4*z.re-1)

def coordinate (z : ℂ) : ℂ := 1 - (cut z : ℂ) * z

private theorem smooth_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)

theorem coordinate_smooth : ContDiff ℝ ∞ coordinate :=
  contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp smooth_cut).mul contDiff_id)

theorem coordinate_left {z : ℂ} (hz : z.re ≤ 0) : coordinate z = 1 := by
  simp [coordinate,cut,Real.smoothTransition.zero_of_nonpos (show 4*z.re-1 ≤ 0 by linarith)]

theorem coordinate_flat {z : ℂ} (h : z.re ≤ 1/4) : coordinate z = 1 := by
  simp [coordinate,cut,Real.smoothTransition.zero_of_nonpos (by linarith : 4*z.re-1 ≤ 0)]

theorem coordinate_right {z : ℂ} (hz : 1 ≤ 2*z.re) : coordinate z = 1-z := by
  simp [coordinate,cut,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*z.re-1)]

theorem coordinate_small_positive {z : ℂ} (hz : 2*z.re < 1) : 0 < (coordinate z).re := by
  have h₀ := Real.smoothTransition.nonneg (4*z.re-1)
  have h₁ := Real.smoothTransition.le_one (4*z.re-1)
  change 0 ≤ cut z at h₀
  change cut z ≤ 1 at h₁
  simp only [coordinate,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith [mul_nonneg h₀ (show 0 ≤ 1/2-z.re by linarith)]

theorem coordinate_ne {z : ℂ} (hz : z ≠ 1) : coordinate z ≠ 0 := by
  rcases le_or_gt 1 (2*z.re) with h | h
  · rw [coordinate_right h]; exact sub_ne_zero.mpr hz.symm
  · exact fun he ↦ (coordinate_small_positive h).ne' (congrArg Complex.re he)

/-- A deformed physical meridian. Its zero remains at the drilled core. -/
def deform (t : ℝ) (z : ℂ) : ℂ := 1-((1-t+t*cut z : ℝ) : ℂ)*z

theorem deform_smooth : ContDiff ℝ ∞ deform.uncurry := by
  unfold deform Function.uncurry
  exact contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_fst).add
    (contDiff_fst.mul (smooth_cut.comp contDiff_snd)))).mul contDiff_snd)

theorem deform_ne {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℂ} (hz : z ≠ 1) : deform t z ≠ 0 := by
  rcases le_or_gt 1 (2*z.re) with h | h
  · have hc : cut z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simpa [deform,hc] using sub_ne_zero.mpr hz.symm
  · have a : 0 ≤ cut z := Real.smoothTransition.nonneg _
    have b : cut z ≤ 1 := Real.smoothTransition.le_one _
    have lo : 0 ≤ 1-t+t*cut z := add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 a)
    have hi : 1-t+t*cut z ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left b ht.1]
    have hp : 0 < (deform t z).re := by
      simp only [deform,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith [mul_nonneg lo (show 0 ≤ 1/2 - z.re by linarith)]
    exact fun he ↦ hp.ne' (congrArg Complex.re he)

@[simp] theorem deform_zero (z : ℂ) : deform 0 z = 1-z := by simp [deform]
@[simp] theorem deform_one (z : ℂ) : deform 1 z = coordinate z := by simp [deform,coordinate]

/-- The coordinates associated with the two omitted points, separated at
the imaginary axis. -/
def project : C(Base,Axes) where
  toFun z := ⟨(⟨coordinate z.val,coordinate_ne z.prop.1⟩,
    ⟨coordinate (-z.val),coordinate_ne (fun h ↦ z.prop.2 (neg_eq_iff_eq_neg.mp h))⟩),by
      rcases le_total z.val.re 0 with h | h
      · exact Or.inl (Subtype.ext (coordinate_left h))
      · exact Or.inr (Subtype.ext (coordinate_left (by simpa using h)))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((coordinate_smooth.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      ((coordinate_smooth.continuous.comp continuous_subtype_val.neg).subtype_mk _))

private def θ (t : ℝ) : ℂ :=
  (1 - 2*t) * (Real.pi : ℂ) / 2 + ((t*(1-t) : ℝ) : ℂ) * Complex.I

private def c (t : ℝ) := Complex.cos (θ t)
private def a (t : ℝ) := (1-2*t)*Real.pi/2
private def b (t : ℝ) := t*(1-t)

private theorem parts (t : ℝ) : (c t).re = Real.cos (a t)*Real.cosh (b t) ∧
    (c t).im = -(Real.sin (a t)*Real.sinh (b t)) := by
  have ha : (θ t).re = a t := by simp [θ,a,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re]
  have hb : (θ t).im = b t := by simp [θ,b,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_im]
  unfold c
  rw [Complex.cos_eq,ha,hb]
  simp [← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh,
    Complex.mul_re,Complex.mul_im]

private theorem c_nonneg (t : unitInterval) : 0 ≤ (c t).re := by
  rw [(parts _).1]
  apply mul_nonneg _ (Real.cosh_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> dsimp [a] <;> nlinarith [mul_nonneg t.prop.1 Real.pi_pos.le,
    mul_nonneg (sub_nonneg.mpr t.prop.2) Real.pi_pos.le]

theorem right_meridian (t : unitInterval) : (meridian false t).val = c t := rfl
theorem left_meridian (t : unitInterval) : (meridian true t).val = -c t :=
  Complex.cos_pi_sub _

def curve (t : ℝ) := coordinate (c t)

private theorem c_smooth : ContDiff ℝ ∞ c := by
  apply (Complex.contDiff_cos.restrict_scalars ℝ).comp
  have hR : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact (((contDiff_const.sub (contDiff_const.mul hR)).mul contDiff_const).div_const _).add
    ((hR.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))).mul contDiff_const)

theorem curve_smooth : ContDiff ℝ ∞ curve := coordinate_smooth.comp c_smooth

def loop (t : unitInterval) : NZ := (project (meridian false t)).val.1

theorem loop_val (t : unitInterval) : (loop t).val = curve t := rfl

theorem loop_cont : Continuous loop :=
  continuous_fst.comp (continuous_subtype_val.comp (project.continuous.comp (meridian false).continuous))

theorem loop_zero : loop 0 = base := by
  unfold loop; rw [(meridian false).source]
  exact Subtype.ext (coordinate_left (by rfl))
theorem loop_one : loop 1 = base := by
  unfold loop; rw [(meridian false).target]
  exact Subtype.ext (coordinate_left (by rfl))

theorem right_edge (t : unitInterval) : (project (meridian false t)).val = (loop t,base) :=
  Prod.ext rfl (Subtype.ext (coordinate_left (by simpa [right_meridian] using c_nonneg t)))

theorem left_edge (t : unitInterval) : (project (meridian true t)).val = (base,loop t) := by
  apply Prod.ext
  · apply Subtype.ext
    change coordinate (meridian true t).val = 1
    rw [left_meridian]; exact coordinate_left (by simpa using c_nonneg t)
  · apply Subtype.ext
    change coordinate (-(meridian true t).val) = coordinate (meridian false t).val
    rw [left_meridian,right_meridian,neg_neg]

/-- Square cap. Its four sides give the two tunnel coordinates in commutator order. -/
def square : C(unitInterval × unitInterval,Torus) := ⟨fun z ↦ (loop z.1,loop z.2),
  (loop_cont.comp continuous_fst).prodMk (loop_cont.comp continuous_snd)⟩

private def run : Path (0:unitInterval) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
def perimeter : Path ((0,0):unitInterval × unitInterval) (0,0) :=
  (((run.prod (Path.refl 0)).trans ((Path.refl 1).prod run))).trans
    ((((Path.refl 0).prod run).trans (run.prod (Path.refl 1))).symm)

theorem perimeter_coords (t : unitInterval) :
    (((perimeter t).1:ℝ),((perimeter t).2:ℝ)) =
      if (t:ℝ) ≤ 1/4 then (4*(t:ℝ),0) else if (t:ℝ) ≤ 1/2 then (1,4*(t:ℝ)-1)
      else if 3/4 ≤ (t:ℝ) then (0,4-4*(t:ℝ)) else (3-4*(t:ℝ),1) := by
  unfold perimeter
  rw [Path.trans_apply]
  rcases le_or_gt (t:ℝ) (1/2) with h | h
  · rw [dite_eq_left h,Path.trans_apply]
    by_cases h' : (t:ℝ) ≤ 1/4
    · rw [dite_eq_left (show 2*(t:ℝ) ≤ 1/2 by linarith),ite_eq_left h']
      change (2*(2*(t:ℝ)),(0:ℝ)) = _
      congr 1; ring
    · rw [dite_eq_right (show ¬ 2*(t:ℝ) ≤ 1/2 by linarith),ite_eq_right h',ite_eq_left h]
      change ((1:ℝ),2*(2*(t:ℝ))-1) = _
      congr 1; ring
  · rw [dite_eq_right h.not_ge,Path.symm_apply,Function.comp_apply,
      ite_eq_right (show ¬ (t:ℝ) ≤ 1/4 by linarith),ite_eq_right h.not_ge]
    generalize hu : unitInterval.symm _ = u
    have hval := congrArg (fun v : unitInterval ↦ (v:ℝ)) hu
    change 1-(2*(t:ℝ)-1) = (u:ℝ) at hval
    rw [Path.trans_apply]
    by_cases h' : 3/4 ≤ (t:ℝ)
    · rw [dite_eq_left (show (u:ℝ) ≤ 1/2 by linarith),ite_eq_left h']
      change ((0:ℝ),2*(u:ℝ)) = _
      congr 1; linarith
    · rw [dite_eq_right (show ¬ (u:ℝ) ≤ 1/2 by linarith),ite_eq_right h']
      change (2*(u:ℝ)-1,(1:ℝ)) = _
      congr 1; linarith


def boundary : Path (project origin) (project origin) := commutator.map project.continuous

private theorem trace_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Z} {g : Y → Z} {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
    {a : Path x₀ x₁} {b : Path x₁ x₂} {a' : Path y₀ y₁} {b' : Path y₁ y₂}
    (ha : ∀ t, f (a t) = g (a' t)) (hb : ∀ t, f (b t) = g (b' t)) (t : unitInterval) :
    f (a.trans b t) = g (a'.trans b' t) := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · apply ha
  · apply hb

/-- The torus coordinates of the commutator agree with the oriented boundary of the
square at every parameter, including the corners. -/
theorem boundary_square (t : unitInterval) : (boundary t).val = square (perimeter t) := by
  change (project _).val = square _
  apply trace_trans (f := fun z ↦ (project z).val) (g := square)
    (a := (meridian false).trans (meridian true))
    (b := ((meridian true).trans (meridian false)).symm)
    (a' := (run.prod (Path.refl 0)).trans ((Path.refl 1).prod run))
    (b' := (((Path.refl 0).prod run).trans (run.prod (Path.refl 1))).symm)
  · refine trace_trans (f := fun z ↦ (project z).val) (g := square)
      (a := meridian false) (b := meridian true) (a' := run.prod (Path.refl 0))
      (b' := (Path.refl 1).prod run) ?_ ?_
    · intro u; change _ = (loop u,loop 0); rw [loop_zero]; exact right_edge u
    · intro u; change _ = (loop 1,loop u); rw [loop_one]; exact left_edge u
  · intro u
    rw [Path.symm_apply,Path.symm_apply]
    refine trace_trans (f := fun z ↦ (project z).val) (g := square)
      (a := meridian true) (b := meridian false) (a' := (Path.refl 0).prod run)
      (b' := run.prod (Path.refl 1)) ?_ ?_ (unitInterval.symm u)
    · intro v; change _ = (loop 0,loop v); rw [loop_zero]; exact left_edge v
    · intro v; change _ = (loop v,loop 1); rw [loop_one]; exact right_edge v

def middle : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

private theorem re_middle : (c (1/2)).re = Real.cosh (1/4) := by
  rw [(parts _).1]; norm_num [a,b]
private theorem im_middle : (c (1/2)).im = 0 := by
  rw [(parts _).2]; norm_num [a]

private theorem middle_large : 1 < (c (1/2)).re := by
  rw [re_middle]; exact Real.one_lt_cosh.mpr (by norm_num)

private theorem imag_ne {t : unitInterval} (ht₀ : 0 < (t:ℝ)) (ht₁ : (t:ℝ) < 1)
    (h : (t:ℝ) ≠ 1/2) : (c t).im ≠ 0 := by
  have hb : 0 < b t := mul_pos ht₀ (sub_pos.mpr ht₁)
  have hsin : Real.sin (a t) ≠ 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne' <;> dsimp [a] <;>
        nlinarith [mul_pos (show 0 < 1/2-(t:ℝ) by linarith) Real.pi_pos,mul_pos ht₀ Real.pi_pos,Real.pi_pos]
    · apply (Real.sin_neg_of_neg_of_neg_pi_lt _ _).ne <;> dsimp [a] <;>
        nlinarith [mul_pos (show 0 < (t:ℝ)-1/2 by linarith) Real.pi_pos,
          mul_pos (sub_pos.mpr ht₁) Real.pi_pos,Real.pi_pos]
  rw [(parts _).2]
  exact neg_ne_zero.mpr (mul_ne_zero hsin (Real.sinh_pos_iff.mpr hb).ne')

theorem negative_ray_iff (t : unitInterval) : (loop t).val ∉ Complex.slitPlane ↔ t = middle := by
  constructor
  · intro h
    by_contra hn
    have h₀ : t ≠ 0 := fun e ↦ h (by rw [e,loop_zero]; exact Complex.one_mem_slitPlane)
    have h₁ : t ≠ 1 := fun e ↦ h (by rw [e,loop_one]; exact Complex.one_mem_slitPlane)
    have him := imag_ne (lt_of_le_of_ne t.prop.1 (fun e ↦ h₀ (Subtype.ext e.symm)))
      (lt_of_le_of_ne t.prop.2 (fun e ↦ h₁ (Subtype.ext e))) (fun e ↦ hn (Subtype.ext e))
    apply h
    change coordinate (c t) ∈ Complex.slitPlane
    rcases le_or_gt 1 (2*(c t).re) with h | h
    · rw [coordinate_right h]; right; simpa using him
    · exact Or.inl (coordinate_small_positive h)
  · rintro rfl
    change coordinate (c (1/2)) ∉ Complex.slitPlane
    rw [coordinate_right (by linarith [middle_large])]
    rintro (h | h)
    · change 0 < 1-(c (1/2)).re at h; linarith [middle_large]
    · apply h; rw [Complex.sub_im,Complex.one_im,im_middle,sub_zero]

/-- Sign of the imaginary coordinate on each half of the meridian. -/
theorem loop_im (t : unitInterval) :
    ((t:ℝ) ≤ 1/2 → 0 ≤ (loop t).val.im) ∧ (1/2 ≤ (t:ℝ) → (loop t).val.im ≤ 0) := by
  have hb : 0 ≤ Real.sinh (b t) := Real.sinh_nonneg_iff.mpr
    (mul_nonneg t.prop.1 (sub_nonneg.mpr t.prop.2))
  have hk : 0 ≤ cut (c t) := Real.smoothTransition.nonneg _
  have ha₀ : -(Real.pi/2) ≤ a t := by
    dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr t.prop.2) Real.pi_pos.le]
  have ha₁ : a t ≤ Real.pi/2 := by
    dsimp [a]; nlinarith [mul_nonneg t.prop.1 Real.pi_pos.le]
  have hi : (loop t).val.im = cut (c t) * (Real.sin (a t) * Real.sinh (b t)) := by
    rw [loop_val]; unfold curve coordinate
    simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,(parts t).2]; ring
  rw [hi]
  constructor
  · intro ht
    apply mul_nonneg hk (mul_nonneg _ hb)
    apply Real.sin_nonneg_of_nonneg_of_le_pi _ (by linarith [Real.pi_pos])
    dsimp [a]; nlinarith [mul_nonneg (show 0 ≤ 1/2-(t:ℝ) by linarith) Real.pi_pos.le]
  · intro ht
    apply mul_nonpos_of_nonneg_of_nonpos hk (mul_nonpos_of_nonpos_of_nonneg _ hb)
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le _ (by linarith [Real.pi_pos])
    dsimp [a]; nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)-1/2 by linarith) Real.pi_pos.le]

theorem loop_middle_arg : (loop middle).val.arg = Real.pi := by
  apply Complex.arg_eq_pi_iff.mpr
  change (coordinate (c (1/2))).re < 0 ∧ (coordinate (c (1/2))).im = 0
  rw [coordinate_right (by linarith [middle_large])]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,im_middle,sub_zero,and_true]
  linarith [middle_large]

/-- There is just one intersection in the square; its boundary and every
point of the projected comparison homotopy avoid the two negative rays. -/
theorem square_ray_iff (z : unitInterval × unitInterval) :
    ((square z).1.val ∉ Complex.slitPlane ∧ (square z).2.val ∉ Complex.slitPlane) ↔
      z = (middle,middle) := by
  rw [show (square z).1 = loop z.1 from rfl,show (square z).2 = loop z.2 from rfl,
    negative_ray_iff,negative_ray_iff,Prod.ext_iff]

theorem axes_avoid (z : Axes) : z.val.1.val ∈ Complex.slitPlane ∨ z.val.2.val ∈ Complex.slitPlane := by
  rcases z.prop with h | h
  · left; rw [h]; exact Complex.one_mem_slitPlane
  · right; rw [h]; exact Complex.one_mem_slitPlane


end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelAxes
