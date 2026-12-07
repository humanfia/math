-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/StaticRayCone.lean.
-- Adapted from: here:o050
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticTunnelRay

/-! # Inverse return on an open cone of transverse rays

A cap about the upward normal has all its truncated rays inside the
drilled room. Both compressed tunnel coordinates are constant along those
rays before applying the return. The projected inverse returns are based
homotopic inside the union of the two axes. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area
open Set Metric TypeIPush TypeIPush.Model
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped unitInterval ContDiff
noncomputable section

namespace TunnelAxes

theorem project_flat {z : Base} (hz : |z.val.re| ≤ 1/4) : project z = project origin := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change coordinate z.val = coordinate 0
    rw [coordinate_flat (le_trans (le_abs_self _) hz),coordinate_left (by norm_num : (0:ℂ).re ≤ 0)]
  · apply Subtype.ext
    change coordinate (-z.val) = coordinate (-(0:ℂ))
    rw [neg_zero,coordinate_flat (by simpa using (neg_le_abs z.val.re).trans hz),
      coordinate_left (by norm_num : (0:ℂ).re ≤ 0)]

end TunnelAxes

namespace StaticRayCone

def rise (w : ℂ) : V := WithLp.toLp 2 (w,(1:ℝ))
def direction (w : ℂ) : V := NormedSpace.normalize (rise w)

theorem rise_bound (w : ℂ) : 1 ≤ ‖rise w‖ := by
  simpa [rise] using WithLp.norm_snd_le ℂ (rise w)

theorem rise_ne (w : ℂ) : rise w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (rise_bound w))

theorem norm_direction (w : ℂ) : ‖direction w‖ = 1 := NormedSpace.norm_normalize (rise_ne w)

theorem direction_bound (w : ℂ) : ‖(direction w).fst‖ ≤ ‖w‖ := by
  change ‖‖rise w‖⁻¹ • w‖ ≤ ‖w‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (rise_bound w)) (norm_nonneg w)

theorem direction_cont : Continuous direction := by
  have hc : Continuous rise := (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp
    (continuous_id.prodMk continuous_const)
  exact (hc.norm.inv₀ (fun w ↦ norm_ne_zero_iff.mpr (rise_ne w))).smul hc

theorem direction_zero : direction 0 = axis 1 := by
  apply NormedSpace.normalize_eq_self_of_norm_eq_one
  change ‖axis 1‖ = 1
  simp [norm_axis]

variable (M : Model)

/-- The slopes whose full rays have horizontal extent at most one quarter. -/
abbrev Cap := {w : ℂ // M.R * ‖w‖ ≤ 1/4}

def center : Cap M := ⟨0,by norm_num⟩

def rad (t : ℝ) := (1-t)*M.R + t*(M.r/2)

theorem rad_bounds (t : I) : M.r/2 ≤ rad M t ∧ rad M t ≤ M.R := by
  have hl : 0 ≤ M.R-M.r/2 := by linarith [M.room,M.positive]
  constructor <;> dsimp [rad] <;> nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) hl,mul_nonneg t.2.1 hl]

def point (w : ℂ) (t : ℝ) : V := rad M t • direction w

theorem point_cont : Continuous (fun wt : ℂ × ℝ ↦ point M wt.1 wt.2) :=
  (show Continuous (fun wt : ℂ × ℝ ↦ rad M wt.2) by unfold rad; fun_prop).smul
    (direction_cont.comp continuous_fst)

theorem norm_point (w : ℂ) (t : I) : ‖point M w t‖ = rad M t := by
  rw [point,norm_smul,norm_direction,mul_one,Real.norm_eq_abs,abs_of_nonneg]
  exact (half_pos M.positive).le.trans (rad_bounds M t).1

theorem point_horizontal (w : Cap M) (t : I) : ‖(point M w t).fst‖ ≤ 1/4 := by
  rw [point,WithLp.smul_fst,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ((half_pos M.positive).le.trans (rad_bounds M t).1)]
  exact (mul_le_mul (rad_bounds M t).2 (direction_bound w.val)
    (norm_nonneg _) (by linarith [M.room,M.positive])).trans w.prop

theorem point_mem (w : Cap M) (t : I) : point M w t ∈ M.region := by
  have ht (a : ℂ) (ha : ‖a‖ = 1) : M.r ≤ ‖(point M w t).fst-a‖ := by
    have h := norm_sub_norm_le a (point M w t).fst
    rw [ha,norm_sub_rev] at h
    linarith [point_horizontal M w t,M.small]
  exact ⟨(norm_point M w t).trans_le (rad_bounds M t).2,ht 1 norm_one,
    ht (-1) (by simp),(rad_bounds M t).1.trans_eq (norm_point M w t).symm⟩

def ray : C(Cap M × I,M.region) where
  toFun p := ⟨point M p.1.val p.2,point_mem M p.1 p.2⟩
  continuous_toFun := ((point_cont M).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem project_ray (w : Cap M) (t : I) :
    TunnelAxes.project (M.project (ray M (w,t))) = TunnelAxes.project origin :=
  TunnelAxes.project_flat ((Complex.abs_re_le_norm _).trans (point_horizontal M w t))

theorem return_outer (w : Cap M) :
    M.restrictPush.symm (ray M (w,0)) = ray M (w,0) := by
  apply M.restrictPush.symm_apply_eq.mpr
  apply Subtype.ext
  exact (M.exterior 1 _ (by
    change M.R-M.r ≤ ‖point M w 0‖
    rw [show ‖point M w 0‖ = rad M 0 by simpa using norm_point M w (0:I)]
    simp [rad,M.positive.le])).symm

theorem return_inner (w : Cap M) :
    M.restrictPush.symm (ray M (w,1)) = ray M (w,1) := by
  apply M.restrictPush.symm_apply_eq.mpr
  apply Subtype.ext
  change point M w 1 = M.move 1 (point M w 1)
  rw [M.translate 1 _ (by
    rw [show ‖point M w 1‖ = rad M 1 by simpa using norm_point M w (1:I)]; simp [rad]; linarith [M.positive]),center_one,zero_add]

def trace : C(Cap M × I,TunnelAxes.Axes) :=
  TunnelAxes.project.comp (M.project.comp ((⟨_,M.restrictPush.symm.continuous⟩ : C(M.region,M.region)).comp (ray M)))

def top (w : Cap M) : Path (TunnelAxes.project origin) (TunnelAxes.project origin) where
  toFun t := trace M (w,t)
  continuous_toFun := (trace M).continuous.comp (continuous_const.prodMk continuous_id)
  source' := by
    change TunnelAxes.project (M.project (M.restrictPush.symm (ray M (w,0)))) = _
    rw [return_outer,project_ray]
  target' := by
    change TunnelAxes.project (M.project (M.restrictPush.symm (ray M (w,1)))) = _
    rw [return_inner,project_ray]

theorem top_center :
    top M (center M) = M.inverseRay.map TunnelAxes.project.continuous := by
  apply Path.ext
  funext t
  have h : (ray M (center M,t)) = M.ray t := by
    apply Subtype.ext
    change rad M t • direction 0 = axis (rad M t)
    rw [direction_zero]
    change WithLp.toLp 2 ((rad M t) • (0:ℂ),(rad M t)*(1:ℝ)) = _
    simp [axis]
  exact congrArg (fun x ↦ TunnelAxes.project (M.project (M.restrictPush.symm x))) h

private theorem smul_bound (w : Cap M) (s : I) : M.R * ‖(s:ℝ) • w.val‖ ≤ 1/4 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.prop.1]
  have hr : 0 ≤ M.R := by linarith [M.room,M.positive]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg w.val) s.prop.2) hr).trans w.prop

def shrink (w : Cap M) : C(I,Cap M) :=
  ⟨fun s ↦ ⟨(s:ℝ) • w.val,smul_bound M w s⟩,
   (continuous_subtype_val.smul (continuous_const (y := w.val))).subtype_mk _⟩

/-- Every top edge in the full cone has the same based homotopy class
in the axes. The homotopy is independent of the choice of deletion paths. -/
theorem top_homotopic (w : Cap M) : (top M w).Homotopic TunnelAxes.boundary.symm := by
  have he : (top M (center M)).Homotopic (top M w) := by
    refine ⟨{ toFun := fun st ↦ trace M (shrink M w st.1,st.2)
              continuous_toFun := (trace M).continuous.comp (((shrink M w).continuous.comp continuous_fst).prodMk continuous_snd)
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro t
      have h : shrink M w 0 = center M := Subtype.ext (zero_smul _ _)
      change trace M (shrink M w 0,t) = _
      rw [h]; rfl
    · intro t
      have h : shrink M w 1 = w := Subtype.ext (one_smul _ _)
      change trace M (shrink M w 1,t) = _
      rw [h]; rfl
    · rintro s t (h|h)
      · subst t
        exact (top M (shrink M w s)).source.trans (top M (center M)).source.symm
      · change t = 1 at h
        subst t
        exact (top M (shrink M w s)).target.trans (top M (center M)).target.symm
  rw [top_center] at he
  exact he.symm.trans M.inverseRay_axes

end StaticRayCone
end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area
