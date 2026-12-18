import Submission.Obl.Clifford__prescribedDisplacementFlow
import Submission.Obl.Clifford__uniformDisplacementCharts.Jets
import Submission.Obl.Clifford__gaussianProfile.Estimation

/-! # Changing defining function in a displacement chart in an arbitrary direction -/
open Filter Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__uniformDisplacementCharts (lifted implicit_germ solve)
open Submission.Obl.Clifford__displacementSpatialBounds.Flow (cut cut_dir_dir dt metric metric_apply eval_expand denom_pos)
open Submission.Obl.Clifford__interiorJetBounds.Frame (dot_comm)
open Submission.Lib.CliffordAngular.Affine (dot_add)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Tilt

structure Patch (H U : Profile) (e : X) (p : Point) : Prop where
  sm : ContDiff ℝ ∞ U
  reg : ContDiffAt ℝ ∞ H (lifted (e,0) U p)
  ne : dir (e,0) H (lifted (e,0) U p) ≠ 0
  germ : ∀ᶠ y in 𝓝 p, H (lifted (e,0) U y) = 0

def factor (H U : Profile) (e : X) (p : Point) := -dir (e,0) H (lifted (e,0) U p)

variable {H U : Profile} {e : X} {p : Point}

namespace Patch
variable (h : Patch H U e p)
include h

theorem f_ne : factor H U e p ≠ 0 := neg_ne_zero.mpr h.ne

theorem smooth : ContDiffAt ℝ ∞ (factor H U e) p :=
  ((dir_smooth h.reg (e,0)).comp p
    (contDiffAt_id.add (h.sm.contDiffAt.smul contDiffAt_const))).neg

theorem transport (v : Point) : ∀ᶠ y in 𝓝 p,
    dir v H (lifted (e,0) U y) = factor H U e y * dir v U y := by
  have ht : ContinuousAt (factor H U e) p := h.smooth.continuousAt
  filter_upwards [implicit_germ h.sm.contDiffAt h.reg h.germ h.ne,
    ht.eventually_ne h.f_ne] with y hy hn
  change _ = _ * fderiv ℝ U y v
  rw [hy]
  have he : fderiv ℝ H (lifted (e,0) U y) (e,0) ≠ 0 := neg_ne_zero.mp hn
  simp only [solve,smul_apply,smul_eq_mul,factor,dir]
  field_simp

theorem slide : ∀ᶠ y in 𝓝 p, dir (e,0) U y = -1 := by
  filter_upwards [h.transport (e,0),h.smooth.continuousAt.eventually_ne h.f_ne] with y hy hn
  apply mul_left_cancel₀ hn
  rw [← hy,mul_neg_one,factor,neg_neg]

theorem horizontal (v : Point) (hv : dir v U p = 0) :
    dir v (dir v H) (lifted (e,0) U p) = factor H U e p * dir v (dir v U) p := by
  have hl := (hasFDerivAt_id p).fun_add ((h.sm.differentiable (by simp) p).hasFDerivAt.smul_const
    ((e,0):Point))
  have hd := (((dir_smooth h.reg v).differentiableAt (by simp)).hasFDerivAt.comp p hl)
  have hw : (dir v H) ∘ lifted (e,0) U =ᶠ[𝓝 p] factor H U e * dir v U :=
    h.transport v
  have hh := DFunLike.congr_fun (hd.fderiv.symm.trans hw.fderiv_eq) v
  have he : fderiv ℝ U p v = 0 := hv
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,he,zero_smul,add_zero] at hh
  exact hh.trans (Submission.Lib.CliffordStationary.dir_mul_zero h.smooth
    (dir_smooth h.sm.contDiffAt _) hv v)

theorem spatial : gx H (lifted (e,0) U p) = factor H U e p • gx U p :=
  funext fun i => (h.transport (space i)).self_of_nhds

theorem normSq : Q H (lifted (e,0) U p) = factor H U e p ^ 2 * Q U p := by
  rw [Q,h.spatial,dot_left,dot_right,Q]
  ring

theorem level : equation 0 H (lifted (e,0) U p) = factor H U e p ^ 3 * equation 0 U p := by
  rw [equation_eq h.reg,equation_eq h.sm.contDiffAt]
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [trilinear_trace H h.reg,mul_left_comm,trilinear_trace U h.sm.contDiffAt,mul_add]
  congr 1
  · rw [h.spatial]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : tanVec (factor H U e p • gx U p) i j =
        factor H U e p • tanVec (gx U p) i j := by
      simp only [tanVec,Pi.smul_apply,smul_sub,smul_smul,smul_eq_mul]
    rw [ht,dir_dir h.reg, map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      ← dir_dir h.reg,h.horizontal _ (tanVec_zero U p i j)]
    ring
  · have ht : ds H (lifted (e,0) U p) = factor H U e p * ds U p :=
      (h.transport timeDir).self_of_nhds
    rw [ht,h.spatial,dot_left,dot_right]
    ring

theorem sq (he : dot e e = 1) : Q U p = 1 + dot (gx U p + e) (gx U p + e) := by
  have hn : dot e (gx U p) = -1 := (fderiv_dot U p e).symm.trans h.slide.self_of_nhds
  rw [dot_add,dot_add_right,dot_add_right,he,dot_comm _ e,hn,Q]
  ring

theorem null (v : X) : dd (cut U p.2) p.1 v e = 0 := by
  have ht : dir (e,0) U =ᶠ[𝓝 p] fun _ => -1 := h.slide
  rw [cut_dir_dir h.sm]
  change fderiv ℝ (dir (e,0) U) p (v,0) = _
  rw [ht.fderiv_eq,fderiv_const_apply]
  rfl

theorem parabolic (he : dot e e = 1) :
    equation 0 U p = 2 * Q U p *
      (metric (gx U p + e) (dd (cut U p.2) p.1) + dt U p) := by
  have ha : dd (cut U p.2) p.1 e (gx U p) = 0 := by
    rw [cut_dir_dir h.sm,commute h.sm.contDiffAt,← cut_dir_dir h.sm,h.null]
  have hb (i j : Idx) : dxx U p i j = dd (cut U p.2) p.1 (axis i) (axis j) :=
    (cut_dir_dir h.sm _ _ _ _).symm
  rw [equation_eq h.sm.contDiffAt,trilinear,
    Submission.Lib.CliffordDisplacementSymbol.contraction_eq,metric_apply,
    map_add,h.null,map_add,add_apply,ha]
  simp only [hb,eval_expand,add_zero]
  change Q U p * (_ + 2 * dt U p) - _ = _
  rw [h.sq he]
  have := denom_pos (gx U p+e)
  field_simp
  ring

end Patch

end Submission.Obl.Clifford__gaussianProfile.Tilt
