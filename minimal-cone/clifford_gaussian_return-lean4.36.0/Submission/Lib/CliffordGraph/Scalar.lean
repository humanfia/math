import Submission.Lib.CliffordGraph.Geometry
import Submission.Lib.CliffordAngular.Angular

/-! # Scalar residual for the block-difference graph

The squared radius in CliffordAngular also includes the fifth coordinate.
Transport the angular formula across this coordinate change, including the
time-zero face where the off-section extensions need not agree. -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordAngular Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordPolynomial (lift embed)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph

def angular (g : Scalar) (w : Base) := -g (w.1 - w.2^2, w.2)

/-- Uses only the unconstrained two-jet in (squared radius, axial coordinate). -/
def residual (g : Scalar) (z : Base) : ℝ :=
  let r := z.1 + z.2^2
  show ℝ from -value 0 (jet (angular g) (r,z.2)) r z.2 (-g z)

variable {g : Scalar} {p : Point} {z : Base}

theorem angular_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (angular g) := by
  exact (hg.comp (f := fun w : Base => (w.1 - w.2^2,w.2))
    ((contDiff_fst.sub (contDiff_snd.pow 2)).prodMk contDiff_snd)).neg

theorem surface_eq (g : Scalar) (x : X) :
    surface (angular g) x = -g (q x,x 4) - L x := by
  change -g (dot x x - x 4^2,x 4) - L x = _
  rw [dot_q,add_sub_cancel_right]

theorem profile_eq (g : Scalar) (hs : 0 ≤ p.2) (hp : p ≠ 0) :
    profile g p = -lift (surface (angular g)) p := by
  have hr := (rad_pos hp).ne'
  have hr' : Real.sqrt (dot p.1 p.1+p.2) = rad p := (rad_eq hs).symm
  delta profile vary coord lift
  dsimp only
  rw [hr',surface_eq,q_scale,L_scale,Pi.smul_apply,smul_eq_mul,inv_pow,← div_eq_inv_mul,
    ← div_eq_inv_mul]
  field_simp
  ring

theorem equation_neg_germ {H F : Profile} (h : H =ᶠ[𝓝 p] -F) :
    equation 0 H p = -equation 0 F p := by
  have he : gx H =ᶠ[𝓝 p] -gx F := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    funext i
    delta gx
    rw [hy,fderiv_neg]
    rfl
  have hb : ds H p = -ds F p := by
    delta ds
    rw [h.fderiv_eq,fderiv_neg]
    rfl
  rw [equation_spatial,equation_spatial,hb]
  delta Q diag spatial dot axis
  rw [he.self_of_nhds,he.fderiv_eq,fderiv_neg]
  simp only [ContinuousLinearMap.comp_apply,_root_.neg_apply,map_neg,Pi.neg_apply,
    neg_neg,neg_mul,mul_neg,Finset.sum_neg_distrib]
  ring

theorem equation_lift (hg : ContDiff ℝ ∞ g) (hs : 0 ≤ p.2) (hp : p ≠ 0)
    (hm : mass p = 1) :
    equation 0 (profile g) p = -equation 0 (lift (surface (angular g))) p := by
  have he : embed p.1 = p := by
    change dot p.1 p.1 + p.2 = 1 at hm
    exact Prod.ext rfl (sub_eq_of_eq_add' hm.symm)
  have h₁ : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (profile g) y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy using profile_smooth hy hg
  have h₂ := Submission.Lib.CliffordJets.lift_near (smooth (angular_smooth hg)) p.1
  rw [he] at h₂
  refine at_closed_face (smooth_eqn h₁).continuousAt (smooth_eqn h₂).continuousAt.neg
    hs fun y hy => ?_
  apply equation_neg_germ
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hy)] with q hq
  exact profile_eq g (le_of_lt hq) (point_ne hq)

theorem residual_eq (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) :
    equation 0 (profile g) (chart g z) = residual g z := by
  let x := (chart g z).1
  have hr : Mode.radius x = z.1 + z.2^2 := by
    change dot x x = _
    rw [dot_q,(chart_q hz).1]
    rfl
  have he : embed x = chart g z := Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hr)
  have ht : x 4 = z.2 := rfl
  have hL : BlockGraph.bX x = -g z := (chart_q hz).2
  have hf := formula (angular_smooth hg) 0 x
  have hw : coordinates x = (z.1 + z.2^2,z.2) := Prod.ext hr ht
  rw [he,hw,hr,ht,hL] at hf
  rw [equation_lift hg (chart_nonneg hz) (chart_ne hz) (chart_mass hz),hf]
  rfl

theorem equation_iff_residual (hg : ContDiff ℝ ∞ g) :
    Equation g ↔ ∀ z ∈ domain g, residual g z = 0 :=
  forall_congr' fun _ => forall_congr' fun hz => by rw [residual_eq hg hz]

end Submission.Lib.CliffordGraph
