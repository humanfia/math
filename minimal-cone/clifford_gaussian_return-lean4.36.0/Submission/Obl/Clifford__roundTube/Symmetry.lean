import Submission.Obl.Clifford__radialParametrizations.Lift
import Submission.Lib.CliffordStationary.Symmetry

/-! Equivariance of the correction coordinates of radialParametrizations.
Position vectors transform by the ordinary action, gradient and error vectors
by the action twisted by the sign. All identities are on the closed ball. -/

open CliffordGaussianReturn Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordLift Submission.Lib.CliffordChart
open Submission.Obl.Clifford__radialParametrizations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__roundTube

abbrev Motion := Submission.Lib.CliffordStationary.Symm

def twist (S : Motion) : X →L[ℝ] X := S.sign • S.L

def Respects (f : X → ℝ) : Prop :=
  ∀ (S : Motion) (x : X), x ∈ ball 1 → f (S.L x) = S.sign * f x

variable (S : Motion) {f : X → ℝ} {x y : X}

theorem motion_mem (hx : x ∈ ball 1) : S.L x ∈ ball 1 :=
  le_trans (S.iso x x).le hx

theorem twist_iso (v w : X) : dot (twist S v) (twist S w) = dot v w := by
  change dot (S.sign • S.L v) (S.sign • S.L w) = _
  rw [dot_left,dot_right,← mul_assoc,S.sq,one_mul,S.iso]

theorem twist_pair (v w : X) : dot (S.L v) (twist S w) = S.sign * dot v w := by
  change dot (S.L v) (S.sign • S.L w) = _
  rw [dot_right,S.iso]

theorem grad_motion (hf : ContDiff ℝ ∞ f) (he : Respects f) (hx : x ∈ ball 1) :
    grad f (S.L x) = twist S (grad f x) := by
  have hu := uniqueDiffOn_convex (ballGeom (r := 1) zero_le_one).2
    ⟨0,mem_interior_iff_mem_nhds.mpr (ball_mem (by simp [dot_def]))⟩ x hx
  have d := hf.differentiable (by simp)
  have h₁ := (d (S.L x)).hasFDerivAt.comp x S.L.hasFDerivAt
  have h₂ := (d x).hasFDerivAt.const_smul S.sign
  have e := hu.eq h₁.hasFDerivWithinAt
    (h₂.hasFDerivWithinAt.congr (fun u h => he S u h) (he S x hx))
  have eq (v : X) : dot v (grad f (S.L x) - twist S (grad f x)) = 0 := by
    have h : fderiv ℝ f (S.L x) (S.L (S.L v)) = S.sign * fderiv ℝ f x (S.L v) :=
      DFunLike.congr_fun e (S.L v)
    rw [grad_dot,grad_dot,← twist_pair S,S.inv] at h
    rw [dsub,h,sub_self]
  exact sub_eq_zero.mp ((dot_eq_zero _).mp (eq _))

theorem avg_motion (hf : ContDiff ℝ ∞ f) (he : Respects f) (hx : x ∈ ball 1)
    (hy : y ∈ ball 1) : avg f (S.L x) (S.L y) = twist S (avg f x y) := by
  have hc : Continuous (fun t : ℝ => grad f (x + t • (y-x))) :=
    (gradSmooth hf).continuous.comp (by fun_prop)
  unfold avg
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  intro t ht
  have hm : x + t • (y-x) ∈ ball 1 := by
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact (ballGeom zero_le_one).2 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  dsimp only
  rw [← map_sub,← map_smul,← map_add,grad_motion S hf he hm]

theorem factor_motion (hf : ContDiff ℝ ∞ f) (he : Respects f) (hx : x ∈ ball 1) :
    factor f (S.L x) = twist S (factor f x) := by
  simpa only [map_zero,factor] using avg_motion S hf he
    (show (0:X) ∈ ball 1 by simp [ball,dot_def]) hx

theorem skew_motion (g u v : X) :
    skew (twist S g) (twist S u) (S.L v) = S.L (skew g u v) := by
  rw [skewApply,skewApply,comm _ (S.L v),comm (twist S g),twist_pair,twist_pair,
    comm v u,comm v g,map_sub,map_smul,map_smul]
  change (S.sign * dot u v) • S.sign • S.L g - (S.sign * dot g v) • S.sign • S.L u = _
  rw [smul_smul,smul_smul,mul_comm S.sign (dot u v),mul_comm S.sign (dot g v),
    mul_assoc,mul_assoc (dot g v),S.sq,mul_one,mul_one]

theorem rot_motion (g u v : X) :
    rot (twist S g) (twist S u) (S.L v) = S.L (rot g u v) := by
  apply (invSkew (twist S g) (twist S u)).1.injective
  simp only [sub_apply,ContinuousLinearMap.id_apply,rotEq,skew_motion,← map_sub,← map_add]

theorem adj_motion (g u v : X) :
    adj (twist S g) (twist S u) (twist S v) = twist S (adj g u v) := by
  have h (w : X) : skew (twist S g) (twist S u) (twist S w) = twist S (skew g u w) := by
    change skew _ _ (S.sign • S.L w) = S.sign • S.L (skew g u w)
    rw [map_smul,skew_motion]
  apply (invSkew (twist S g) (twist S u)).2.injective
  simp only [add_apply,ContinuousLinearMap.id_apply,adjEq,h,← map_add]

theorem moved_motion (hf : ContDiff ℝ ∞ f) (he : Respects f) (hx : x ∈ ball 1) (u : X) :
    moved f (S.L x,twist S u) = S.L (moved f (x,u)) := by
  simp only [moved,grad_motion S hf he hx,rot_motion]

theorem covec_motion (hf : ContDiff ℝ ∞ f) (he : Respects f) (hx : x ∈ ball 1) (u : X) :
    covec f (S.L x,twist S u) = twist S (covec f (x,u)) := by
  have hm : moved f (x,u) ∈ ball 1 := le_trans (rotRadius (grad f x) u x).le hx
  simp only [covec,coeff,moved_motion S hf he hx,grad_motion S hf he hx,
    factor_motion S hf he hx,twist_iso,avg_motion S hf he hx hm,adj_motion,map_smul]

theorem lin_motion (v g h p w : X) :
    lin (S.L v) (twist S g) (twist S h) (twist S p) (twist S w) =
      twist S (lin v g h p w) := by
  have h₁ : dot (twist S w) (S.L v) • S.L v = twist S (dot w v • v) := by
    rw [comm,twist_pair,comm v w,mul_smul]
    change _ = S.sign • S.L (dot w v • v)
    rw [map_smul]
  simp only [lin,twist_iso,S.iso,h₁,map_add,map_sub,map_smul]

theorem change_motion (hf : ContDiff ℝ ∞ f) (he : Respects f) (hx : x ∈ ball 1) (u : X) :
    changeCoord f (S.L x,twist S u) = (S.L x,twist S (changeCoord f (x,u)).2) := by
  simp only [changeCoord,grad_motion S hf he hx,factor_motion S hf he hx,
    covec_motion S hf he hx,lin_motion]

end Submission.Obl.Clifford__roundTube
