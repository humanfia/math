import Submission.Obl.Clifford__gaussianProfile.Curvature

/-! # Principal directions at a maximum of the curvature -/
open Set Filter CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordAngular.Affine (grad_eval dot_add)
open Submission.Obl.Clifford__interiorJetBounds.Frame (dot_comm)
open Submission.Obl.Clifford__displacementSpatialBounds.Flow (metric metric_apply metric_ell denom_pos)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Curvature

variable {u f : Fun} {x w v : X} {k : ℝ}

def first (u : Fun) (x w v : X) :=
  dot w v + dir w u x * dir v u x

def J (u : Fun) (x : X) (k : ℝ) (w v : X) :=
  dd u x w v - k * first u x w v

theorem first_pos (u : Fun) (x : X) (hw : w ≠ 0) : 0 < first u x w w := by
  exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (dot_nonneg _)
    (Ne.symm (mt (dot_eq_zero w).mp hw))) (mul_self_nonneg _)

theorem expand_J (h : Smooth u x) (k t : ℝ) (w v : X) :
    J u x k (w+t • v) (w+t • v) =
    J u x k w w + 2*t*J u x k w v + t*t*J u x k v v := by
  simp only [J,first,dir,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    dot_add,dot_add_right,dot_left,dot_right]
  rw [h.symm v w,dot_comm v w]
  ring

def Principal (u : Fun) (x w : X) (k : ℝ) : Prop :=
  ∀ v : X, dd u x w v = k * first u x w v

theorem principal (h : Smooth u x) (he : J u x k w w = 0)
    (hm : ∀ v, J u x k v v ≤ 0) : Principal u x w k := by
  intro v
  suffices J u x k w v = 0 from sub_eq_zero.mp this
  let a := J u x k w v
  let b := J u x k v v
  let p : ℝ → ℝ := fun t => 2*t*a + t*t*b
  have hp : IsLocalMax p 0 := by
    refine Eventually.of_forall fun t => ?_
    have ht := hm (w+t • v)
    rw [expand_J h,he,zero_add] at ht
    simpa [p,a,b] using ht
  have hi := hasDerivAt_id' (0:ℝ)
  have hd : HasDerivAt p (2*a) 0 := by
    simpa using! (((hi.const_mul 2).mul_const a).add ((hi.mul hi).mul_const b))
  have := hd.deriv.symm.trans hp.deriv_eq_zero
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

theorem first_g (u : Fun) (x w : X) :
    first u x w (grad u x) = dir w u x * denom u x := by
  unfold first denom
  rw [← grad_eval]
  unfold pair dir
  ring

theorem first_gg (u : Fun) (x : X) :
    first u x (grad u x) (grad u x) = (denom u x-1) * denom u x := by
  rw [first_g,denom,add_sub_cancel_left]
  rfl

theorem Principal.hess (h : Principal u x w k) :
    dd u x w (grad u x) = k * dir w u x * denom u x := by
  rw [h _,first_g,mul_assoc]

theorem Principal.cross (h : Principal u x w k) (hu : Smooth u x) :
    pair u (dir w u) x = k * dir w u x * denom u x := by
  rw [pair,hu.hess,hu.symm _ w,h.hess]

theorem Principal.gradient (h : Principal u x w k) (hu : Smooth u x) :
    grad (dir w u) x = k • (w + dir w u x • grad u x) := by
  ext i
  change fderiv ℝ (dir w u) x (axis i) = _
  rw [hu.hess,hu.symm _ w,h _,first,dot_of_axis]
  rfl

theorem Principal.length (h : Principal u x w k) (hu : Smooth u x) :
    pair (dir w u) (dir w u) x =
      k^2 * (first u x w w + (dir w u x)^2 * denom u x) := by
  rw [pair,h.gradient hu,map_smul,map_add,map_smul,hu.hess,hu.hess,hu.symm (grad u x) w,h.hess,h w]
  simp only [smul_eq_mul]
  ring

theorem Principal.form_pair (h : Principal u x w k) (hu : Smooth u x) (f : Fun) :
    form f u (dir w u) x =
      k * (dd f x (grad u x) w + dir w u x * form f u u x) := by
  rw [form,h.gradient hu,map_smul,map_add,map_smul]
  rfl

theorem Principal.square (h : Principal u x w k) (hu : Smooth u x) :
    form u (dir w u) (dir w u) x =
      k^2 * (dd u x w w + 2 * dir w u x * dd u x w (grad u x) +
        (dir w u x)^2 * form u u u x) := by
  rw [form,h.gradient hu]
  simp only [map_smul,map_add,add_apply,smul_apply,smul_eq_mul]
  rw [hu.symm (grad u x) w,form]
  ring

theorem Principal.second (h : Principal u x w k) (hu : Minimal u x) :
    lin u (dir w (dir w u)) x = 4*k*dd (dir w u) x (grad u x) w +
      2*k^2*(dd u x w w - 2*dir w u x * dd u x w (grad u x) -
        first u x w w * lap u x) := by
  have h₁ := hu.first w
  rw [lin,h.form_pair hu.1,hu.trace,hu.1.symm _ w,h.cross hu.1] at h₁
  rw [hu.second w,h.form_pair hu.1,h.cross hu.1,h.square hu.1,h.length hu.1,hu.trace]
  linear_combination (-4*k*dir w u x) * h₁

end Submission.Obl.Clifford__gaussianProfile.Curvature
