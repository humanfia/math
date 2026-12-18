import Submission.Lib.CliffordJets
import Submission.Lib.CliffordSamples.Values

/-! # Derivative formulas for squared radius and signed block difference -/
open Filter Set CliffordGaussianReturn Submission.Lib.CliffordProfile
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular

theorem dot_deriv {ι : Type} [Fintype ι] (x w : E ι) :
    fderiv ℝ (fun y : E ι => dot y y) x w = 2 * dot x w := by
  have h (i : ι) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).fun_mul (h i)))
  rw [show fderiv ℝ (fun y : E ι => dot y y) x = _ from hd.fderiv,dot_def]
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace BlockGraph

def bX (x : X) := x 0 ^ 2 + x 1 ^ 2 - (x 2 ^ 2 + x 3 ^ 2)

theorem normX (x : X) :
    dot x x = x 0^2 + x 1^2 + (x 2^2 + x 3^2) + x 4^2 := by
  simp [dot_def,Fin.sum_univ_succ]
  ring

end BlockGraph

namespace Mode
open BlockGraph

def radius (x : X) := dot x x
def sign : X := ![1,1,-1,-1,0]
def refl : X →L[ℝ] X := ContinuousLinearMap.pi fun i => sign i • ContinuousLinearMap.proj i
def topVec : X := Pi.single 4 1

theorem refl_apply (x : X) (i : Fin 5) : refl x i = sign i * x i := rfl

theorem dot_refl (x : X) : dot x (refl x) = bX x := by
  simp [dot_def,bX,refl_apply,sign,Fin.sum_univ_succ]
  ring

theorem norm_refl (x : X) : dot (refl x) (refl x) = radius x - x 4^2 := by
  simp [dot_def,radius,refl_apply,sign,Fin.sum_univ_succ]
  ring

theorem bX_smooth : ContDiff ℝ ∞ bX := by delta bX; fun_prop
theorem radius_smooth : ContDiff ℝ ∞ radius := by delta radius dot; fun_prop

theorem bX_deriv (x y : X) : fderiv ℝ bX x y = 2 * dot (refl x) y := by
  have h : bX = fun z => ∑ i, sign i * (z i*z i) := by
    funext z
    rw [← dot_refl,dot_def]
    exact Finset.sum_congr rfl fun i _ => by rw [refl_apply]; ring
  have hi (i : Fin 5) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hi i).fun_mul (hi i)).const_mul (sign i))
  rw [h,hd.fderiv,dot_def,Finset.mul_sum,sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [smul_apply,add_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,refl_apply]
    ring

end Mode

namespace Affine

def hess (f : X → ℝ) (x v : X) := dot v (fderiv ℝ (grad f) x v)
def trace (f : X → ℝ) (x : X) := ∑ i, fderiv ℝ (grad f) x (axis i) i

theorem dot_add (v w u : X) : dot (v+w) u = dot v u + dot w u := by
  simp [dot_def,add_mul,Finset.sum_add_distrib]

theorem grad_eval (f : X → ℝ) (x v : X) : fderiv ℝ f x v = dot v (grad f x) := by
  have he : v = ∑ i, v i • axis i := by
    delta axis
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [he,_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ f x) (v i) (axis i)

end Affine
end Submission.Lib.CliffordAngular
