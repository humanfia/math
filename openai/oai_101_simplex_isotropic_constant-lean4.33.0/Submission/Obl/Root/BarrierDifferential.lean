import Submission.Obl.Root.HessianMaximum

open Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.BarrierPenalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The contact gradient for an arbitrary differentiable penalty. -/
theorem gradient_at_maximum {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {ε : ℝ} {x : E} (hmax : IsLocalMax (fun y => f y - ε * g y) x) :
    gradient f x = ε • gradient g x := by
  have hh := hmax.hasFDerivAt_eq_zero
    ((hf x).hasFDerivAt.sub ((hg x).hasFDerivAt.const_mul ε))
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_smul, toDual_gradient, toDual_gradient]
  exact sub_eq_zero.mp hh

/-- The second derivative of a penalized function. -/
theorem hessian_sub {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ε : ℝ) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - ε * g y)) x u v =
      fderiv ℝ (fderiv ℝ f) x u v - ε * fderiv ℝ (fderiv ℝ g) x u v := by
  have hdf := hf.differentiable (by norm_num)
  have hdg := hg.differentiable (by norm_num)
  have hdf2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hdg2 := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he : fderiv ℝ (fun y => f y - ε * g y) = fun y => fderiv ℝ f y - ε • fderiv ℝ g y :=
    funext fun y => ((hdf y).hasFDerivAt.sub ((hdg y).hasFDerivAt.const_mul ε)).fderiv
  rw [he]
  have hh := ((hdf2 x).hasFDerivAt.sub ((hdg2 x).hasFDerivAt.const_smul ε)).fderiv
  convert! congrArg (fun T : E →L[ℝ] (E →L[ℝ] ℝ) => T u v) hh using 1

/-- The Hessian at a penalized maximum is bounded by the barrier Hessian. -/
theorem hessian_at_maximum {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {ε : ℝ} {x : E} (hmax : IsLocalMax (fun y => f y - ε * g y) x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ ε * fderiv ℝ (fderiv ℝ g) x v v := by
  have hh := HessianMaximum.hessian_nonpos (hf.sub (contDiff_const.mul hg)) hmax v
  rw [hessian_sub hf hg] at hh
  exact sub_nonpos.mp hh

end Submission.Obl.Root.BarrierPenalization
