import Submission.Obl.Root.HessianMaximum

open Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CentralDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def value (f : E → ℝ) (h x : E) : ℝ := f (x + h) + f (x - h) - 2 * f x

theorem first_derivative {f : E → ℝ} (hf : Differentiable ℝ f) (h x : E) :
    fderiv ℝ (value f h) x = fderiv ℝ f (x + h) + fderiv ℝ f (x - h) - (2 : ℝ) • fderiv ℝ f x := by
  have hp := (hf (x + h)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const h)
  have hm := (hf (x - h)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const h)
  convert! (hp.add hm |>.sub ((hf x).hasFDerivAt.const_mul 2)).fderiv using 1

theorem second_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) (h x v : E) :
    fderiv ℝ (fderiv ℝ (value f h)) x v v =
      fderiv ℝ (fderiv ℝ f) (x + h) v v + fderiv ℝ (fderiv ℝ f) (x - h) v v -
        2 * fderiv ℝ (fderiv ℝ f) x v v := by
  have hd := hf.differentiable (by norm_num)
  have hd2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he : fderiv ℝ (value f h) =
      fun y => fderiv ℝ f (y + h) + fderiv ℝ f (y - h) - (2 : ℝ) • fderiv ℝ f y :=
    funext fun y => first_derivative hd h y
  rw [he]
  have hp := (hd2 (x + h)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const h)
  have hm := (hd2 (x - h)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const h)
  have heq := (hp.add hm |>.sub ((hd2 x).hasFDerivAt.const_smul (2 : ℝ))).fderiv
  simp only [Function.comp_def, id_eq] at heq
  convert! congrArg (fun A : E →L[ℝ] (E →L[ℝ] ℝ) => A v v) heq using 1

theorem hessian_sum_le_at_max {f : E → ℝ} (hf : ContDiff ℝ 2 f) {h x : E}
    (hmax : IsLocalMax (value f h) x) (v : E) :
    fderiv ℝ (fderiv ℝ f) (x + h) v v + fderiv ℝ (fderiv ℝ f) (x - h) v v ≤
      2 * fderiv ℝ (fderiv ℝ f) x v v := by
  have hc : ContDiff ℝ 2 (value f h) :=
    ((hf.comp (contDiff_id.add contDiff_const)).add
      (hf.comp (contDiff_id.sub contDiff_const))).sub (contDiff_const.mul hf)
  have hb := HessianMaximum.hessian_nonpos hc hmax v
  rw [second_derivative hf] at hb
  linarith

theorem gradient_formula [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) (h x : E) :
    gradient (value f h) x = gradient f (x + h) + gradient f (x - h) - (2 : ℝ) • gradient f x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [map_sub, map_add, map_smul, toDual_gradient, first_derivative hf]

theorem gradient_sum_at_max [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {h x : E} (hmax : IsLocalMax (value f h) x) :
    gradient f (x + h) + gradient f (x - h) = (2 : ℝ) • gradient f x := by
  have hz := hmax.fderiv_eq_zero
  rw [first_derivative hf] at hz
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [map_add, map_smul, toDual_gradient]
  exact sub_eq_zero.mp hz

end Submission.Obl.Root.CentralDifference
