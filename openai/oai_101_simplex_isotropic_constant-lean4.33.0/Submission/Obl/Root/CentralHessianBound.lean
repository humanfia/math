import Submission.Obl.Root.HessianMaximum

open Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CentralHessianBound

/-- A quadratic bound on scalar centered differences bounds the second derivative. -/
theorem deriv2_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hb : ∀ t, f t + f (-t) - 2 * f 0 ≤ C * t ^ 2) : deriv (deriv f) 0 ≤ C := by
  let g : ℝ → ℝ := fun t => f t + f (-t) - C * t ^ 2
  have hg : ContDiff ℝ 2 g :=
    (hf.add (hf.comp contDiff_id.neg)).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hm : IsLocalMax g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := hb t
    dsimp [g]
    simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
    linarith
  have hd := hf.differentiable (by norm_num)
  have hdf := hf.differentiable_deriv_two
  have hg' (t : ℝ) : HasDerivAt g (deriv f t - deriv f (-t) - 2 * C * t) t := by
    have hneg := (hd (-t)).hasDerivAt.comp t (hasDerivAt_id t).neg
    have hq := ((hasDerivAt_id t).pow 2).const_mul C
    convert! ((hd t).hasDerivAt.add hneg |>.sub hq) using 1 <;> simp <;> ring
  have he : deriv g = fun t => deriv f t - deriv f (-t) - 2 * C * t :=
    funext fun t => (hg' t).deriv
  have hg'' : HasDerivAt (deriv g) (2 * deriv (deriv f) 0 - 2 * C) 0 := by
    rw [he]
    have hneg := (hdf (-(0 : ℝ))).hasDerivAt.comp 0 (hasDerivAt_id 0).neg
    have hq := (hasDerivAt_id (0 : ℝ)).const_mul (2 * C)
    convert! ((hdf 0).hasDerivAt.sub hneg |>.sub hq) using 1 <;> simp <;> ring
  have hn := HessianMaximum.deriv2_nonpos hg hm
  rw [hg''.deriv] at hn
  linarith

/-- Centered quadratic bounds recover the Hessian upper bound in any direction. -/
theorem hessian_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} {C : ℝ}
    (hb : ∀ h, f (x + h) + f (x - h) - 2 * f x ≤ C * ‖h‖ ^ 2) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ C * ‖v‖ ^ 2 := by
  have hline : ContDiff ℝ 2 (fun t : ℝ => f (x + t • v)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [← HessianMaximum.deriv2_line hf x v]
  apply deriv2_le hline
  intro t
  have h := hb (t • v)
  simp only [neg_smul, ← sub_eq_add_neg, zero_smul, add_zero]
  convert! h using 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end Submission.Obl.Root.CentralHessianBound
