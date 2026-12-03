import Mathlib

/-! Monotone derivatives characterize convexity, including a quantitative convexity floor. -/

open Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Submission.Obl.Root.LipschitzSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of the derivative gives convexity by restriction to affine lines. -/
theorem convexOn_of_monotone_fderiv {f : E → ℝ} (hf : Differentiable ℝ f)
    (hm : ∀ x y, 0 ≤ (fderiv ℝ f x - fderiv ℝ f y) (x-y)) :
    ConvexOn ℝ univ f := by
  have hline (x v : E) : ConvexOn ℝ univ (fun t : ℝ => f (x+t•v)) := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+t•v)) (fderiv ℝ f (x+t•v) v) t := by
      exact (hf _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))
    have hmono : Monotone (fun t : ℝ => fderiv ℝ f (x+t•v) v) := by
      intro s t hst
      rcases lt_or_eq_of_le hst with hst|rfl
      · have hh := hm (x+t•v) (x+s•v)
        have he : (x+t•v)-(x+s•v) = (t-s)•v := by module
        rw [he, map_smul, smul_eq_mul, sub_apply] at hh
        exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hst)).mp hh)
      · exact le_rfl
    have he : deriv (fun t : ℝ => f (x+t•v)) = fun t => fderiv ℝ f (x+t•v) v :=
      funext fun t => (hd t).deriv
    rw [← he] at hmono
    exact hmono.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hh := (hline x (y-x)).2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  have he : x+b•(y-x) = a•x+b•y := by
    calc
      _ = (a+b)•x+b•(y-x) := by rw [hab, one_smul]
      _ = _ := by module
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero,
    one_smul, add_sub_cancel, he] using hh


/-- Strong monotonicity of a gradient gives the corresponding strong convexity constant. -/
theorem strongConvexOn_of_strongly_monotone_gradient [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
    (hm : ∀ x y, c*‖x-y‖^2 ≤ inner ℝ (gradient f x-gradient f y) (x-y)) :
    StrongConvexOn univ c f := by
  let g : E → ℝ := fun x => f x - c/2*‖x‖^2
  have hg (x : E) : HasFDerivAt g (fderiv ℝ f x - c • innerSL ℝ x) x := by
    convert! (hf x).hasFDerivAt.sub
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c/2)) using 1
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring
  apply strongConvexOn_iff_convex.mpr
  apply convexOn_of_monotone_fderiv (fun x => (hg x).differentiableAt)
  intro x y
  rw [(hg x).fderiv, (hg y).fderiv]
  have hh := hm x y
  rw [inner_sub_left, inner_gradient_left, inner_gradient_left] at hh
  have hi : inner ℝ x (x-y)-inner ℝ y (x-y) = ‖x-y‖^2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  simp only [sub_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply]
  rw [← hi] at hh
  linarith
end Submission.Obl.Root.LipschitzSupport
