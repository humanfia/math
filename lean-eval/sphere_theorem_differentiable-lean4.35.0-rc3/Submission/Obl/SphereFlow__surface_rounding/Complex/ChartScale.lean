import Mathlib
open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex
/-- Norm of the scaled orthonormal-coordinate map into the complex plane. -/
theorem norm_sq_exp_complex_pair (a b c : ℝ) :
    ‖(Real.exp a : ℂ) * ((b : ℂ) + (c : ℂ) * Complex.I)‖ ^ 2 =
      Real.exp (2 * a) * (b * b + c * c) := by
  have he : Real.exp (2 * a) = Real.exp a * Real.exp a := by
    rw [two_mul, Real.exp_add]
  rw [he]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The logarithmic derivative of a holomorphic transition is the difference of chart scales. -/
theorem log_deriv_transition_of_scale
    (c₁ c₂ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) {y : M}
    (hy : y ∈ c₁.source) (a b : ℝ) (w : TangentSpace I y)
    (h₁ : mvfderiv I c₁ y w = (Real.exp a : ℂ))
    (h₂ : ‖mvfderiv I c₂ y w‖ ^ 2 = Real.exp (2 * b))
    (hτ : DifferentiableAt ℂ (c₂ ∘ c₁.symm) (c₁ y)) :
    deriv (c₂ ∘ c₁.symm) (c₁ y) ≠ 0 ∧
      Real.log ‖deriv (c₂ ∘ c₁.symm) (c₁ y)‖ = b - a := by
  let τ : ℂ → ℂ := c₂ ∘ c₁.symm
  have hτr := hτ.hasDerivAt.complexToReal_fderiv
  have hτm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ (c₁ y) :=
    mdifferentiableAt_iff_differentiableAt.mpr hτr.differentiableAt
  have hgerm : τ ∘ c₁ =ᶠ[𝓝 y] c₂ := by
    filter_upwards [c₁.open_source.mem_nhds hy] with p hp
    exact congrArg c₂ (c₁.left_inv hp)
  have hchain : mvfderiv I c₂ y w = deriv τ (c₁ y) * mvfderiv I c₁ y w := by
    have h := mfderiv_comp_apply y hτm (c₁.mdifferentiableAt (by simp) hy) w
    rw [hgerm.mfderiv_eq, mfderiv_eq_fderiv, hτr.fderiv] at h
    convert! h using 1
  rw [hchain, h₁, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h₂
  have he : Real.exp (2 * b) = (Real.exp b)^2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [he] at h₂
  have hm : ‖deriv τ (c₁ y)‖ * Real.exp a = Real.exp b :=
    (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le).mp h₂
  have hnorm : ‖deriv τ (c₁ y)‖ = Real.exp (b - a) := by
    rw [Real.exp_sub]
    exact (eq_div_iff (Real.exp_ne_zero _)).mpr hm
  constructor
  · intro hzero
    rw [hzero, norm_zero] at hnorm
    exact (Real.exp_ne_zero _) hnorm.symm
  · rw [hnorm, Real.log_exp]

end Submission.Obl.SphereFlow__surface_rounding.Complex
