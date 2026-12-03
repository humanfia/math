import Submission.Obl.Root.FenchelBasic
import Submission.Obl.Root.FiniteDifferenceSupport

/-! Cocoercivity and inverse strong monotonicity for convex Lipschitz gradients. -/

open Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CocoerciveGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The descent estimate follows from a Lipschitz gradient without a second
continuous derivative. -/
lemma quadratic_upper_of_gradient_lipschitz {f : E → ℝ}
    (hf : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x-y‖) (x v : E) :
    f (x+v) ≤ f x + inner ℝ (gradient f x) v + L/2*‖v‖^2 := by
  let g : ℝ → ℝ := fun t => f (x+t•v) - f x - t*(fderiv ℝ f x v) - L/2*t^2*‖v‖^2
  let g' : ℝ → ℝ := fun t => fderiv ℝ f (x+t•v) v - fderiv ℝ f x v - L*t*‖v‖^2
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have hp : HasDerivAt (fun t : ℝ => x+t•v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hh := (((hf _).hasFDerivAt.comp_hasDerivAt t hp).sub_const (f x)).sub
      ((hasDerivAt_id t).mul_const (fderiv ℝ f x v))
    convert! hh.sub ((((hasDerivAt_id t).pow 2).const_mul (L/2)).mul_const (‖v‖^2)) using 1 <;>
      simp [g, g'] <;> ring <;> simp
  have hnonpos (t : ℝ) (ht : 0 ≤ t) : g' t ≤ 0 := by
    have hnorm := hLip (x+t•v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hnorm
    have hi := real_inner_le_norm (gradient f (x+t•v) - gradient f x) v
    have hb := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
    rw [inner_sub_left, inner_gradient_left, inner_gradient_left] at hi
    dsimp [g']
    nlinarith
  have hanti : AntitoneOn g (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn)
      (fun t _ => (hg t).hasDerivWithinAt)
    intro t ht
    exact hnonpos t (interior_subset ht).1
  have hh := hanti (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) zero_le_one
  dsimp [g] at hh
  simp only [one_smul, zero_smul, add_zero, one_mul, one_pow, zero_pow (by norm_num : 2 ≠ 0),
    mul_one, mul_zero, zero_mul, sub_self, sub_zero] at hh
  rw [inner_gradient_left]
  linarith

/-- A convex gradient with Lipschitz constant `L` is `1/L`-cocoercive. -/
theorem gradient_cocoercive {f : E → ℝ} (hconv : ConvexOn ℝ univ f)
    (hf : Differentiable ℝ f) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x y, ‖gradient f x-gradient f y‖ ≤ L*‖x-y‖) (x y : E) :
    ‖gradient f x-gradient f y‖^2 ≤ L*inner ℝ (gradient f x-gradient f y) (x-y) := by
  have hh := FiniteDifferenceSupport.supporting_vectors_cocoercive (L := L/2)
    (by positivity : 0 < L/2)
    (convex_gradient_tangent hconv (hf x)) (convex_gradient_tangent hconv (hf y))
    (quadratic_upper_of_gradient_lipschitz hf hL.le hLip x)
    (quadratic_upper_of_gradient_lipschitz hf hL.le hLip y)
  convert hh using 1 <;> ring

/-- An upper Lipschitz bound on an inverse convex gradient gives a positive
strong-monotonicity floor for the forward map. -/
theorem strongly_monotone_of_inverse_gradient {ψ : E → ℝ} (hconv : ConvexOn ℝ univ ψ)
    (hψ : Differentiable ℝ ψ) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x y, ‖gradient ψ x-gradient ψ y‖ ≤ L*‖x-y‖)
    {T : E → E} (hinv : ∀ x, gradient ψ (T x) = x) (x y : E) :
    L⁻¹*‖x-y‖^2 ≤ inner ℝ (T x-T y) (x-y) := by
  have hh := gradient_cocoercive hconv hψ hL hLip (T x) (T y)
  rw [hinv x, hinv y, real_inner_comm (T x-T y) (x-y)] at hh
  rw [inv_mul_eq_div, div_le_iff₀ hL]
  simpa only [mul_comm] using hh

end Submission.Obl.Root.CocoerciveGradient
