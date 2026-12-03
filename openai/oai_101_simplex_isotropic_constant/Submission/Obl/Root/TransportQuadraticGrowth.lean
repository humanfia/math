import Submission.Obl.Root.ReverseSubgradientGrowth
import Submission.Obl.Root.SubgradientGrowth

open Set MeasureTheory ProbabilityTheory InnerProductSpace

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Linear growth of supporting vectors gives a quadratic bound on the potential. -/
lemma convex_quadratic_upper_of_subgradient_growth {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x y : E, (∀ z, φ x+inner ℝ y (z-x) ≤ φ z) → ‖y‖ ≤ K*(1+‖x‖)) :
    ∀ x : E, φ x ≤ (2*K)*‖x‖^2+(φ 0+K) := by
  have hφc : Continuous φ := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hae : ∀ᵐ x ∂(volume : Measure E), φ x ≤ (2*K)*‖x‖^2+(φ 0+K) := by
    filter_upwards [Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc volume] with x hx
    have ht := convex_gradient_tangent hc hx (0:E)
    simp only [zero_sub, inner_neg_right] at ht
    have hg := hb x (gradient φ x) (convex_gradient_tangent hc hx)
    have hi := real_inner_le_norm (gradient φ x) x
    have hp := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
    nlinarith [mul_nonneg hK.le (sq_nonneg (‖x‖-1))]
  have hd := (volume : Measure E).dense_of_ae hae
  have hcl : IsClosed {x : E | φ x ≤ (2*K)*‖x‖^2+(φ 0+K)} :=
    isClosed_le hφc (by fun_prop)
  have he : {x : E | φ x ≤ (2*K)*‖x‖^2+(φ 0+K)} = univ := by
    rw [← hcl.closure_eq]
    exact hd.closure_eq
  intro x
  change x ∈ {x : E | φ x ≤ (2*K)*‖x‖^2+(φ 0+K)}
  rw [he]
  trivial

/-- A quadratic upper bound on a finite conjugate gives a quadratic lower bound. -/
lemma quadratic_lower_of_conjugate_upper {φ : E → ℝ}
    (hdom : FenchelReal.domain φ = univ) {A B : ℝ} (hA : 0 < A)
    (hb : ∀ y : E, FenchelReal.conjugate φ y ≤ A*‖y‖^2+B) :
    ∀ x : E, (1/(4*A))*‖x‖^2-B ≤ φ x := by
  intro x
  let t : ℝ := 1/(2*A)
  have ht : 0 < t := by dsimp [t]; positivity
  have hf := FenchelReal.le_conjugate (φ := φ) (y := t • x)
    (hdom.symm ▸ mem_univ (t • x)) x
  have hh := hb (t • x)
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at hf
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hh
  have ht1 : A*t^2 = 1/(4*A) := by dsimp [t]; field_simp; ring
  have ht2 : t = 2*(1/(4*A)) := by dsimp [t]; field_simp; ring
  rw [mul_pow, ← mul_assoc, ht1] at hh
  nth_rw 1 [ht2] at hf
  linarith

variable {m : ℕ}

/-- Every weak convex transport from the Gaussian to a regular law has a
positive quadratic lower envelope, without smoothness of the transport. -/
theorem convex_transport_quadratic_lower
    {V φ : EuclideanSpace ℝ (Fin m) → ℝ} (hV : Regular V)
    (hc : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x))) :
    ∃ a B : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2-B ≤ φ x := by
  obtain ⟨π,hπ,hfst,hsnd,hR⟩ := convex_transport_graph hc
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume hlaw
  obtain ⟨hdom,hdual,_⟩ := WeakMongeAmpere.conjugate_graph_law hfst hsnd
    (withDensity_absolutelyContinuous _ _) (regular_density_support hV) hR
  have hψ := FenchelReal.conjugate_convex hdom
  obtain ⟨K,hK,hbound⟩ := reverse_convex_transport_subgradient_growth hV hψ hdual
  have hupper := convex_quadratic_upper_of_subgradient_growth hψ hK hbound
  refine ⟨1/(4*(2*K)),FenchelReal.conjugate φ 0+K,by positivity,?_⟩
  exact quadratic_lower_of_conjugate_upper hdom (by positivity) hupper

end Submission.Obl.Root
