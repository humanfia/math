import Submission.Obl.Root.TransportSupportGrowth
import Submission.Obl.Root.FenchelBasic
import Submission.Lib.Brenier.ConvexGradientLaw

open Set MeasureTheory ProbabilityTheory InnerProductSpace

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A convex gradient carrying the Gaussian to a regular target has a linearly
bounded full subgradient graph, including singular points of its potential. -/
theorem convex_transport_subgradient_growth
    {V φ : E → ℝ} (hV : Regular V) (hc : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (stdGaussian E) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : E,
      (∀ z, φ x + inner ℝ y (z - x) ≤ φ z) → ‖y‖ ≤ K * (1 + ‖x‖) := by
  let G : E → E × E := fun x => (x, gradient φ x)
  have hG : Measurable G := measurable_id.prodMk
    (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient φ)
  let π := Measure.map G (stdGaussian E)
  let R : Set (E × E) := {p | ∀ z, φ p.1 + inner ℝ p.2 (z - p.1) ≤ φ z}
  have hfst : Measure.map Prod.fst π = stdGaussian E := by
    rw [Measure.map_map measurable_fst hG]
    exact Measure.map_id
  have hsnd : Measure.map Prod.snd π =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)) := by
    rw [Measure.map_map measurable_snd hG]
    exact hlaw
  have hmono : ∀ p ∈ R, ∀ q ∈ R, 0 ≤ inner ℝ (q.2 - p.2) (q.1 - p.1) := by
    intro p hp q hq
    have h1 := hp q.1
    have h2 := hq p.1
    simp only [inner_sub_left, inner_sub_right] at *
    linarith
  have hR : ∀ᵐ p ∂π, p ∈ R := by
    have hRc : IsClosed R := by
      have hφc : Continuous φ := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
      change IsClosed {p : E × E | ∀ z, φ p.1 + inner ℝ p.2 (z - p.1) ≤ φ z}
      simp only [setOf_forall]
      apply isClosed_iInter
      intro z
      apply isClosed_le _ continuous_const
      exact (hφc.comp continuous_fst).add
        (continuous_snd.inner (continuous_const.sub continuous_fst))
    apply (ae_map_iff hG.aemeasurable hRc.measurableSet).2
    have hd : ∀ᵐ x ∂stdGaussian E, DifferentiableAt ℝ φ x := by
      apply Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume.ae_le
      exact Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hc volume
    filter_upwards [hd] with x hx z
    exact convex_gradient_tangent hc hx z
  obtain ⟨K, hK, hb⟩ := gaussian_regular_monotone_growth hV hfst hsnd hR hmono
  exact ⟨K, hK, fun x y hxy => hb (x,y) hxy⟩

/-- The totalized gradient inherits the same linear bound at every point. -/
theorem convex_transport_gradient_growth
    {V φ : E → ℝ} (hV : Regular V) (hc : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (stdGaussian E) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : E, ‖gradient φ x‖ ≤ K * (1 + ‖x‖) := by
  obtain ⟨K, hK, hb⟩ := convex_transport_subgradient_growth hV hc hlaw
  refine ⟨K, hK, fun x => ?_⟩
  by_cases hd : DifferentiableAt ℝ φ x
  · exact hb x (gradient φ x) (convex_gradient_tangent hc hd)
  · rw [gradient_eq_zero_of_not_differentiableAt hd, norm_zero]
    positivity

end Submission.Obl.Root
