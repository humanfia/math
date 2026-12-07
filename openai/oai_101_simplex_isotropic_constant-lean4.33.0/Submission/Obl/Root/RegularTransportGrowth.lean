import Submission.Obl.Root.TransportQuadraticGrowth

open Set MeasureTheory InnerProductSpace

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Linear growth holds between any two regular densities. -/
theorem regular_transport_subgradient_growth
    {U V φ : E → ℝ} (hU : Regular U) (hV : Regular V) (hcφ : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : E,
      (∀ z, φ x+inner ℝ y (z-x) ≤ φ z) → ‖y‖ ≤ K*(1+‖x‖) := by
  haveI := regular_density_finite hU
  haveI := regular_density_finite hV
  obtain ⟨π,hπ,hfst,hsnd,hR⟩ := convex_transport_graph hcφ
    (withDensity_absolutelyContinuous _ _) hlaw
  obtain ⟨b,c,hb,hc,hball⟩ := regular_density_ball_lower_bound hU
  obtain ⟨a,C,ha,hC,htail⟩ := regular_density_gaussian_tail hV
  obtain ⟨K,hK,hbound⟩ := monotone_support_linear_growth hfst hsnd hR
    (fun _ hp _ hq => supporting_relation_monotone hp hq) ha hb.le hc hC hball htail
  exact ⟨K,hK,fun x y hxy => hbound (x,y) hxy⟩

/-- Finite convex transports between regular densities have a positive quadratic
lower envelope, derived from growth of the exact conjugate transport. -/
theorem regular_transport_quadratic_lower
    {U V φ : E → ℝ} (hU : Regular U) (hV : Regular V) (hcφ : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x))) :
    ∃ a B : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2-B ≤ φ x := by
  haveI := regular_density_finite hU
  obtain ⟨π,hπ,hfst,hsnd,hR⟩ := convex_transport_graph hcφ
    (withDensity_absolutelyContinuous _ _) hlaw
  obtain ⟨hdom,hdual,_⟩ := WeakMongeAmpere.conjugate_graph_law hfst hsnd
    (withDensity_absolutelyContinuous _ _) (regular_density_support hV) hR
  have hψ := FenchelReal.conjugate_convex hdom
  obtain ⟨K,hK,hbound⟩ := regular_transport_subgradient_growth hV hU hψ hdual
  have hupper := convex_quadratic_upper_of_subgradient_growth hψ hK hbound
  refine ⟨1/(4*(2*K)),FenchelReal.conjugate φ 0+K,by positivity,?_⟩
  exact quadratic_lower_of_conjugate_upper hdom (by positivity) hupper

end Submission.Obl.Root
