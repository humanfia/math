import Submission.Obl.Root.ReverseGrowthBounds
import Submission.Obl.Root.ConvexTransportGraph

open Set MeasureTheory ProbabilityTheory InnerProductSpace

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

lemma regular_density_finite {V : E → ℝ} (hV : Regular V) :
    IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (density V x))) := by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => (Real.exp_pos _).le)).mp hV.2.1.hasFiniteIntegral).ne

lemma regular_density_support {V : E → ℝ} (hV : Regular V) :
    (volume.withDensity (fun x => ENNReal.ofReal (density V x))).support = univ := by
  have hab : (volume : Measure E) ≪
      volume.withDensity (fun x => ENNReal.ofReal (density V x)) :=
    withDensity_absolutelyContinuous'
      (Real.continuous_exp.comp hV.1.1.continuous.neg).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  haveI := hab.isOpenPosMeasure
  exact Measure.support_eq_univ

/-- The reverse monotone coupling has the same qualitative linear growth bound. -/
theorem regular_gaussian_monotone_growth
    {V : E → ℝ} (hV : Regular V)
    {π : Measure (E × E)}
    (hfst : Measure.map Prod.fst π =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    (hsnd : Measure.map Prod.snd π = stdGaussian E)
    {R : Set (E × E)} (hR : ∀ᵐ p ∂π, p ∈ R)
    (hmono : ∀ p ∈ R, ∀ q ∈ R, 0 ≤ inner ℝ (q.2-p.2) (q.1-p.1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ R, ‖p.2‖ ≤ K*(1+‖p.1‖) := by
  haveI := regular_density_finite hV
  obtain ⟨b,c,hb,hc,hball⟩ := regular_density_ball_lower_bound hV
  obtain ⟨C,hC,htail⟩ := gaussian_norm_tail_bound m
  exact monotone_support_linear_growth hfst hsnd hR hmono (by norm_num) hb.le hc hC hball htail

/-- All supporting vectors of a convex transport from a regular law to the
Gaussian grow at most linearly. -/
theorem reverse_convex_transport_subgradient_growth
    {V ψ : E → ℝ} (hV : Regular V) (hc : ConvexOn ℝ univ ψ)
    (hlaw : Measure.map (gradient ψ)
      (volume.withDensity (fun x => ENNReal.ofReal (density V x))) = stdGaussian E) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : E,
      (∀ z, ψ x+inner ℝ y (z-x) ≤ ψ z) → ‖y‖ ≤ K*(1+‖x‖) := by
  haveI := regular_density_finite hV
  obtain ⟨π,hπ,hfst,hsnd,hR⟩ := convex_transport_graph hc
    (withDensity_absolutelyContinuous _ _) hlaw
  obtain ⟨K,hK,hbound⟩ := regular_gaussian_monotone_growth hV hfst hsnd hR
    (fun _ hp _ hq => supporting_relation_monotone hp hq)
  exact ⟨K,hK,fun x y hxy => hbound (x,y) hxy⟩

end Submission.Obl.Root
