import Submission.Obl.Root.TransportGrowthBounds
import Submission.Obl.Root.StrongPotentialTails
import Submission.Obl.Root.GaussianBallLower

open Set MeasureTheory ProbabilityTheory InnerProductSpace

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Monotone couplings between a Gaussian and a regular target have support of
at most linear growth, without any initial transport regularity. -/
theorem gaussian_regular_monotone_growth
    {V : E → ℝ} (hV : Regular V)
    {π : Measure (E × E)} [IsFiniteMeasure π]
    (hfst : Measure.map Prod.fst π = stdGaussian E)
    (hsnd : Measure.map Prod.snd π =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {R : Set (E × E)} (hR : ∀ᵐ p ∂π, p ∈ R)
    (hmono : ∀ p ∈ R, ∀ q ∈ R, 0 ≤ inner ℝ (q.2 - p.2) (q.1 - p.1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ R, ‖p.2‖ ≤ K * (1 + ‖p.1‖) := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (density V x))
  haveI : IsFiniteMeasure ν := by
    change IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    rw [← hsnd]
    infer_instance
  obtain ⟨c, hc, hball⟩ := gaussian_ball_lower_bound m
  obtain ⟨a, C, ha, hC, htail⟩ := regular_density_gaussian_tail hV
  exact monotone_support_linear_growth hfst hsnd hR hmono ha (by norm_num) hc hC hball htail

end Submission.Obl.Root
