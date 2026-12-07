import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseDensityCuts
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPureGrid

open MeasureTheory Set Filter
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

noncomputable section
set_option autoImplicit false

/-- The finite pure-density grid is fixed before the final slack. Its
positive decay exponent is therefore available when that slack is chosen. -/
theorem eventually_pure_grid {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {loss τ : ℝ} (hloss : 0 < loss) (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∃ Good : Fin (d.W k) → Set Incidence,
        (∀ w, MeasurableSet (Good w)) ∧
        (∀ w z, z ∈ Good w →
          ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
            d.g k w u (observation (d.B k w) (delta (d.N k) u) z) ≤
              ENNReal.ofReal (d.N k ^ (-d.f u+τ))) ∧
        worldMass d k (fun w => (Good w)ᶜ) ≤ ENNReal.ofReal (d.N k ^ (-c)) := by
  classical
  let grid := Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss
  let depth : grid → ℝ := Subtype.val
  have hdepth (i : grid) : depth i ∈ Icc (0 : ℝ) d.L :=
    Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds hd.2.2.2.1.le hloss i.property
  have hpb : pb d.N d.K d.L d.d S η d.W d.ω d.ν d.E d.P d.B d.f d.g d.G := hd
  obtain ⟨c,hc,hcuts⟩ := problem_eventually_coarse_density_cuts hpb hτ depth hdepth
  refine ⟨c,hc,?_⟩
  filter_upwards [hcuts] with k hk
  let bad := coarseDensityBad (d.N k) τ (d.B k) d.f depth (d.g k)
  refine ⟨fun w => (bad w)ᶜ,fun w => (hk.1 w).compl,?_,?_⟩
  · intro w z hz u hu
    exact (coarseDensityBad_good (d.N k) τ (d.B k) d.f depth (d.g k) w z hz ⟨u,hu⟩).2
  · simpa only [compl_compl,worldMass,bad,originalLaw,
      Submission.Obl.k4_balanced_native_packet_transport.UWE.Problem.incidenceMeasure] using hk.2

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPureGrid
