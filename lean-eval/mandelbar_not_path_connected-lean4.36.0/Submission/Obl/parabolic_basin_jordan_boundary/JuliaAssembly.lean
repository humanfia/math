import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.ExternalChart
import Submission.Obl.parabolic_basin_jordan_boundary.PullbackShrinking
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaULC

/-!
# The Julia set is a uniformly locally connected continuum

The Böttcher chart of the basin of infinity, together with the uniform shrinking of
connected pullbacks near and away from the parabolic cycle, makes every external ray land
uniformly; the Julia set is then a continuous image of an interval.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

theorem julia_frontier_ulc {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    IsPreconnected (frontier (filledJulia c)) ∧
    ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ frontier (filledJulia c), ∃ Λ ⊆ frontier (filledJulia c),
      IsCompact Λ ∧ IsPreconnected Λ ∧ frontier (filledJulia c) ∩ closedBall g ρ ⊆ Λ ∧
      Λ ⊆ closedBall g η := by
  obtain ⟨Ψ, hΨc, hΨK, hΨsurj, hΨf, hΨnear, hΨfar⟩ :=
    exists_external_chart hinj hfix hper hd hd2 ht
  exact julia_ulc_of_chart hΨc hΨK hΨf hΨnear hΨsurj hΨfar
    (parabolic_pullbacks_shrink hinj hfix hper hd hd2 ht)
    (offcycle_pullbacks_shrink hinj hfix hper hd hd2 ht)

end Submission.Obl.parabolic_basin_jordan_boundary
