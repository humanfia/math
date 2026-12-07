import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_point_separates_basin_from_equator
import Submission.Obl.repelling_equator_orbit_meets_basin
import Submission.Obl.equator_julia_point_separates_forward_image
import Submission.Obl.equator_fatou_free_points_accumulate
import Submission.Obl.repelling_equator_analytic_chart.FirstReturn
set_option linter.unusedVariables false

/-!
# `Submission.repelling_equator_analytic_chart`

The glue of a four-part split (see `.lot` notes and the split's `PROOF.md`).

* `parabolic_point_separates_basin_from_equator`: the parabolic point separates the
  characteristic Fatou component from the repelling equator inside the filled Julia set.
* `repelling_equator_orbit_meets_basin`: an iterate `f^(10k)` of some equator point lies in
  the characteristic component.
* `equator_julia_point_separates_forward_image`: a Fatou-free equator point `Ψ x` cuts the
  parabolic point from `Ψ (x + 1)` in the filled Julia set.
* `equator_fatou_free_points_accumulate`: Fatou-free equator points accumulate at finite
  parameters arbitrarily far left.

The first two force the extended equator `t ↦ f^(10k) (Ψ t)` back through the parabolic
point. Taking its first return, the last two place a set of equator points with finite
accumulation points on the regular analytic arc of the return. The analytic chart of
`Chart.lean` then straightens that arc
(`Submission.Obl.repelling_equator_analytic_chart.chart_of_children`).
-/

theorem Submission.repelling_equator_analytic_chart : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ z ∧ deriv σ z ≠ 0 ∧ ∃ x₀ : ℝ, x₀ < -R ∧ (∀ x : ℝ, x < x₀ → (σ (Ψ (x : ℂ))).im = 0) := by
  intro c z Φ Ψ U R hnonreal hinj hfix hperiod hd1 hd2 htend hcut hA hRep hheight hK
  exact Submission.Obl.repelling_equator_analytic_chart.chart_of_children hinj hfix hRep hK
    (Submission.parabolic_point_separates_basin_from_equator c z Φ Ψ U R
      hnonreal hinj hfix hperiod hd1 hd2 htend hcut hA hRep hheight hK)
    (Submission.repelling_equator_orbit_meets_basin c z Φ Ψ U R
      hnonreal hinj hfix hperiod hd1 hd2 htend hcut hA hRep hheight hK)
    (Submission.equator_julia_point_separates_forward_image c z Φ Ψ U R
      hnonreal hinj hfix hperiod hd1 hd2 htend hcut hA hRep hheight hK)
    (Submission.equator_fatou_free_points_accumulate c z Φ Ψ U R
      hnonreal hinj hfix hperiod hd1 hd2 htend hcut hA hRep hheight hK)
