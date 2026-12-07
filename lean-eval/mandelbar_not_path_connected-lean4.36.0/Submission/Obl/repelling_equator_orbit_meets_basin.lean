import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.repelling_equator_orbit_meets_basin.ChainAssembly
import Submission.Obl.repelling_equator_orbit_meets_basin.AccessAssembly
import Submission.Obl.parabolic_point_separates_basin_from_equator
import Submission.Obl.repelling_equator_orbit_meets_basin.PeriodicAngles
import Submission.Obl.repelling_equator_orbit_meets_basin.AntiholomorphicAngles
import Submission.Obl.repelling_equator_orbit_meets_basin.SectorAlgebra
import Submission.Obl.repelling_equator_orbit_meets_basin.SectorCritical
import Submission.Obl.repelling_equator_orbit_meets_basin.CircularAccess
import Submission.Obl.repelling_equator_orbit_meets_basin.FixedRayBound
import Submission.Obl.equator_fatou_free_points_accumulate
set_option linter.unusedVariables false

/-!
# `Submission.repelling_equator_orbit_meets_basin`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.repelling_equator_orbit_meets_basin`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/repelling_equator_orbit_meets_basin/`
belong to this obligation.
-/

theorem Submission.repelling_equator_orbit_meets_basin : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * k) (Ψ (x : ℂ)) ∈ connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c := by
  intro c z Φ Ψ U R hns hi hz hper hd1 hd2 ht hcut hΦ hΨ hheight hb
  have hsep := Submission.parabolic_point_separates_basin_from_equator c z Φ Ψ U R
    hns hi hz hper hd1 hd2 ht hcut hΦ hΨ hheight hb
  have hacc := Submission.equator_fatou_free_points_accumulate c z Φ Ψ U R
    hns hi hz hper hd1 hd2 ht hcut hΦ hΨ hheight hb
  obtain ⟨hΨd, hΨi, hΨe, hΨt⟩ := hΨ
  apply Submission.Obl.repelling_equator_orbit_meets_basin.orbit_meets_basin_of_separation_and_accumulation
    hi hz hper hd1 hd2 ht hΨd hΨi hΨe hΨt hb
  · simpa only [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap,
      Submission.Obl.parabolic_basin_jordan_boundary.filledJulia] using hsep
  · simpa only [Submission.Obl.parabolic_basin_jordan_boundary.filledJulia] using hacc
