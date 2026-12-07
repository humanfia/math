import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_point_separates_basin_from_equator.Basic
import Submission.Obl.parabolic_point_separates_basin_from_equator.Repelling
import Submission.Obl.parabolic_point_separates_basin_from_equator.FilledTopology
import Submission.Obl.parabolic_point_separates_basin_from_equator.Reduction
import Submission.Obl.parabolic_point_separates_basin_from_equator.Arc
import Submission.Obl.parabolic_point_separates_basin_from_equator.LocalConnectivity
import Submission.Obl.parabolic_point_separates_basin_from_equator.AccessPair
import Submission.Obl.parabolic_point_separates_basin_from_equator.StripSeparation
set_option linter.unusedVariables false

/-!
# `Submission.parabolic_point_separates_basin_from_equator`

An attracting inverse-coordinate ray avoids each fixed-height strip in the
repelling coordinate. A compact bypass avoiding the parabolic point would then
join opposite escaping sides of a bounded repelling quadrant in two different
complements. The connected-overlap obstruction rules out that bypass.
-/

theorem Submission.parabolic_point_separates_basin_from_equator : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} → IsPreconnected C → (∃ w : ℂ, w ∈ C ∧ w ∈ connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c) → (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C := by
  intro c z Φ Ψ U R hnonreal hi hz hp hd hd2 ht hcut hA hRep hheight hE
  obtain ⟨hc, hconn, hsub⟩ :=
    Obl.parabolic_point_separates_basin_from_equator.characteristic_properties
      hi hz hp hd hd2 ht
  have hzC := Obl.parabolic_point_separates_basin_from_equator.characteristic_avoids_parabolic
    hz hd hd2
  have heqK : Obl.parabolic_point_separates_basin_from_equator.equator Ψ R ⊆
      Obl.parabolic_point_separates_basin_from_equator.filled c := by
    rintro w ⟨x, hx, rfl⟩
    exact hE x hx
  rcases hA with ⟨hUo, hUc, hUm, hUt, hΦd, hΦi, hΦeq, hcover, hcrit⟩
  have hUchar :=
    Obl.parabolic_point_separates_basin_from_equator.attracting_region_subset_characteristic
      hi hz hp hd hd2 ht hUo hUc hUt hcrit
  obtain ⟨A, ρ, hρc, hρi, hρU, hρne, hρstep, hρt⟩ :=
    Obl.parabolic_point_separates_basin_from_equator.exists_attracting_real_ray
      hz hUo hΦd hΦi hUm hUt hΦeq hcover
  let x : ℝ := -R - 4
  have hx : x < -R := by dsimp [x]; linarith
  apply (Obl.parabolic_point_separates_basin_from_equator.separation_iff_one_equator_point_excluded
    hc hzC hRep.1 hRep.2.1 hRep.2.2.2 heqK hx).mpr
  exact Obl.parabolic_point_separates_basin_from_equator.equator_excluded_of_attracting_ray
    hRep.1 hRep.2.1 hRep.2.2.2 hRep.2.2.1 hE (by dsimp [x]; linarith)
    hρc hρi hρt hρstep (fun t ht => hUchar (hρU ht)) hc hconn hsub
    (Obl.parabolic_point_separates_basin_from_equator.locallyConnectedSpace_filled
      hi hz hp hd hd2 ht)
