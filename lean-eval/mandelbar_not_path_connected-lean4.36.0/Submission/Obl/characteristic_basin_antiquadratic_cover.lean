import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.characteristic_basin_antiquadratic_cover.Connectivity
set_option linter.unusedVariables false

/-!
# Analytic double-cover model of the characteristic basin

An absorbing reciprocal-coordinate petal proves simple connectivity by preimage
exhaustion. The first four steps form an unbranched covering of the full quadratic
preimage of the basin. Riemann maps and a holomorphic square root then give the
conjugate-square normal form.
-/

open Submission.Obl.characteristic_basin_antiquadratic_cover
open Submission.Obl.parabolic_characteristic_component_properties

theorem Submission.characteristic_basin_antiquadratic_cover : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ P : Set ℂ, (Set.Nonempty P ∧ P ⊆ U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) P P) → ∃ a b : OpenPartialHomeomorph ℂ ℂ, (c ∈ U ∧ a.source = U ∧ a.target = Metric.ball (0 : ℂ) 1 ∧ AnalyticOnNhd ℂ (fun w : ℂ => a w) a.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => a.symm w) a.target ∧ b.source = U ∧ b.target = Metric.ball (0 : ℂ) 1 ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ b c = 0 ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w : ℂ, w ∈ U → b ((Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) w) = (starRingEnd ℂ (a w)) ^ 2)) := by
  intro c z hi hz hper hd1 hd2 ht U hU hprops P hP
  obtain ⟨hc, hUo, hUc, hUb, hzU, hmap⟩ := hprops
  obtain ⟨hPn, hPU, hTP⟩ := hP
  have hne : U ≠ Set.univ := by
    intro he
    exact NormedSpace.unbounded_univ ℂ ℂ (he ▸ hUb)
  have hU' : U = connectedComponentIn (interior (basin (returnMap c) z)) c := by
    simpa only [basin_returnMap] using hU
  have hsc := characteristic_basin_simplyConnected hz hd1 hd2 hU'
    hc hUo hUc hne hzU hmap
  exact cover_of_fourth_bijOn hUo hsc hne hc
    (fourth_bijective_of_simplyConnected hz hper hU' hUo hUc hsc hne hc hPn hPU hTP)
