import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_boundary_unbranched
import Submission.Obl.parabolic_basin_jordan_boundary
import Submission.Obl.parabolic_basin_covering_of_jordan
set_option linter.unusedVariables false

/-!
# `Submission.parabolic_basin_boundary_dynamics`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.parabolic_basin_boundary_dynamics`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/parabolic_basin_boundary_dynamics/`
belong to this obligation.
-/

theorem Submission.parabolic_basin_boundary_dynamics : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (frontier U) (frontier U) ∧ (∀ n : ℕ, ∀ w : ℂ, w ∈ frontier U → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n)) w ≠ 0) ∧ (∀ V : Set ℂ, IsOpen V → z ∈ V → ∀ x : ℂ, x ∈ frontier U → ∃ n : ℕ, ∃ y : ℂ, y ∈ V ∩ frontier U ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) y = x) := by
  intro c z hcritical hperiod hminimal hderiv hsecond hconverges U hU hgeometry
  obtain ⟨hfrontier, hnoncritical⟩ :=
    Submission.parabolic_basin_boundary_unbranched c z U hU
      hgeometry.1 hgeometry.2.2.2.2.2
  have hjordan := Submission.parabolic_basin_jordan_boundary
    c z hcritical hperiod hminimal hderiv hsecond hconverges U hU hgeometry
  refine ⟨hfrontier, hnoncritical, ?_⟩
  exact Submission.parabolic_basin_covering_of_jordan
    c z hcritical hperiod hminimal hderiv hsecond hconverges U hU hgeometry
    hjordan hfrontier hnoncritical
