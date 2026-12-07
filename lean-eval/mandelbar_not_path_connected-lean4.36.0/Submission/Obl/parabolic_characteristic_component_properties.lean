import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_characteristic_component_properties.Immediate
set_option linter.unusedVariables false

/-!
# The characteristic parabolic component

An attracting Fatou coordinate supplies an immediate component. If its return map were
unramified, covering lifts would extend the inverse coordinate to arbitrarily large
half-planes while remaining bounded, contradicting Cauchy's derivative estimate.
A critical point in this component and the exact period identify it with the component
containing the critical value. Escape bounds and the growth of the second derivative
of the iterates give boundedness and the asserted frontier point.
-/

theorem Submission.parabolic_characteristic_component_properties : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∃ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c ∧ (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) := by
  intro c z h_inj h_fix h_per h_d1 h_d2 h_tend
  let U := connectedComponentIn (interior
    (Submission.Obl.parabolic_characteristic_component_properties.basin
      (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z)) c
  refine ⟨U, ?_, ?_⟩
  · exact congrArg (fun S => connectedComponentIn (interior S) c)
      (Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap c z)
  · exact Submission.Obl.parabolic_characteristic_component_properties.component_properties_of_return_mem
      h_inj h_fix h_d1 h_d2 h_tend
      (Submission.Obl.parabolic_characteristic_component_properties.critical_value_return_mem
        h_inj h_fix h_per h_d1 h_d2 h_tend)
