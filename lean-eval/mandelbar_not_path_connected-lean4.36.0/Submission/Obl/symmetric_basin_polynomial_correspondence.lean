import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.symmetric_basin_polynomial_correspondence.LiftEndgame
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PolynomialLift
set_option linter.unusedVariables false

/-!
# `Submission.symmetric_basin_polynomial_correspondence`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.symmetric_basin_polynomial_correspondence`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/symmetric_basin_polynomial_correspondence/`
belong to this obligation.
-/

theorem Submission.symmetric_basin_polynomial_correspondence : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ E : OpenPartialHomeomorph ℂ ℂ, (closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = (starRingEnd ℂ) '' E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E w) E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E.symm w) E.target ∧ (fun w : ℂ => E w) '' U = (starRingEnd ℂ) '' U ∧ E z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ E.source → starRingEnd ℂ (E (starRingEnd ℂ (E w))) = w) ∧ (∀ w : ℂ, w ∈ U → E (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (E w))) → ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Polynomial.natDegree Q₁ ∧ Polynomial.natDegree Q₁ = Polynomial.natDegree Q₂ ∧ (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 (Polynomial.eval w Q₁) = Polynomial.eval (Polynomial.eval w P) Q₁) ∧ (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (Polynomial.eval w Q₂) = Polynomial.eval (Polynomial.eval w P) Q₂) := by
  intro c z hinj hperiod hminimal hderiv hderiv2 hconv U hUdef hU E hE
  have h : Submission.Obl.symmetric_basin_polynomial_correspondence.BasinConjugacy c z U E :=
    ⟨hinj, hperiod, hminimal, hderiv, hderiv2, hconv, hUdef, hU, hE⟩
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ := hU
  obtain ⟨hclU, hSc, hEt, hEa, hEsa, hEU, hEz, hEi, hEc⟩ := hE
  obtain ⟨H, p, q, hH, hp, hq, hpne, hpH, hqH, hgraph⟩ :=
    Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.exists_basin_polynomial_lift
      c z U E.source (fun w => E w) hinj hperiod hderiv hderiv2
      hUo hzU E.open_source hSc hclU hEa hEc
  exact h.witnesses_of_entire_polynomial_lift H hH p q hp hq hpne hpH hqH hgraph
