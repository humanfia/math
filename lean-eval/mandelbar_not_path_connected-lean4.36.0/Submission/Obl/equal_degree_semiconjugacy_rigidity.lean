import Submission.Port.RealIrreducible
import Submission.Obl.equal_degree_semiconjugacy_rigidity.Symmetry
set_option linter.unusedVariables false

/-!
# `Submission.equal_degree_semiconjugacy_rigidity`

Equal-degree semiconjugacies to centered monic polynomials are proportional:
a degree comparison proves this without a polynomial decomposition theorem.
Apply this first to the tenth iterates, then to their commuting quartic
second iterates. Comparing the quartic coefficients forces `c ^ 3` to be real.
The proof establishes the conclusion without the critical-orbit hypothesis.
-/

theorem Submission.equal_degree_semiconjugacy_rigidity : ∀ c : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → ∀ P Q₁ Q₂ : Polynomial ℂ, 0 < Polynomial.natDegree Q₁ → Polynomial.natDegree Q₁ = Polynomial.natDegree Q₂ → (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (Polynomial.eval w Q₁) = Polynomial.eval (Polynomial.eval w P) Q₁) → (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (Polynomial.eval w Q₂) = Polynomial.eval (Polynomial.eval w P) Q₂) → Complex.im (c ^ 3) = 0 := by
  intro c _ P Q₁ Q₂ hm hd h₁ h₂
  apply Submission.Obl.equal_degree_semiconjugacy_rigidity.symmetry_of_return_semiconjugacies
    c P Q₁ Q₂ hm hd
  · apply Polynomial.funext
    intro w
    simpa only [Polynomial.eval_comp,
      Submission.Obl.equal_degree_semiconjugacy_rigidity.eval_returnPoly] using h₁ w
  · apply Polynomial.funext
    intro w
    simpa only [Polynomial.eval_comp,
      Submission.Obl.equal_degree_semiconjugacy_rigidity.eval_returnPoly] using h₂ w
