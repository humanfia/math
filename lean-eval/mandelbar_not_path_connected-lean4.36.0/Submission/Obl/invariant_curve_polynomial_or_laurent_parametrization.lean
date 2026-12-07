import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.PolynomialInjectivity
set_option linter.unusedVariables false

/-!
# Polynomial or Laurent parametrization of an invariant curve

A finite trace argument gives a rational function-field parameter. The finite set of
places at infinity then yields the polynomial or Laurent alternative. In the polynomial
case, integrality gives affine coverage and a rational inverse gives generic injectivity.
-/

theorem Submission.invariant_curve_polynomial_or_laurent_parametrization : ∀ (F G : Polynomial ℂ) (R₀ : Polynomial (Polynomial ℂ)), 2 ≤ Polynomial.natDegree F → Polynomial.natDegree G = Polynomial.natDegree F → Irreducible R₀ → 0 < Polynomial.natDegree R₀ → (∀ u v : ℂ, Polynomial.evalEval u v R₀ = 0 → Polynomial.evalEval (Polynomial.eval u F) (Polynomial.eval v G) R₀ = 0) → (∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Polynomial.natDegree Q₁ ∧ Polynomial.comp F Q₁ = Polynomial.comp Q₁ P ∧ Polynomial.comp G Q₂ = Polynomial.comp Q₂ P ∧ (∀ u v : ℂ, Polynomial.evalEval u v R₀ = 0 → ∃ t : ℂ, Polynomial.eval t Q₁ = u ∧ Polynomial.eval t Q₂ = v) ∧ ∃ T : Finset ℂ, ∀ s t : ℂ, s ∉ T → t ∉ T → Polynomial.eval s Q₁ = Polynomial.eval t Q₁ → Polynomial.eval s Q₂ = Polynomial.eval t Q₂ → s = t) ∨ ∃ (A : Polynomial ℂ) (m : ℕ) (a : ℂ) (k : ℤ), a ≠ 0 ∧ k ≠ 0 ∧ (∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ Polynomial.eval s A / s ^ m ≠ Polynomial.eval t A / t ^ m) ∧ ∀ t : ℂ, t ≠ 0 → Polynomial.eval (Polynomial.eval t A / t ^ m) F = Polynomial.eval (a * t ^ k) A / (a * t ^ k) ^ m := by
  intro F G R₀ hF hG hirr hR hinv
  exact Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.invariant_curve_dichotomy
    F G R₀ hF hG hirr hR hinv
