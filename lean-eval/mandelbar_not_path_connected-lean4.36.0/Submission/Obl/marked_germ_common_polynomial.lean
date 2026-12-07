import Submission.Port.RealIrreducible
import Submission.Obl.marked_germ_immediate_basin
import Submission.Obl.parabolic_basin_neighborhood_extension
import Submission.Obl.symmetric_basin_polynomial_correspondence

set_option linter.unusedVariables false

theorem Submission.marked_germ_common_polynomial : ∀ (c z : ℂ) (h : ℂ → ℂ), Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → AnalyticAt ℂ h z → deriv h z ≠ 0 → h z = starRingEnd ℂ z → Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) → (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c))) → ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Polynomial.natDegree Q₁ ∧ Polynomial.natDegree Q₁ = Polynomial.natDegree Q₂ ∧ (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (Polynomial.eval w Q₁) = Polynomial.eval (Polynomial.eval w P) Q₁) ∧ (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (Polynomial.eval w Q₂) = Polynomial.eval (Polynomial.eval w P) Q₂) := by
  intro c z h hinj hfix hperiod hderiv hsecond hlim hh hderivne hz hconj hmark
  obtain ⟨U, hU, hbasin, e, he, he_germ⟩ :=
    Submission.marked_germ_immediate_basin c z h
      hinj hfix hperiod hderiv hsecond hlim hh hderivne hz hconj hmark
  obtain ⟨E, hE, hE_basin, hE_germ⟩ :=
    Submission.parabolic_basin_neighborhood_extension c z
      hinj hfix hperiod hderiv hsecond hlim U hU hbasin e he
  exact Submission.symmetric_basin_polynomial_correspondence c z
    hinj hfix hperiod hderiv hsecond hlim U hU hbasin E hE
