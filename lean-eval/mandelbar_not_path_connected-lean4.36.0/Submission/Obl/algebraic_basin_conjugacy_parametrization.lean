import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.equal_degree_semiconjugacy_rigidity
import Submission.Obl.analytic_graph_irreducible_invariant_curve
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
import Submission.Obl.tantibar_return_no_laurent_semiconjugacy
set_option linter.unusedVariables false

/-!
# `Submission.algebraic_basin_conjugacy_parametrization`

Glue of the split of o025. With `F = returnPoly c` and `G = returnPoly (conj c)`
(o007, `eval_returnPoly`):

1. `analytic_graph_irreducible_invariant_curve` turns `R` into an irreducible
   `(F × G)`-invariant curve `R₀` through the graph of `E`;
2. `invariant_curve_polynomial_or_laurent_parametrization` parametrizes it by
   polynomials, or gives a Laurent semiconjugacy of `F`;
3. `tantibar_return_no_laurent_semiconjugacy` refutes the Laurent case.
-/

namespace Submission.Obl.algebraic_basin_conjugacy_parametrization

open Submission.Obl.equal_degree_semiconjugacy_rigidity

/-- A polynomial semiconjugacy of `returnPoly c`, evaluated pointwise. -/
lemma iterate_eval_of_comp (c : ℂ) (P Q : Polynomial ℂ)
    (h : (returnPoly c).comp Q = Q.comp P) (w : ℂ) :
    Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 (Q.eval w) = Q.eval (P.eval w) := by
  rw [← eval_returnPoly, ← Polynomial.eval_comp, h, Polynomial.eval_comp]

end Submission.Obl.algebraic_basin_conjugacy_parametrization

open Submission.Obl.equal_degree_semiconjugacy_rigidity
  Submission.Obl.algebraic_basin_conjugacy_parametrization in
theorem Submission.algebraic_basin_conjugacy_parametrization : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ E : OpenPartialHomeomorph ℂ ℂ, (closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = (starRingEnd ℂ) '' E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E w) E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E.symm w) E.target ∧ (fun w : ℂ => E w) '' U = (starRingEnd ℂ) '' U ∧ E z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ E.source → starRingEnd ℂ (E (starRingEnd ℂ (E w))) = w) ∧ (∀ w : ℂ, w ∈ U → E (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (E w))) → ∀ R : Polynomial (Polynomial ℂ), R ≠ 0 → (∀ w : ℂ, w ∈ E.source → Polynomial.evalEval w (E w) R = 0) → ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Polynomial.natDegree Q₁ ∧ (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 (Polynomial.eval w Q₁) = Polynomial.eval (Polynomial.eval w P) Q₁) ∧ (∀ w : ℂ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (Polynomial.eval w Q₂) = Polynomial.eval (Polynomial.eval w P) Q₂) ∧ (∀ w : ℂ, w ∈ E.source → ∃ t : ℂ, Polynomial.eval t Q₁ = w ∧ Polynomial.eval t Q₂ = E w) ∧ ∃ T : Finset ℂ, ∀ s t : ℂ, s ∉ T → t ∉ T → Polynomial.eval s Q₁ = Polynomial.eval t Q₁ → Polynomial.eval s Q₂ = Polynomial.eval t Q₂ → s = t := by
  intro c z hinj _ _ _ _ _ U _ hUp E hE R hR hRE
  obtain ⟨hcU, hUo, -, -, -, hmaps⟩ := hUp
  obtain ⟨hcl, hSc, -, hEan, -, -, -, -, hconj⟩ := hE
  have hUS : U ⊆ E.source := subset_closure.trans hcl
  have hUinf : U.Infinite := infinite_of_mem_nhds c (hUo.mem_nhds hcU)
  obtain ⟨R₀, hirr, hdeg, hR₀E, hR₀inv⟩ :=
    Submission.analytic_graph_irreducible_invariant_curve (returnPoly c)
      (returnPoly (starRingEnd ℂ c)) E.source U (fun w => E w) R E.open_source hSc hUinf hUS
      (fun w hw => by rw [eval_returnPoly]; exact hmaps hw) hEan
      (fun w hw => by
        simp only [eval_returnPoly]
        exact hconj w hw)
      hR hRE
  rcases Submission.invariant_curve_polynomial_or_laurent_parametrization (returnPoly c)
      (returnPoly (starRingEnd ℂ c)) R₀ (by rw [natDegree_returnPoly]; norm_num)
      (by rw [natDegree_returnPoly, natDegree_returnPoly]) hirr hdeg hR₀inv with
    ⟨P, Q₁, Q₂, hQ₁, h₁, h₂, hcov, T, hT⟩ | ⟨A, m, a, k, ha, hk, hnc, hL⟩
  · exact ⟨P, Q₁, Q₂, hQ₁, iterate_eval_of_comp c P Q₁ h₁,
      iterate_eval_of_comp (starRingEnd ℂ c) P Q₂ h₂,
      fun w hw => hcov w (E w) (hR₀E w hw), T, hT⟩
  · exact absurd (fun t ht => by rw [← eval_returnPoly]; exact hL t ht)
      (Submission.tantibar_return_no_laurent_semiconjugacy c hinj A m a k ha hk hnc)
