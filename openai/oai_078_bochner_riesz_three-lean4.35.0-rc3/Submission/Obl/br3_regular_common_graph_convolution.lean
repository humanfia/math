import Mathlib
import ChallengeDeps
import Submission.Obl.br3_regular_common_graph_convolution.RegularInput
set_option linter.unusedVariables false

/-!
# `Submission.br3_regular_common_graph_convolution`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_regular_common_graph_convolution`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_regular_common_graph_convolution/`
belong to this obligation.
-/

theorem Submission.br3_regular_common_graph_convolution : ∀ η : ℝ, 0 < η → ∃ R : ℕ, ∀ r : ℕ, 0 < r → R ≤ r → ∀ K : ℕ, 0 < K → ∀ τ : ℝ, 0 < τ → ∃ e D : ℝ, 0 < e ∧ e ≤ τ ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ c ∈ C, ∃ H : Finset (ℝ × ℝ), H ⊆ A.product B ∧ δ^e*A.card*B.card ≤ (H.card : ℝ) ∧ ((H.image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card : ℝ) < δ^(-e)*A.card) → ∃ B' C' : Finset ℝ, B' ⊆ B ∧ C' ⊆ C ∧ B'.Nonempty ∧ C'.Nonempty ∧ δ^η*B.card ≤ (B'.card : ℝ) ∧ δ^(η+τ)*C.card ≤ (C'.card : ℝ) ∧ (∀ k : ℕ, ∀ x ∈ B', ∀ y ∈ B', (B'.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card = (B'.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) ∧ ∀ c₀ ∈ C', ∀ c : Fin K → ℝ, (∀ i, c i ∈ C') → ∃ X S : Finset ℤ, ∃ ν : ℤ → ℝ, X.Nonempty ∧ (X.card : ℝ) ≤ δ^(-τ)*A.card ∧ (∀ x ∈ X, |(x : ℝ)| ≤ 2/δ) ∧ (∀ z ∈ S, |(z : ℝ)| ≤ 2*(K : ℝ)/δ) ∧ (∀ z : ℤ, 0 ≤ ν z) ∧ (∑ z ∈ S, ν z) = 1 ∧ (∀ z : ℤ, ν z = ((Finset.univ.filter (fun y : Fin K → ↥B' => (∑ i : Fin K, ⌊(c i-c₀)*(y i : ℝ)/δ⌋) = z)).card : ℝ) / (B'.card : ℝ)^K) ∧ δ^τ*X.card ≤ (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ S, ∑ w ∈ S, if x+z=y+w then ν z*ν w else 0) := by
  exact Submission.Obl.br3_regular_common_graph_convolution.assemble
    Submission.Obl.br3_regular_common_graph_convolution.AllRegular
    Submission.Obl.br3_regular_common_graph_convolution.regular_preparation
