import Submission.Obl.br3_weighted_integer_tree_inverse.Assembly

namespace Submission

theorem br3_weighted_integer_tree_inverse :
    ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ m₀ : ℕ, ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ X S : Finset ℤ, X.Nonempty → (∀ x ∈ X, |(x : ℝ)| ≤ (2 : ℝ)^(m*l)) → (∀ z ∈ S, |(z : ℝ)| ≤ (2 : ℝ)^(m*l)) → ∀ ν : ℤ → ℝ, (∀ z : ℤ, 0 ≤ ν z) → (∑ z ∈ S, ν z) = 1 → (2 : ℝ)^(-ε*(m*l)) * X.card ≤ (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ S, ∑ w ∈ S, if x+z=y+w then ν z*ν w else 0) → ∃ T : Finset ℤ, T ⊆ S ∧ (2 : ℝ)^(-σ*(m*l)) ≤ ∑ z ∈ T, ν z ∧ ∃ s : ℤ, ∃ J : Finset ℕ, J ⊆ Finset.range l ∧ (2 : ℝ)^((1-σ)*m*J.card) ≤ X.card ∧ (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) := by
  exact Obl.br3_weighted_integer_tree_inverse.weighted_inverse_of_unweighted
    Obl.br3_weighted_integer_tree_inverse.unweighted_inverse_from_children

end Submission
