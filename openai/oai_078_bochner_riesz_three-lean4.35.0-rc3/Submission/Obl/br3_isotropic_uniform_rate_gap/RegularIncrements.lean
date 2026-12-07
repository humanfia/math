import Mathlib

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- Cancellation of overlapping finite windows. This is the exact finite
counterpart of the integrated-information identity used for regular increments. -/
theorem moving_increment_sum (g : ℕ → ℝ) (n m : ℕ) :
    (∑ k ∈ range n, (g (k + m) - g k)) =
      ∑ k ∈ range m, (g (k + n) - g k) := by
  have h₁ := sum_range_add g n m
  have h₂ := sum_range_add g m n
  rw [Nat.add_comm m n] at h₂
  have hc₁ : (∑ k ∈ range n, g (k + m)) = ∑ k ∈ range n, g (m + k) := by
    exact sum_congr rfl fun k _ => congrArg g (Nat.add_comm k m)
  have hc₂ : (∑ k ∈ range m, g (k + n)) = ∑ k ∈ range m, g (n + k) := by
    exact sum_congr rfl fun k _ => congrArg g (Nat.add_comm k n)
  rw [sum_sub_distrib, sum_sub_distrib, hc₁, hc₂]
  linarith only [h₁, h₂]

/-- A bounded monotone information profile has small mean increments on a
short window, with no compactness or limiting differentiability assumption. -/
theorem moving_increment_bound (g : ℕ → ℝ) (hg : Monotone g) (n m : ℕ) :
    (∑ k ∈ range n, (g (k + m) - g k)) ≤ m * (g (n + m) - g 0) := by
  rw [moving_increment_sum]
  calc
    _ ≤ ∑ _k ∈ range m, (g (n + m) - g 0) := by
      apply sum_le_sum
      intro k hk
      exact sub_le_sub (hg (by have := mem_range.mp hk; omega)) (hg (Nat.zero_le _))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

/-- A positive population of candidate blocks contains one with a small cost.
The cost bound only concerns the whole index population. -/
theorem exists_small_cost_on_subset (cost : ℕ → ℝ) (n : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) (hSn : S ⊆ range n) (hcost : ∀ k ∈ range n, 0 ≤ cost k)
    {M : ℝ} (hsum : (∑ k ∈ range n, cost k) ≤ M) :
    ∃ k ∈ S, (S.card : ℝ) * cost k ≤ M := by
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image cost hS
  refine ⟨k, hk, ?_⟩
  calc
    (S.card : ℝ) * cost k = ∑ _j ∈ S, cost k := by simp
    _ ≤ ∑ j ∈ S, cost j := sum_le_sum fun j hj => hmin j hj
    _ ≤ ∑ j ∈ range n, cost j :=
      sum_le_sum_of_subset_of_nonneg hSn (fun j hj _ => hcost j hj)
    _ ≤ M := hsum

/-- Regular-increment selection can be restricted to any nonempty set of
geometrically useful blocks, provided its cardinality is recorded. -/
theorem exists_small_moving_increment (g : ℕ → ℝ) (hg : Monotone g)
    (n m : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hSn : S ⊆ range n) :
    ∃ k ∈ S, (S.card : ℝ) * (g (k + m) - g k) ≤
      m * (g (n + m) - g 0) := by
  exact exists_small_cost_on_subset (fun k => g (k + m) - g k) n S hS hSn
    (fun k _ => sub_nonneg.mpr (hg (Nat.le_add_right _ _)))
    (moving_increment_bound g hg n m)

end Submission.Obl.br3_isotropic_uniform_rate_gap
