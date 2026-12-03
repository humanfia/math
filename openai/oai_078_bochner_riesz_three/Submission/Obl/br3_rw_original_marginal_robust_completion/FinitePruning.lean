import Submission.Obl.br3_rw_original_marginal_robust_completion.RichParts

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset

/-- Deleting a small set of directions costs at most its original slope weight. -/
theorem prune_directions_mass {E : Type*} (X : Finset E) (μ : E → ℝ)
    (B : Finset ℕ) (ω : ℕ → ℝ) (F : ℕ → Finset E) (Bad : ℕ → Prop)
    [DecidablePred Bad] (hμ : ∀ x ∈ X, 0 ≤ μ x) (hμprob : ∑ x ∈ X, μ x = 1)
    (hω : ∀ k ∈ B, 0 ≤ ω k) (hF : ∀ k ∈ B, F k ⊆ X) :
    (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) - (∑ k ∈ B.filter Bad, ω k) ≤
      ∑ k ∈ B, ω k * (∑ x ∈ (if Bad k then ∅ else F k), μ x) := by
  classical
  rw [sum_filter]
  have hterm : ∀ k ∈ B,
      ω k * (∑ x ∈ F k, μ x) - (if Bad k then ω k else 0) ≤
        ω k * (∑ x ∈ (if Bad k then ∅ else F k), μ x) := by
    intro k hk
    split_ifs
    · simp only [sum_empty, mul_zero]
      have hm : (∑ x ∈ F k, μ x) ≤ 1 := by
        rw [← hμprob]
        exact sum_le_sum_of_subset_of_nonneg (hF k hk) (fun x hx _ => hμ x hx)
      nlinarith [hω k hk]
    · simp
  simpa only [sum_sub_distrib] using sum_le_sum hterm

/-- The cost of deleting bad direction/cell pairs is averaged against the
original cell masses, so it has no factor counting the cells. -/
theorem prune_cells_mass {E I : Type*} [DecidableEq I]
    (X : Finset E) (μ : E → ℝ) (B : Finset ℕ) (ω : ℕ → ℝ)
    (F : ℕ → Finset E) (label : E → I) (Bad : I → ℕ → Prop)
    [∀ i, DecidablePred (Bad i)] {τ : ℝ} (hτ : 0 ≤ τ)
    (hμ : ∀ x ∈ X, 0 ≤ μ x) (hω : ∀ k ∈ B, 0 ≤ ω k)
    (hF : ∀ k ∈ B, F k ⊆ X)
    (hbad : ∀ i ∈ X.image label, 0 < ∑ x ∈ X.filter (fun x => label x = i), μ x →
      (∑ k ∈ B.filter (Bad i), ω k) ≤ τ) :
    (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) - τ * (∑ x ∈ X, μ x) ≤
      ∑ k ∈ B, ω k * (∑ x ∈ (F k).filter (fun x => ¬ Bad (label x) k), μ x) := by
  classical
  let m (i : I) := ∑ x ∈ X.filter (fun x => label x = i), μ x
  have hfull : (∑ k ∈ B, ω k * (∑ x ∈ X.filter (fun x => Bad (label x) k), μ x)) =
      ∑ i ∈ X.image label, m i * (∑ k ∈ B.filter (Bad i), ω k) := by
    have hfiber (k : ℕ) : (∑ x ∈ X.filter (fun x => Bad (label x) k), μ x) =
        ∑ i ∈ X.image label, if Bad i k then m i else 0 := by
      rw [← sum_fiberwise_of_maps_to
        (fun x hx => mem_image_of_mem label (mem_filter.mp hx).1) μ]
      apply sum_congr rfl
      intro i hi
      by_cases hb : Bad i k
      · have hf : (X.filter (fun x => Bad (label x) k)).filter
            (fun x => label x = i) = X.filter (fun x => label x = i) := by
          ext x
          by_cases hh : label x = i <;> simp [hh, hb]
        simp only [hf, hb, ↓reduceIte, m]
      · have hf : (X.filter (fun x => Bad (label x) k)).filter
            (fun x => label x = i) = ∅ := by
          ext x
          by_cases hh : label x = i <;> simp [hh, hb]
        simp [hf, hb]
    simp_rw [hfiber, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    split_ifs <;> simp [mul_comm]
  have hcost : (∑ k ∈ B, ω k *
      (∑ x ∈ X.filter (fun x => Bad (label x) k), μ x)) ≤ τ * (∑ x ∈ X, μ x) := by
    rw [hfull]
    calc
      _ ≤ ∑ i ∈ X.image label, τ * m i := by
        apply sum_le_sum
        intro i hi
        have hm : 0 ≤ m i := sum_nonneg fun x hx => hμ x (mem_filter.mp hx).1
        rcases hm.eq_or_lt with hm | hm
        · rw [← hm]; simp
        · exact (mul_le_mul_of_nonneg_left (hbad i hi hm) hm.le).trans_eq (mul_comm _ _)
      _ = _ := by
        rw [← mul_sum]
        congr 1
        exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem label hx) μ
  have hsplit : (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) ≤
      (∑ k ∈ B, ω k * (∑ x ∈ (F k).filter (fun x => ¬ Bad (label x) k), μ x)) +
      (∑ k ∈ B, ω k * (∑ x ∈ X.filter (fun x => Bad (label x) k), μ x)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have hf := sum_filter_add_sum_filter_not (F k) (fun x => Bad (label x) k) μ
    have hl : (∑ x ∈ (F k).filter (fun x => Bad (label x) k), μ x) ≤
        ∑ x ∈ X.filter (fun x => Bad (label x) k), μ x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (hF k hk))
        (fun x hx _ => hμ x (mem_filter.mp hx).1)
    have := mul_le_mul_of_nonneg_left hl (hω k hk)
    calc
      _ = ω k * (∑ x ∈ (F k).filter (fun x => ¬ Bad (label x) k), μ x) +
          ω k * (∑ x ∈ (F k).filter (fun x => Bad (label x) k), μ x) := by
        rw [← hf]
        ring
      _ ≤ _ := add_le_add le_rfl this
  linarith

end Submission.Obl.br3_rw_original_marginal_robust_completion
