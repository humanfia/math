import Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open scoped Pointwise
open Submission.Lib.BR3ABCEnergy Submission.Lib.BR3ArithmeticRemoval

/-- The sharp, anchored finite Mann inequality used by the scale argument. -/
def SharpMann : Prop :=
  ∀ (S T : Finset ℕ) (α γ : ℝ) (n : ℕ),
    0 ∈ S → 0 ∈ T → 0 ≤ α → 0 ≤ γ →
    (∀ k : ℕ, k ≤ n → α * k ≤ ((positivePrefix S k).card : ℝ)) →
    (∀ k : ℕ, k ≤ n → γ * k ≤ ((positivePrefix T k).card : ℝ)) →
    min 1 (α + γ) * n ≤ ((positivePrefix (S + T) n).card : ℝ)

/-- Deletions cost no more than their total population in any prefix. -/
theorem positivePrefix_sdiff_card_le (S X : Finset ℕ) (k : ℕ) :
    (positivePrefix S k).card ≤ (positivePrefix (S \ X) k).card + X.card := by
  have h := card_filter_le_card_filter_add_sdiff S (S \ X)
    (fun x => 0 < x ∧ x ≤ k)
  have hs : S \ (S \ X) ⊆ X := by
    intro x hx
    simp only [Finset.mem_sdiff, not_and, not_not] at hx
    exact hx.2 hx.1
  exact h.trans (Nat.add_le_add_left (Finset.card_le_card hs) _)

/-- Positive density immediately after an origin supplies the actual endpoint needed as anchor. -/
theorem shiftAfter_actual_anchor (S : Finset ℕ) (n j : ℕ) (α : ℝ)
    (hα : 0 < α) (hjn : j < n)
    (hgrowth : ∀ k : ℕ, j + k ≤ n →
      α * k ≤ ((positivePrefix (shiftAfter S j) k).card : ℝ)) :
    j + 1 ∈ S := by
  have h := hgrowth 1 (by omega)
  simp only [Nat.cast_one, mul_one] at h
  have hc : 0 < (positivePrefix (shiftAfter S j) 1).card := by
    have h' : (0 : ℝ) < (positivePrefix (shiftAfter S j) 1).card := by linarith
    exact_mod_cast h'
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  obtain ⟨hx, hx0, hx1⟩ := mem_positivePrefix.mp hx
  obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hx
  obtain ⟨hs, hjs⟩ := Finset.mem_filter.mp hs
  have heq' : s = j + 1 := by omega
  exact heq' ▸ hs

/-- Restoring a trimmed origin and its actual endpoint costs only a width-one enlargement. -/
theorem shiftAfter_restore (S : Finset ℕ) (j : ℕ) (hj : j + 1 ∈ S)
    (x : ℕ) (hx : x ∈ insert 0 (shiftAfter S j)) :
    x + (j + 1) ∈ S + Finset.Icc 0 1 := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_add.mpr ⟨j + 1, hj, 0, by simp, by omega⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hjs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_add.mpr ⟨s, hs, 1, by simp, by omega⟩

/-- Two restored tails fit in a fixed width-two enlargement of the original sumset. -/
theorem restored_sum_prefix_card_le (S T : Finset ℕ) (n j k : ℕ)
    (hj : j + 1 ∈ S) (hk : k + 1 ∈ T) :
    (positivePrefix ((insert 0 (shiftAfter S j)) + (insert 0 (shiftAfter T k)))
      (n - (j + k + 2))).card ≤
    (positivePrefix ((S + T) + Finset.Icc 0 2) n).card := by
  by_cases hn : n ≤ j + k + 2
  · simp only [Nat.sub_eq_zero_of_le hn, positivePrefix_zero, Finset.card_empty, Nat.zero_le]
  apply Finset.card_le_card_of_injOn (fun x => x + (j + k + 2))
  · intro x hx
    dsimp only
    obtain ⟨hx, hx0, hxn⟩ := mem_positivePrefix.mp hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hx
    obtain ⟨s, hs, e, he, hae⟩ := Finset.mem_add.mp (shiftAfter_restore S j hj a ha)
    obtain ⟨t, ht, f, hf, hbf⟩ := Finset.mem_add.mp (shiftAfter_restore T k hk b hb)
    obtain ⟨he0, he1⟩ := Finset.mem_Icc.mp he
    obtain ⟨hf0, hf1⟩ := Finset.mem_Icc.mp hf
    apply mem_positivePrefix.mpr
    refine ⟨Finset.mem_add.mpr ⟨s + t, Finset.mem_add.mpr ⟨s, hs, t, ht, rfl⟩,
      e + f, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
  · intro x hx y hy hxy
    exact Nat.add_right_cancel hxy

/-- Prefix errors can be trimmed before sharp Mann and restored at fixed width two. -/
theorem robust_prefix_mann (hMann : SharpMann)
    (S T : Finset ℕ) (n : ℕ) (α γ E τ : ℝ)
    (hτ : 0 < τ) (hα : τ < α) (hγ : τ < γ)
    (hS : ∀ k : ℕ, k ≤ n → α * k - E ≤ ((positivePrefix S k).card : ℝ))
    (hT : ∀ k : ℕ, k ≤ n → γ * k - E ≤ ((positivePrefix T k).card : ℝ)) :
    (min 1 (α + γ) - 2 * τ) * n - 2 * E / τ - 2 ≤
      ((positivePrefix ((S + T) + Finset.Icc 0 2) n).card : ℝ) := by
  obtain ⟨j, hjn, hjE, hj⟩ := exists_shifted_prefix_density S n α E τ hτ hS
  obtain ⟨k, hkn, hkE, hk⟩ := exists_shifted_prefix_density T n γ E τ hτ hT
  have hjkE : (j : ℝ) + k ≤ 2 * E / τ := by
    calc
      _ ≤ E / τ + E / τ := add_le_add hjE hkE
      _ = _ := by ring
  have hd1 : min 1 (α + γ) - 2 * τ ≤ 1 := by
    have := min_le_left (1 : ℝ) (α + γ)
    linarith
  by_cases hn : n ≤ j + k + 2
  · have hnr : (n : ℝ) ≤ (j : ℝ) + k + 2 := by exact_mod_cast hn
    have hd := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hc : (0 : ℝ) ≤ (positivePrefix ((S + T) + Finset.Icc 0 2) n).card :=
      Nat.cast_nonneg _
    nlinarith
  have hj0 := shiftAfter_actual_anchor S n j (α - τ) (by linarith) (by omega) hj
  have hk0 := shiftAfter_actual_anchor T n k (γ - τ) (by linarith) (by omega) hk
  let N := n - (j + k + 2)
  have hN : (N : ℝ) = (n : ℝ) - ((j : ℝ) + k + 2) := by
    dsimp only [N]
    rw [Nat.cast_sub (by omega : j + k + 2 ≤ n)]
    push_cast
    ring
  have hSj : ∀ t : ℕ, t ≤ N → (α - τ) * t ≤
      ((positivePrefix (insert 0 (shiftAfter S j)) t).card : ℝ) := by
    intro t ht
    have hh := hj t (by dsimp only [N] at ht; omega)
    simpa [positivePrefix, Finset.filter_insert] using hh
  have hTk : ∀ t : ℕ, t ≤ N → (γ - τ) * t ≤
      ((positivePrefix (insert 0 (shiftAfter T k)) t).card : ℝ) := by
    intro t ht
    have hh := hk t (by dsimp only [N] at ht; omega)
    simpa [positivePrefix, Finset.filter_insert] using hh
  have hm := hMann (insert 0 (shiftAfter S j)) (insert 0 (shiftAfter T k))
    (α - τ) (γ - τ) N (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    (by linarith) (by linarith) hSj hTk
  have hc : ((positivePrefix ((insert 0 (shiftAfter S j)) + (insert 0 (shiftAfter T k)))
      N).card : ℝ) ≤ ((positivePrefix ((S + T) + Finset.Icc 0 2) n).card : ℝ) :=
    Nat.cast_le.mpr (restored_sum_prefix_card_le S T n j k hj0 hk0)
  have hq1 : min 1 ((α - τ) + (γ - τ)) ≤ 1 := min_le_left _ _
  have hdq : min 1 (α + γ) - 2 * τ ≤ min 1 ((α - τ) + (γ - τ)) := by
    apply le_min hd1
    have := min_le_right (1 : ℝ) (α + γ)
    linarith
  have hqn := mul_le_mul_of_nonneg_right hdq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hqjk := mul_le_mul_of_nonneg_right hq1
    (show (0 : ℝ) ≤ (j : ℝ) + k + 2 by positivity)
  rw [hN] at hm
  nlinarith

end Submission.Obl.br3_heavy_bits_actual_slope_cover
