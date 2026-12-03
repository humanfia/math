import Mathlib

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open scoped BigOperators

/-- Increments on disjoint inner windows cost at most the increment across the
whole outer sequence, even if only some windows are selected. -/
theorem sum_inner_increments_le (F : ℕ → ℝ) (hF : Monotone F)
    (κ : ℕ → ℕ) (hκ : Monotone κ) (a b : ℕ → ℕ) (l : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range l)
    (ha : ∀ j ∈ S, κ j ≤ a j) (hb : ∀ j ∈ S, b j ≤ κ (j + 1)) :
    (∑ j ∈ S, (F (b j) - F (a j))) ≤ F (κ l) - F (κ 0) := by
  calc
    _ ≤ ∑ j ∈ S, (F (κ (j + 1)) - F (κ j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h₁ := hF (ha j hj)
      have h₂ := hF (hb j hj)
      linarith
    _ ≤ ∑ j ∈ Finset.range l, (F (κ (j + 1)) - F (κ j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (by
        intro j hj hjS
        exact sub_nonneg.mpr (hF (hκ (Nat.le_succ j))))
    _ = _ := Finset.sum_range_sub (fun j => F (κ j)) l

/-- Uniform per-window costs and a monotone potential give a global budget. -/
theorem sum_window_bounds_le (F H : ℕ → ℝ) (hF : Monotone F)
    (κ : ℕ → ℕ) (hκ : Monotone κ) (l : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range l) {q E : ℝ} (hq : 0 ≤ q)
    (hH : ∀ j ∈ S, H j ≤ q + F (κ (j + 1)) - F (κ j))
    (hE : F (κ l) - F (κ 0) ≤ E) :
    (∑ j ∈ S, H j) ≤ q * l + E := by
  have hcard : S.card ≤ l := (Finset.card_le_card hS).trans_eq (Finset.card_range l)
  have hinc := sum_inner_increments_le F hF κ hκ κ (fun j => κ (j + 1)) l S hS
    (by intro j hj; rfl) (by intro j hj; rfl)
  have hqcard : q * (S.card : ℝ) ≤ q * l :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hq
  calc
    _ ≤ ∑ j ∈ S, (q + (F (κ (j + 1)) - F (κ j))) := by
      apply Finset.sum_le_sum
      intro j hj
      linarith [hH j hj]
    _ = q * S.card + ∑ j ∈ S, (F (κ (j + 1)) - F (κ j)) := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]
    _ ≤ _ := by linarith

end Submission.Obl.br3_regular_rounded_affine_bit_capture
