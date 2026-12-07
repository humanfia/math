import Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open scoped Pointwise
open Submission.Lib.BR3ABCEnergy Submission.Lib.BR3ArithmeticRemoval

/-- Passing from positive closed prefixes to half-open bit ranges loses at most one bit. -/
theorem positivePrefix_card_le_range_card (A : Finset ℕ) (n : ℕ) :
    (positivePrefix A n).card ≤ (A ∩ Finset.range n).card + 1 := by
  have hs : positivePrefix A n ⊆ (A ∩ Finset.range n) ∪ {n} := by
    intro x hx
    obtain ⟨hxA, hx0, hxn⟩ := mem_positivePrefix.mp hx
    by_cases h : x < n
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, Finset.mem_range.mpr h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by omega))
  calc
    _ ≤ ((A ∩ Finset.range n) ∪ {n}).card := Finset.card_le_card hs
    _ ≤ (A ∩ Finset.range n).card + ({n} : Finset ℕ).card := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_singleton]

/-- Thickening a union of block translates creates at most `L` bits per block and translate. -/
theorem blockBits_translates_thickening_sdiff_card (r L : ℕ) (H J : Finset ℕ) :
    ((((blockBits r H + J) + Finset.range (L + 1)) \ (blockBits r H + J))).card ≤
      L * H.card * J.card := by
  have hs : blockBits r H ⊆ blockBits r H + Finset.range (L + 1) := by
    intro x hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, Finset.mem_range.mpr (by omega), by omega⟩
  have hc := blockBits_thickening_card r L H
  have hd := Finset.card_sdiff_add_card_eq_card hs
  have hdiff : ((blockBits r H + Finset.range (L + 1)) \ blockBits r H).card ≤
      L * H.card := by omega
  calc
    _ = ((((blockBits r H + Finset.range (L + 1)) + J) \ (blockBits r H + J))).card := by
      congr 2
      rw [add_assoc, add_comm J, ← add_assoc]
    _ ≤ ((blockBits r H + Finset.range (L + 1)) \ blockBits r H).card * J.card :=
      add_sdiff_card_le _ _ _
    _ ≤ (L * H.card) * J.card := Nat.mul_le_mul_right _ hdiff

/-- A width-two lower bound yields a bound for the original, half-open union of translates. -/
theorem blockBits_translates_erosion_card (r n : ℕ) (H J : Finset ℕ) :
    (positivePrefix ((blockBits r H + J) + Finset.Icc 0 2) n).card ≤
      ((blockBits r H + J) ∩ Finset.range n).card + 2 * H.card * J.card + 1 := by
  have h := card_filter_le_card_filter_add_sdiff
    ((blockBits r H + J) + Finset.Icc 0 2) (blockBits r H + J)
    (fun x => 0 < x ∧ x ≤ n)
  change (positivePrefix ((blockBits r H + J) + Finset.Icc 0 2) n).card ≤
    (positivePrefix (blockBits r H + J) n).card + _ at h
  have ht := blockBits_translates_thickening_sdiff_card r 2 H J
  have heq : (Finset.Icc 0 2 : Finset ℕ) = Finset.range (2 + 1) := by decide
  rw [← heq] at ht
  have hp := positivePrefix_card_le_range_card (blockBits r H + J) n
  omega

end Submission.Obl.br3_heavy_bits_actual_slope_cover
