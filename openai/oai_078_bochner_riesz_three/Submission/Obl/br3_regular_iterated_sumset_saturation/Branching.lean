import Submission.Obl.br3_regular_iterated_sumset_saturation.Grid
import Submission.Lib.BR3SpatialTrees

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3SpatialTrees

/-- Occupied children of a specified integer block cell. -/
def blockChildren (B : Finset ℤ) (m l j : ℕ) (z : ℤ) : Finset ℤ :=
  (B.filter (fun y => blockIndex m l j y = z)).image (blockIndex m l (j + 1))

/-- The levels where some cell has more than three children. Exact regularity
will make the same statement true at every occupied cell of that level. -/
noncomputable def branchingLevels (B : Finset ℤ) (m l : ℕ) : Finset ℕ := by
  classical
  exact (range l).filter (fun j => ∃ z : ℤ, 3 < (blockChildren B m l j z).card)

theorem branchingLevels_subset (B : Finset ℤ) (m l : ℕ) :
    branchingLevels B m l ⊆ range l := by
  classical
  exact filter_subset _ _

theorem children_le_three_outside (B : Finset ℤ) (m l j : ℕ)
    (hj : j ∈ range l) (hjH : j ∉ branchingLevels B m l) (z : ℤ) :
    ((blockChildren B m l j z).card : ℝ) ≤ 3 := by
  classical
  have hnot : ¬ ∃ z : ℤ, 3 < (blockChildren B m l j z).card := by
    intro h
    exact hjH (mem_filter.mpr ⟨hj, h⟩)
  exact_mod_cast le_of_not_gt (fun h => hnot ⟨z, h⟩)

/-- Uniformity at two adjacent levels forces the same child count at all parents. -/
theorem blockChildren_card_eq (B : Finset ℤ) (m l j : ℕ) (hj : j < l)
    (hreg : ∀ k : ℕ, k ≤ l → UniformOn B (blockIndex m l k))
    {x y : ℤ} (hx : x ∈ B) (hy : y ∈ B) :
    (blockChildren B m l j (blockIndex m l j x)).card =
      (blockChildren B m l j (blockIndex m l j y)).card := by
  exact uniform_children_card B (blockIndex m l j) (blockIndex m l (j + 1))
    (hreg j (by omega)) (hreg (j + 1) (by omega))
    (fun a _ b _ h => blockIndex_nested m l j (j + 1) (by omega) h) hx hy

/-- Every occupied cell at a selected regular level has at least four children. -/
theorem children_ge_four_of_mem (B : Finset ℤ) (m l j : ℕ)
    (hreg : ∀ k : ℕ, k ≤ l → UniformOn B (blockIndex m l k))
    (hj : j ∈ branchingLevels B m l) {x : ℤ} (hx : x ∈ B) :
    4 ≤ (blockChildren B m l j (blockIndex m l j x)).card := by
  classical
  obtain ⟨hjrange, z, hz⟩ := mem_filter.mp hj
  have hnon : (blockChildren B m l j z).Nonempty := card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := hnon
  obtain ⟨y, hy, _⟩ := mem_image.mp hc
  have hyB := (mem_filter.mp hy).1
  have hyz := (mem_filter.mp hy).2
  have heq := blockChildren_card_eq B m l j (mem_range.mp hjrange) hreg hx hyB
  rw [hyz] at heq
  omega

/-- One division by the block base removes the last digit. -/
theorem blockIndex_succ_div (m l j : ℕ) (hj : j < l) (z : ℤ) :
    blockIndex m l (j + 1) z / (2 : ℤ) ^ m = blockIndex m l j z := by
  have heq : l - j = l - (j + 1) + 1 := by omega
  unfold blockIndex
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, heq, Nat.mul_add, Nat.mul_one]

/-- A block cell has at most one child per residue modulo its block base. -/
theorem blockChildren_card_le (B : Finset ℤ) (m l j : ℕ) (hj : j < l) (z : ℤ) :
    (blockChildren B m l j z).card ≤ 2 ^ m := by
  classical
  have hsub : blockChildren B m l j z ⊆ Ico (z * (2 : ℤ) ^ m)
      (z * (2 : ℤ) ^ m + (2 : ℤ) ^ m) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    have hdiv : blockIndex m l (j + 1) y / (2 : ℤ) ^ m = z :=
      (blockIndex_succ_div m l j hj y).trans (mem_filter.mp hy).2
    exact mem_Ico.mpr ((Int.ediv_eq_iff_of_pos (by positivity)).mp hdiv)
  have hcard : (Ico (z * (2 : ℤ) ^ m) (z * (2 : ℤ) ^ m + (2 : ℤ) ^ m)).card = 2 ^ m := by
    rw [Int.card_Ico, add_sub_cancel_left]
    norm_cast
  exact (card_le_card hsub).trans_eq hcard

end Submission.Obl.br3_regular_iterated_sumset_saturation
