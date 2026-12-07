-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Slots.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.FourierEntry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

/-- Count the marked entries of a bounded label mask in the finite basis. -/
theorem pop_eq_sum {n m : ℕ} (h : m < 2^n) :
    pop m = ∑ i : Fin n, (m.testBit i.val).toNat := by
  have eq : (Finset.range n).filter (fun i => m.testBit i) = m.bitIndices.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨And.right, fun hi => ⟨?_,hi⟩⟩
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hi)) h)
  have bit (i : ℕ) : (m.testBit i).toNat = if m.testBit i then 1 else 0 := by
    cases m.testBit i <;> rfl
  rw [Fin.sum_univ_eq_sum_range (fun i => (m.testBit i).toNat)]
  simp only [bit, Finset.sum_boole, Nat.cast_id, eq, List.toFinset_card_of_nodup Nat.bitIndices_nodup, pop]

/-- A component's slot mask gives its weighted incidence sum for any
choice of dots or standard labels. -/
theorem fiberSum_mask {n : ℕ} {P : Type*} [DecidableEq P] (owner : Fin n → P)
    (p : P) (mask : ℕ) (bound : mask < 2^n)
    (assigned : ∀ i : Fin n, mask.testBit i ↔ owner i = p) (x : ℕ) :
    fiberSum owner (fun i => (x.testBit i).toNat) p = pop (x &&& mask) := by
  rw [pop_eq_sum (lt_of_le_of_lt Nat.and_le_right bound), fiberSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_and]
  simp only [← assigned i]
  cases mask.testBit i <;> simp

theorem fiberSum_size {n : ℕ} {P : Type*} [DecidableEq P] (owner : Fin n → P)
    (p : P) (mask : ℕ) (bound : mask < 2^n)
    (assigned : ∀ i : Fin n, mask.testBit i ↔ owner i = p) :
    fiberSum owner (fun _ => 1) p = pop mask := by
  rw [pop_eq_sum bound, fiberSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← assigned i]
  cases mask.testBit i <;> simp

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
