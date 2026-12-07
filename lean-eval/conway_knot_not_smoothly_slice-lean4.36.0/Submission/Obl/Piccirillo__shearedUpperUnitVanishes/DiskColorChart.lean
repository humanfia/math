-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskValue
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorSlots

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskColorChart.lean. -/

/-! Every coloring compatible with two matchings is a choice of colors on their common faces. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue

theorem reaches_color {n : ℕ} {a b : Matching} {r : ℕ} {φ : Color n}
    (ha : fits a φ = true) (hb : fits b φ = true) (k : ℕ) (i : Fin n)
    (hit : reaches a b r k i = true) : atPort φ r = φ i := by
  have hA := of_decide_eq_true ha
  have hB := of_decide_eq_true hb
  induction k generalizing i with
  | zero =>
    obtain rfl := beq_iff_eq.mp hit
    simp [atPort,i.isLt]
  | succ k ih =>
    simp only [reaches,Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with (h|h)|h
    · rw [← h]
      simp [atPort,i.isLt]
    · rw [← h]
      simp [atPort,(partner a i).isLt,hA]
    · rw [ih _ h,hB,hA]

/-- Every actual coloring compatible with the two matchings occurs among
these finite choices, even when the index data was provided as a hint. -/
theorem Cover.complete {C : Cover} {n a b : ℕ} (valid : C.good n a b = true)
    (φ : Color n) (ha : fits a φ = true) (hb : fits b φ = true) :
    ∃ z < 2^C.roots.size, C.color z = φ := by
  let labels := C.roots.toList.map (atPort φ)
  let bits := BitVec.ofBoolListLE labels
  refine ⟨bits.toNat,?_,?_⟩
  · simpa [bits,labels] using bits.isLt
  · funext i
    let j := C.slots.getD i.val 0
    have hi := List.all_eq_true.mp valid i (List.mem_finRange _)
    obtain ⟨hj,hh⟩ := Bool.and_eq_true_iff.mp hi
    have hj' : j < C.roots.size := of_decide_eq_true hj
    have e : bits.getLsbD j = atPort φ (C.roots.getD j 0) := by
      rw [show bits.getLsbD j = labels.getD j false from BitVec.getLsbD_ofBoolListLE]
      simp [labels,List.getD_eq_getElem?_getD,Array.getD,hj']
    exact e.trans (reaches_color ha hb _ _ hh)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue
