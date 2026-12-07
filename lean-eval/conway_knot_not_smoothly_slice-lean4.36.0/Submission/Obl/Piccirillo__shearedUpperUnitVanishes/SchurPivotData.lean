-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurPivotData.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplayDiskIdentity

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
open PackedDiskMatching ReplaySemanticDisk

private theorem pivotNameCheck_iff (n w : ℕ) :
    pivotNameCheck n w = true ↔ IsMatching n w ∧ smallFaces n w = true := by
  rw [pivotNameCheck, Bool.and_eq_true]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    have port (i : Fin n) : digit w i.val < n ∧
        digit w (digit w i.val) = i.val ∧ digit w i.val ≠ i.val :=
      of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))
    exact ⟨fun i => (port i).1, fun i => (port i).2.1, fun i => (port i).2.2⟩
  · intro h
    apply List.all_eq_true.mpr
    intro j hj
    let i : Fin n := ⟨j, List.mem_range.mp hj⟩
    exact decide_eq_true ⟨h.bounded i, h.involution i, h.free i⟩

theorem Stage.nameBound (S : Stage) (i : ℕ) : S.matching i < 256 := by
  have h : S.vertex i < 16777216 := Nat.mod_lt _ (by decide)
  unfold matching
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem Stage.Names.atPivot {S : Stage} (h : S.Names) (j : ℕ) (hj : j < S.count) :
    IsMatching S.boundarySize (S.rawMatching (S.pivot j).lower) ∧
    smallFaces S.boundarySize (S.rawMatching (S.pivot j).lower) = true := by
  have hz := List.all_eq_true.mp h.pivots j (List.mem_range.mpr hj)
  have hm := List.all_eq_true.mp h.directory _ (List.mem_range.mpr (S.nameBound (S.pivot j).lower))
  let w := S.rawMatching (S.pivot j).lower
  change (w != 0) = true at hz
  change (w == 0 || pivotNameCheck S.boundarySize w) = true at hm
  simp only [Bool.or_eq_true,beq_iff_eq] at hm
  exact (pivotNameCheck_iff ..).mp (hm.resolve_left (bne_iff_ne.mp hz))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
