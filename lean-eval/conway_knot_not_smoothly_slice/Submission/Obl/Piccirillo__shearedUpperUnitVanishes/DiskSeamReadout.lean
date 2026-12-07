-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSeamReadout.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamReadout

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

variable {G : Layout} {T : Move} {D : Type*} (F : ForestOK G T) (O : OutputOK G T)

def closedSlot (k : Fin (ClosedCount T)) : Fin (Size G) := ⟨T.closed,by
  have h : T.closed ≠ 16 := by intro h; have := k.isLt; simp [ClosedCount,h] at this
  exact (O.closed_ok.resolve_left h).1⟩

abbrev Compatible (φ : Fin G.after → D) :=
  {θ : Extension G φ // Respects O.oldMatch.mate (leftRead θ) ∧
    Respects (quadMate T.vertical) (rightRead θ)}

variable {φ : Fin G.after → D} (θ : Compatible O φ)

theorem free_color (k : Fin (ClosedCount T)) :
    (chart F O φ θ).val k = θ.val.val (closedSlot O k) := rfl

include F in
theorem same_root {i j : Fin (Size G)} (h : rootAt T i.val = rootAt T j.val) :
    θ.val.val i = θ.val.val j := by
  let f := (descend φ ⟨θ.val,(consistent_iff O.oldMatch θ.val).mpr θ.property⟩).val
  have e : Quot.mk (Stride G T) i = Quot.mk _ j :=
    (forestPieces F).injective (Subtype.ext (Fin.ext h))
  exact congrArg f e

include F in
/-- Read a colored boundary component at any one of its original slots. -/
theorem exposed_color (i : Fin (Size G)) (k : Fin G.after)
    (h : rootAt T i.val = rootAt T (outputAt G k.val)) : θ.val.val i = φ k :=
  (same_root F O θ (i := i) (j := ⟨outputAt G k.val,O.out_lt k⟩) h).trans
    (θ.val.property.2 k _ rfl)

/-- Each original slot on the new internal circle reads its tracked variable. -/
theorem closed_color (i : Fin (Size G)) (k : Fin (ClosedCount T))
    (h : rootAt T i.val = T.closed) : θ.val.val i = (chart F O φ θ).val k := by
  have hc : T.closed ≠ 16 := by intro hc; have := k.isLt; simp [ClosedCount,hc] at this
  exact (same_root F O θ (i := i) (j := closedSlot O k)
    (h.trans (O.closed_ok.resolve_left hc).2.symm)).trans (free_color F O θ k).symm

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamReadout
