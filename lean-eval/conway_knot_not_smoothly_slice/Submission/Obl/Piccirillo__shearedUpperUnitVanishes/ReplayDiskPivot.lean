-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ReplayDiskPivot.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplayDiskIdentity
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingArchive
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk

open DiskReplay DiskValue DiskMatchingData CompanionFrontiers PackedDiskMatching

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem diagonal : ∀ k : Fin 13, (DiskMatchingArchive.book k.val).all (smallFaces k.val) = true := by
  decide +kernel

theorem identity_on_table (r : Bool) (n : Fin 32) (w : ℕ) (hw : w ∈ (codes r n).toList)
    (φ : Color (frontier r n).length) (hf : fits w φ = true) : value φ w w 0 = 1 :=
  identity_from_faces (List.all_eq_true.mp
    (diagonal ⟨(frontier r n).length,Nat.lt_succ_of_le (DiskLayoutGeometry.max_boundary r n)⟩)
    w ((DiskMatchingArchive.sublist r n).subset hw)) φ hf

theorem pivot_on_table (r : Bool) (n : Fin 32) (w j : ℕ) (v : ℤ) (hw : w ∈ (codes r n).toList)
    (xs : List Closing.Term) (h : xs.filter (fun x => x.src == j) = [⟨j,0,v⟩])
    (φ : Color (frontier r n).length) (hf : fits w φ = true) :
    SemanticDisk.entries (character _) w w j φ xs = v :=
  SemanticDisk.entries_pivot _ w j v φ xs h (identity_on_table r n w hw φ hf)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk
