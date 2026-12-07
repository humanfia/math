-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskGeometryChecks.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageRead
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanGeometry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open CompanionFrontiers CompanionCut DiskReplay
noncomputable section

theorem reduced_geometry (r : Bool) (j : Fin 32) : (reducedAt r j).boundary = frontier r j ∧
    (reducedAt r j).oriented = OrientedDiskScan.word r j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · cases r <;> exact ⟨rfl,rfl⟩
  · rw [← (scan_tables r i).2.2.1]
    exact ⟨(scan_geometry r i).2.2.2.2.1,(scan_geometry r i).2.2.2.2.2.1⟩

theorem expanded_geometry (r : Bool) (i : Fin 31) : (expandedAt r i).boundary = frontier r i.succ ∧
    (expandedAt r i).oriented = OrientedDiskScan.word r i.succ := by
  rw [← (scan_tables r i).2.1]
  exact ⟨(scan_geometry r i).2.2.1,(scan_geometry r i).2.2.2.1⟩

theorem placed_reduced (r : Bool) (i : Fin 32) : placed r i (reducedAt r i) = reducedAt r i :=
  placed_eq _ _ _ (reduced_geometry r i).1 (reduced_geometry r i).2

theorem placed_expanded (r : Bool) (i : Fin 31) : placed r i.succ (expandedAt r i) = expandedAt r i :=
  placed_eq _ _ _ (expanded_geometry r i).1 (expanded_geometry r i).2

theorem reduced_zero (r : Bool) : reducedAt r 0 = emptyDisk := by cases r <;> rfl

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
