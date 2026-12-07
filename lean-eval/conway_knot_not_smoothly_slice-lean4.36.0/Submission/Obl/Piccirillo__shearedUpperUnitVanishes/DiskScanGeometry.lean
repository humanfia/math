-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskScanGeometry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanTables
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.OrientedDiskScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSelectors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

open CompanionFrontiers CompanionDegrees
open scoped StageSelectors

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- The numerical selector directory gives the same forests and frontier
dimensions as the physical seam chart at each of the 62 crossings. -/
theorem scan_aligned (r : Bool) (i : Fin 31) : StageSelectors.Aligns (DiskMatchingData.stage r i)
    (scanStage r i).directory (scanStage r i).layout := by
  cases r <;> fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The physical frontier, oriented matching and signed crossing are those
stored with the numerical complexes at the three sites of each edit. -/
theorem scan_geometry (r : Bool) (i : Fin 31) :
    (scanStage r i).before.boundary = frontier r i.castSucc ∧
    (scanStage r i).before.oriented = OrientedDiskScan.word r i.castSucc ∧
    (scanStage r i).expanded.boundary = frontier r i.succ ∧
    (scanStage r i).expanded.oriented = OrientedDiskScan.word r i.succ ∧
    (scanStage r i).reduced.boundary = frontier r i.succ ∧
    (scanStage r i).reduced.oriented = OrientedDiskScan.word r i.succ ∧
    (scanStage r i).crossing.negative = negative (cell r i) ∧
    (scanStage r i).crossing.ports =
      List.ofFn (fun k : Fin 4 => CompanionCut.code (CompanionCut.port (cell r i) k)) := by
  cases r <;> fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
