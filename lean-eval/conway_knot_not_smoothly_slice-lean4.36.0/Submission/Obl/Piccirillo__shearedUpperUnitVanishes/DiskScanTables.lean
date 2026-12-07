-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskScanTables.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageTables
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

/-- The three tables and the crossing in each numerical certificate are
the ones used in the marked-complex induction. -/
theorem scan_tables (r : Bool) (i : Fin 31) :
    (scanStage r i).before = reducedAt r i.castSucc ∧
    (scanStage r i).expanded = expandedAt r i ∧
    (scanStage r i).reduced = reducedAt r i.succ ∧
    (scanStage r i).crossing = crossingAt r i := by
  cases r <;> fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
