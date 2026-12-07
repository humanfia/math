-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/StageSeamCharts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.LedgerSeamChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.MatchingDictionary
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ChartSelection
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSeamCharts

open ColorBundle DiskMatchingData MatchingDictionary LedgerSeamChart

noncomputable section

variable (r : Bool) (i : Fin 31) (H : (stage r i).Valid)

private abbrev Input := (Fin (layout r i).before → Fin (layout r i).before) × (Fin 4 → Fin 4)
private abbrev Fiber (x : Input r i) := SeamChart (wiring (layout r i)) x.1 x.2

private def whereRecorded (x : Index (stage r i)) : Fiber r i (input (stage r i) H x) :=
  row (stage r i) (H x.1 x.2)

private def onInputs (x : Input r i) : Fiber r i x :=
  ChartSelection.select (input (stage r i) H) (whereRecorded r i H)
    (fun p => unrestricted (layout r i) (DiskLayoutGeometry.output_bounded r i) p.1 p.2) x

/-- A total family of charts for the joint color complex at this actual
crossing extension. Each possible smoothing of each reachable matching
uses the forest and output order recorded in the transition table. -/
def charts : Charts (wiring (layout r i)) := fun p q => onInputs r i H (p,q)

theorem on_record (x : Index (stage r i)) :
    charts r i H (input (stage r i) H x).1 (input (stage r i) H x).2 =
      row (stage r i) (H x.1 x.2) :=
  ChartSelection.select_row (C := Fiber r i) (input (stage r i) H) (whereRecorded r i H)
    (fun p => unrestricted (layout r i) (DiskLayoutGeometry.output_bounded r i) p.1 p.2)
    (input_injective r i H) x

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSeamCharts
