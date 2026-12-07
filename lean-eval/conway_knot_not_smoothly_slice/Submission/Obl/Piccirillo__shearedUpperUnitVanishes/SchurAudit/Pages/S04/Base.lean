-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pages/S04/Base.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparisonData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pointers.S04

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S04

open DiskReplay Stages.S04

abbrev expanded := view left04Expanded
abbrev reduced := view left04Reduced
/-- Discarded columns and rows, checked against the pivot roles at every site. -/
def expandedMasks : Audit.PackedComparison.Masks := ⟨0x2210,0x10a⟩

def reducedMasks : Audit.PackedComparison.Masks :=
  let removed := 0x231a
  ⟨removed,removed⟩

abbrev expandedBlock := Audit.PackedComparison.page stage false left04Expanded Audit.Pointers.S04.expanded expandedMasks
abbrev reducedBlock := Audit.PackedComparison.page stage true left04Reduced Audit.Pointers.S04.reduced reducedMasks

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S04
