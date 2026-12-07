-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ScanCrossingEdit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionEdit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanGeometry
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanPorts

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan

open ColorBundle DiskReplay
noncomputable section

/-- All 62 attachments in the marked disk induction, including the signed edge
of the new crossing and the ordinary unit row on the new oriented circles. -/
theorem scan_attach (r : Bool) (H : Valid r) (i : Fin 31) :
    Reduces (extended r H i (reducedAt r i.castSucc)) (stageRead r i.succ H (expandedAt r i)) := by
  let S := scanStage r i
  have V : S.Attachment := scanAttachment r i
  have ports := scanPorts r i
  have geometry := ExtensionPorts.of_hits V (H i) (scan_aligned r i)
    (fun a b => ports.parent a.val.val a.val.isLt a.property b) (ports.oriented S.crossing.negative)
  obtain ⟨_,prior,_,out,_,_,negative,_⟩ := scan_geometry r i
  have attach := ExtensionEdit.attach V H geometry negative prior out
  obtain ⟨oldTable,newTable,_,_⟩ := scan_tables r i
  rw [← oldTable, ← newTable]
  exact attach

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
