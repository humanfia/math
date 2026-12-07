-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurChecked.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S32
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S33
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S34
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S35
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S36
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S37
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S38
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S39
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S40
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S41
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S42
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S43
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S44
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S45
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S46
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S47
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S48
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S49
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S50
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S51
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S52
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S53
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S54
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S55
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S56
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S57
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S58
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S59
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S60
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S61
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Records.S62
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskGeometryChecks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanRecorded
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanColors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurProducts

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
open CompanionScan ColorBundle DiskReplay

theorem scan_records (r : Bool) (i : Fin 31) :
    ∃ S : DiskSchur.Stage, Record S (scanStage r i).products (expandedAt r i) (reducedAt r i.succ) := by
  cases r <;> fin_cases i
  · exact ⟨_,Stages.S01.record⟩
  · exact ⟨_,Stages.S02.record⟩
  · exact ⟨_,Stages.S03.record⟩
  · exact ⟨_,Stages.S04.record⟩
  · exact ⟨_,Stages.S05.record⟩
  · exact ⟨_,Stages.S06.record⟩
  · exact ⟨_,Stages.S07.record⟩
  · exact ⟨_,Stages.S08.record⟩
  · exact ⟨_,Stages.S09.record⟩
  · exact ⟨_,Stages.S10.record⟩
  · exact ⟨_,Stages.S11.record⟩
  · exact ⟨_,Stages.S12.record⟩
  · exact ⟨_,Stages.S13.record⟩
  · exact ⟨_,Stages.S14.record⟩
  · exact ⟨_,Stages.S15.record⟩
  · exact ⟨_,Stages.S16.record⟩
  · exact ⟨_,Stages.S17.record⟩
  · exact ⟨_,Stages.S18.record⟩
  · exact ⟨_,Stages.S19.record⟩
  · exact ⟨_,Stages.S20.record⟩
  · exact ⟨_,Stages.S21.record⟩
  · exact ⟨_,Stages.S22.record⟩
  · exact ⟨_,Stages.S23.record⟩
  · exact ⟨_,Stages.S24.record⟩
  · exact ⟨_,Stages.S25.record⟩
  · exact ⟨_,Stages.S26.record⟩
  · exact ⟨_,Stages.S27.record⟩
  · exact ⟨_,Stages.S28.record⟩
  · exact ⟨_,Stages.S29.record⟩
  · exact ⟨_,Stages.S30.record⟩
  · exact ⟨_,Stages.S31.record⟩
  · exact ⟨_,Stages.S32.record⟩
  · exact ⟨_,Stages.S33.record⟩
  · exact ⟨_,Stages.S34.record⟩
  · exact ⟨_,Stages.S35.record⟩
  · exact ⟨_,Stages.S36.record⟩
  · exact ⟨_,Stages.S37.record⟩
  · exact ⟨_,Stages.S38.record⟩
  · exact ⟨_,Stages.S39.record⟩
  · exact ⟨_,Stages.S40.record⟩
  · exact ⟨_,Stages.S41.record⟩
  · exact ⟨_,Stages.S42.record⟩
  · exact ⟨_,Stages.S43.record⟩
  · exact ⟨_,Stages.S44.record⟩
  · exact ⟨_,Stages.S45.record⟩
  · exact ⟨_,Stages.S46.record⟩
  · exact ⟨_,Stages.S47.record⟩
  · exact ⟨_,Stages.S48.record⟩
  · exact ⟨_,Stages.S49.record⟩
  · exact ⟨_,Stages.S50.record⟩
  · exact ⟨_,Stages.S51.record⟩
  · exact ⟨_,Stages.S52.record⟩
  · exact ⟨_,Stages.S53.record⟩
  · exact ⟨_,Stages.S54.record⟩
  · exact ⟨_,Stages.S55.record⟩
  · exact ⟨_,Stages.S56.record⟩
  · exact ⟨_,Stages.S57.record⟩
  · exact ⟨_,Stages.S58.record⟩
  · exact ⟨_,Stages.S59.record⟩
  · exact ⟨_,Stages.S60.record⟩
  · exact ⟨_,Stages.S61.record⟩
  · exact ⟨_,Stages.S62.record⟩

/-- Signed unit cancellations recover the stored reduced disk at every crossing. -/
theorem scan_cancel (r : Bool) (i : Fin 31) :
    Reduces (canonical r i.succ (expandedAt r i)) (canonical r i.succ (reducedAt r i.succ)) := by
  obtain ⟨S,R⟩ := scan_records r i
  exact R.reduceFromRecorded (placed_expanded r i) (placed_reduced r i.succ)
    (scanRecorded r i) (scanColors r i)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
