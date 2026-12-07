-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskScan.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right31

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskScan.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def scanStage (right : Bool) (i : Fin 31) : Stage :=
  match right, i.val with
  | false, 0 => left01Stage
  | false, 1 => left02Stage
  | false, 2 => left03Stage
  | false, 3 => left04Stage
  | false, 4 => left05Stage
  | false, 5 => left06Stage
  | false, 6 => left07Stage
  | false, 7 => left08Stage
  | false, 8 => left09Stage
  | false, 9 => left10Stage
  | false, 10 => left11Stage
  | false, 11 => left12Stage
  | false, 12 => left13Stage
  | false, 13 => left14Stage
  | false, 14 => left15Stage
  | false, 15 => left16Stage
  | false, 16 => left17Stage
  | false, 17 => left18Stage
  | false, 18 => left19Stage
  | false, 19 => left20Stage
  | false, 20 => left21Stage
  | false, 21 => left22Stage
  | false, 22 => left23Stage
  | false, 23 => left24Stage
  | false, 24 => left25Stage
  | false, 25 => left26Stage
  | false, 26 => left27Stage
  | false, 27 => left28Stage
  | false, 28 => left29Stage
  | false, 29 => left30Stage
  | false, _ => left31Stage
  | true, 0 => right01Stage
  | true, 1 => right02Stage
  | true, 2 => right03Stage
  | true, 3 => right04Stage
  | true, 4 => right05Stage
  | true, 5 => right06Stage
  | true, 6 => right07Stage
  | true, 7 => right08Stage
  | true, 8 => right09Stage
  | true, 9 => right10Stage
  | true, 10 => right11Stage
  | true, 11 => right12Stage
  | true, 12 => right13Stage
  | true, 13 => right14Stage
  | true, 14 => right15Stage
  | true, 15 => right16Stage
  | true, 16 => right17Stage
  | true, 17 => right18Stage
  | true, 18 => right19Stage
  | true, 19 => right20Stage
  | true, 20 => right21Stage
  | true, 21 => right22Stage
  | true, 22 => right23Stage
  | true, 23 => right24Stage
  | true, 24 => right25Stage
  | true, 25 => right26Stage
  | true, 26 => right27Stage
  | true, 27 => right28Stage
  | true, 28 => right29Stage
  | true, 29 => right30Stage
  | true, _ => right31Stage

theorem scan_start (r : Bool) : (scanStage r 0).before = emptyDisk := by cases r <;> rfl

theorem scan_successor : ∀ r (i : Fin 30), (scanStage r i.succ).before = (scanStage r i.castSucc).reduced
  | false, ⟨0,_⟩ => rfl
  | false, ⟨1,_⟩ => rfl
  | false, ⟨2,_⟩ => rfl
  | false, ⟨3,_⟩ => rfl
  | false, ⟨4,_⟩ => rfl
  | false, ⟨5,_⟩ => rfl
  | false, ⟨6,_⟩ => rfl
  | false, ⟨7,_⟩ => rfl
  | false, ⟨8,_⟩ => rfl
  | false, ⟨9,_⟩ => rfl
  | false, ⟨10,_⟩ => rfl
  | false, ⟨11,_⟩ => rfl
  | false, ⟨12,_⟩ => rfl
  | false, ⟨13,_⟩ => rfl
  | false, ⟨14,_⟩ => rfl
  | false, ⟨15,_⟩ => rfl
  | false, ⟨16,_⟩ => rfl
  | false, ⟨17,_⟩ => rfl
  | false, ⟨18,_⟩ => rfl
  | false, ⟨19,_⟩ => rfl
  | false, ⟨20,_⟩ => rfl
  | false, ⟨21,_⟩ => rfl
  | false, ⟨22,_⟩ => rfl
  | false, ⟨23,_⟩ => rfl
  | false, ⟨24,_⟩ => rfl
  | false, ⟨25,_⟩ => rfl
  | false, ⟨26,_⟩ => rfl
  | false, ⟨27,_⟩ => rfl
  | false, ⟨28,_⟩ => rfl
  | false, ⟨29,_⟩ => rfl
  | false, ⟨n+30,h⟩ => False.elim (by omega)
  | true, ⟨0,_⟩ => rfl
  | true, ⟨1,_⟩ => rfl
  | true, ⟨2,_⟩ => rfl
  | true, ⟨3,_⟩ => rfl
  | true, ⟨4,_⟩ => rfl
  | true, ⟨5,_⟩ => rfl
  | true, ⟨6,_⟩ => rfl
  | true, ⟨7,_⟩ => rfl
  | true, ⟨8,_⟩ => rfl
  | true, ⟨9,_⟩ => rfl
  | true, ⟨10,_⟩ => rfl
  | true, ⟨11,_⟩ => rfl
  | true, ⟨12,_⟩ => rfl
  | true, ⟨13,_⟩ => rfl
  | true, ⟨14,_⟩ => rfl
  | true, ⟨15,_⟩ => rfl
  | true, ⟨16,_⟩ => rfl
  | true, ⟨17,_⟩ => rfl
  | true, ⟨18,_⟩ => rfl
  | true, ⟨19,_⟩ => rfl
  | true, ⟨20,_⟩ => rfl
  | true, ⟨21,_⟩ => rfl
  | true, ⟨22,_⟩ => rfl
  | true, ⟨23,_⟩ => rfl
  | true, ⟨24,_⟩ => rfl
  | true, ⟨25,_⟩ => rfl
  | true, ⟨26,_⟩ => rfl
  | true, ⟨27,_⟩ => rfl
  | true, ⟨28,_⟩ => rfl
  | true, ⟨29,_⟩ => rfl
  | true, ⟨n+30,h⟩ => False.elim (by omega)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
