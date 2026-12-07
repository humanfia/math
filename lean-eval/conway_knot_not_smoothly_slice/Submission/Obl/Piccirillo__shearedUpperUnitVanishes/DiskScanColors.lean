-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskScanColors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChecks.Right31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskScanColors.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem scanColors : ∀ (r : Bool) (i : Fin 31),
    let s := (scanStage r i).products
    ∀ j < 2^s.bits, Products.colorSlot s j = true
  | false, ⟨0,_⟩ => left01ColorSlots
  | false, ⟨1,_⟩ => left02ColorSlots
  | false, ⟨2,_⟩ => left03ColorSlots
  | false, ⟨3,_⟩ => left04ColorSlots
  | false, ⟨4,_⟩ => left05ColorSlots
  | false, ⟨5,_⟩ => left06ColorSlots
  | false, ⟨6,_⟩ => left07ColorSlots
  | false, ⟨7,_⟩ => left08ColorSlots
  | false, ⟨8,_⟩ => left09ColorSlots
  | false, ⟨9,_⟩ => left10ColorSlots
  | false, ⟨10,_⟩ => left11ColorSlots
  | false, ⟨11,_⟩ => left12ColorSlots
  | false, ⟨12,_⟩ => left13ColorSlots
  | false, ⟨13,_⟩ => left14ColorSlots
  | false, ⟨14,_⟩ => left15ColorSlots
  | false, ⟨15,_⟩ => left16ColorSlots
  | false, ⟨16,_⟩ => left17ColorSlots
  | false, ⟨17,_⟩ => left18ColorSlots
  | false, ⟨18,_⟩ => left19ColorSlots
  | false, ⟨19,_⟩ => left20ColorSlots
  | false, ⟨20,_⟩ => left21ColorSlots
  | false, ⟨21,_⟩ => left22ColorSlots
  | false, ⟨22,_⟩ => left23ColorSlots
  | false, ⟨23,_⟩ => left24ColorSlots
  | false, ⟨24,_⟩ => left25ColorSlots
  | false, ⟨25,_⟩ => left26ColorSlots
  | false, ⟨26,_⟩ => left27ColorSlots
  | false, ⟨27,_⟩ => left28ColorSlots
  | false, ⟨28,_⟩ => left29ColorSlots
  | false, ⟨29,_⟩ => left30ColorSlots
  | false, ⟨30,_⟩ => left31ColorSlots
  | false, ⟨n+31,h⟩ => False.elim (by omega)
  | true, ⟨0,_⟩ => right01ColorSlots
  | true, ⟨1,_⟩ => right02ColorSlots
  | true, ⟨2,_⟩ => right03ColorSlots
  | true, ⟨3,_⟩ => right04ColorSlots
  | true, ⟨4,_⟩ => right05ColorSlots
  | true, ⟨5,_⟩ => right06ColorSlots
  | true, ⟨6,_⟩ => right07ColorSlots
  | true, ⟨7,_⟩ => right08ColorSlots
  | true, ⟨8,_⟩ => right09ColorSlots
  | true, ⟨9,_⟩ => right10ColorSlots
  | true, ⟨10,_⟩ => right11ColorSlots
  | true, ⟨11,_⟩ => right12ColorSlots
  | true, ⟨12,_⟩ => right13ColorSlots
  | true, ⟨13,_⟩ => right14ColorSlots
  | true, ⟨14,_⟩ => right15ColorSlots
  | true, ⟨15,_⟩ => right16ColorSlots
  | true, ⟨16,_⟩ => right17ColorSlots
  | true, ⟨17,_⟩ => right18ColorSlots
  | true, ⟨18,_⟩ => right19ColorSlots
  | true, ⟨19,_⟩ => right20ColorSlots
  | true, ⟨20,_⟩ => right21ColorSlots
  | true, ⟨21,_⟩ => right22ColorSlots
  | true, ⟨22,_⟩ => right23ColorSlots
  | true, ⟨23,_⟩ => right24ColorSlots
  | true, ⟨24,_⟩ => right25ColorSlots
  | true, ⟨25,_⟩ => right26ColorSlots
  | true, ⟨26,_⟩ => right27ColorSlots
  | true, ⟨27,_⟩ => right28ColorSlots
  | true, ⟨28,_⟩ => right29ColorSlots
  | true, ⟨29,_⟩ => right30ColorSlots
  | true, ⟨30,_⟩ => right31ColorSlots
  | true, ⟨n+31,h⟩ => False.elim (by omega)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
