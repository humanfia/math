-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskScanPorts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortCoverage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left21To22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left23To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right26To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskPortChecks.Right29To31

/- Ported from this LOT tree, o134/x0351, 5adc414, DiskScanPorts.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem scanPorts : ∀ (r : Bool) (i : Fin 31),
    Coverage.PortsCovered (scanStage r i).books.portBook (scanStage r i).before
  | false, ⟨0,_⟩ => left01PortCoverage
  | false, ⟨1,_⟩ => left02PortCoverage
  | false, ⟨2,_⟩ => left03PortCoverage
  | false, ⟨3,_⟩ => left04PortCoverage
  | false, ⟨4,_⟩ => left05PortCoverage
  | false, ⟨5,_⟩ => left06PortCoverage
  | false, ⟨6,_⟩ => left07PortCoverage
  | false, ⟨7,_⟩ => left08PortCoverage
  | false, ⟨8,_⟩ => left09PortCoverage
  | false, ⟨9,_⟩ => left10PortCoverage
  | false, ⟨10,_⟩ => left11PortCoverage
  | false, ⟨11,_⟩ => left12PortCoverage
  | false, ⟨12,_⟩ => left13PortCoverage
  | false, ⟨13,_⟩ => left14PortCoverage
  | false, ⟨14,_⟩ => left15PortCoverage
  | false, ⟨15,_⟩ => left16PortCoverage
  | false, ⟨16,_⟩ => left17PortCoverage
  | false, ⟨17,_⟩ => left18PortCoverage
  | false, ⟨18,_⟩ => left19PortCoverage
  | false, ⟨19,_⟩ => left20PortCoverage
  | false, ⟨20,_⟩ => left21PortCoverage
  | false, ⟨21,_⟩ => left22PortCoverage
  | false, ⟨22,_⟩ => left23PortCoverage
  | false, ⟨23,_⟩ => left24PortCoverage
  | false, ⟨24,_⟩ => left25PortCoverage
  | false, ⟨25,_⟩ => left26PortCoverage
  | false, ⟨26,_⟩ => left27PortCoverage
  | false, ⟨27,_⟩ => left28PortCoverage
  | false, ⟨28,_⟩ => left29PortCoverage
  | false, ⟨29,_⟩ => left30PortCoverage
  | false, ⟨30,_⟩ => left31PortCoverage
  | false, ⟨n+31,h⟩ => False.elim (by omega)
  | true, ⟨0,_⟩ => right01PortCoverage
  | true, ⟨1,_⟩ => right02PortCoverage
  | true, ⟨2,_⟩ => right03PortCoverage
  | true, ⟨3,_⟩ => right04PortCoverage
  | true, ⟨4,_⟩ => right05PortCoverage
  | true, ⟨5,_⟩ => right06PortCoverage
  | true, ⟨6,_⟩ => right07PortCoverage
  | true, ⟨7,_⟩ => right08PortCoverage
  | true, ⟨8,_⟩ => right09PortCoverage
  | true, ⟨9,_⟩ => right10PortCoverage
  | true, ⟨10,_⟩ => right11PortCoverage
  | true, ⟨11,_⟩ => right12PortCoverage
  | true, ⟨12,_⟩ => right13PortCoverage
  | true, ⟨13,_⟩ => right14PortCoverage
  | true, ⟨14,_⟩ => right15PortCoverage
  | true, ⟨15,_⟩ => right16PortCoverage
  | true, ⟨16,_⟩ => right17PortCoverage
  | true, ⟨17,_⟩ => right18PortCoverage
  | true, ⟨18,_⟩ => right19PortCoverage
  | true, ⟨19,_⟩ => right20PortCoverage
  | true, ⟨20,_⟩ => right21PortCoverage
  | true, ⟨21,_⟩ => right22PortCoverage
  | true, ⟨22,_⟩ => right23PortCoverage
  | true, ⟨23,_⟩ => right24PortCoverage
  | true, ⟨24,_⟩ => right25PortCoverage
  | true, ⟨25,_⟩ => right26PortCoverage
  | true, ⟨26,_⟩ => right27PortCoverage
  | true, ⟨27,_⟩ => right28PortCoverage
  | true, ⟨28,_⟩ => right29PortCoverage
  | true, ⟨29,_⟩ => right30PortCoverage
  | true, ⟨30,_⟩ => right31PortCoverage
  | true, ⟨n+31,h⟩ => False.elim (by omega)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
