-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right05Cache.ops right05Crossing right05Layout

private theorem right05Port0 : audit (right05Cache.portBook.validAt portCodec (right05Crossing.matchPorts right05Layout)) 0 20 = true := by decide +kernel

theorem right05Port : ∀ i < right05Cache.portBook.size, (right05Cache.portBook.validAt portCodec (right05Crossing.matchPorts right05Layout)) i = true :=
  fun i hi => audit_at right05Port0 (Nat.zero_le i) hi

private theorem right05Source0 : audit (checkOld op right04Reduced right05Expanded right05Chart) 0 10 = true := by decide +kernel

private theorem right05Source : ∀ i < right04Reduced.size, (checkOld op right04Reduced right05Expanded right05Chart) i = true :=
  fun i hi => audit_at right05Source0 (Nat.zero_le i) hi

private theorem right05Target0 : audit (CheckedRows.check right05Cache op right05Crossing right04Reduced right05Expanded right05Chart) 0 22 = true := by decide +kernel

private theorem right05TargetChecked : ∀ i < right05Expanded.size, (CheckedRows.check right05Cache op right05Crossing right04Reduced right05Expanded right05Chart) i = true :=
  fun i hi => audit_at right05Target0 (Nat.zero_le i) hi

private theorem right05Target : ∀ i < right05Expanded.size,
    checkNew op right05Crossing right04Reduced right05Expanded right05Chart i = true :=
  fun i hi => (CheckedRows.check_sound right05Cache right05Crossing right05Layout right04Reduced right05Expanded right05Chart i (right05TargetChecked i hi)).1

theorem right05CoveredRows : ∀ i < right05Expanded.size,
    Coverage.fromRow right05Cache.liftBook right04Reduced (right05Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right05Cache right05Crossing right05Layout right04Reduced right05Expanded right05Chart i (right05TargetChecked i hi)).2

theorem right05Ports : (right05Cache.ops right05Crossing right05Layout).ports = (right05Crossing.geometry right04Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right05Port

theorem right05Rows : Extension right05Crossing right04Reduced right05Expanded right05Chart.fromId right05Chart.idOf (right05Cache.ops right05Crossing right05Layout) :=
  extension_of_port_checks op _ _ _ _ right05Ports right05Source right05Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
