-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right04Cache.ops right04Crossing right04Layout

private theorem right04Port0 : audit (right04Cache.portBook.validAt portCodec (right04Crossing.matchPorts right04Layout)) 0 10 = true := by decide +kernel

theorem right04Port : ∀ i < right04Cache.portBook.size, (right04Cache.portBook.validAt portCodec (right04Crossing.matchPorts right04Layout)) i = true :=
  fun i hi => audit_at right04Port0 (Nat.zero_le i) hi

private theorem right04Source0 : audit (checkOld op right03Reduced right04Expanded right04Chart) 0 9 = true := by decide +kernel

private theorem right04Source : ∀ i < right03Reduced.size, (checkOld op right03Reduced right04Expanded right04Chart) i = true :=
  fun i hi => audit_at right04Source0 (Nat.zero_le i) hi

private theorem right04Target0 : audit (CheckedRows.check right04Cache op right04Crossing right03Reduced right04Expanded right04Chart) 0 10 = true := by decide +kernel

private theorem right04TargetChecked : ∀ i < right04Expanded.size, (CheckedRows.check right04Cache op right04Crossing right03Reduced right04Expanded right04Chart) i = true :=
  fun i hi => audit_at right04Target0 (Nat.zero_le i) hi

private theorem right04Target : ∀ i < right04Expanded.size,
    checkNew op right04Crossing right03Reduced right04Expanded right04Chart i = true :=
  fun i hi => (CheckedRows.check_sound right04Cache right04Crossing right04Layout right03Reduced right04Expanded right04Chart i (right04TargetChecked i hi)).1

theorem right04CoveredRows : ∀ i < right04Expanded.size,
    Coverage.fromRow right04Cache.liftBook right03Reduced (right04Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right04Cache right04Crossing right04Layout right03Reduced right04Expanded right04Chart i (right04TargetChecked i hi)).2

theorem right04Ports : (right04Cache.ops right04Crossing right04Layout).ports = (right04Crossing.geometry right03Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right04Port

theorem right04Rows : Extension right04Crossing right03Reduced right04Expanded right04Chart.fromId right04Chart.idOf (right04Cache.ops right04Crossing right04Layout) :=
  extension_of_port_checks op _ _ _ _ right04Ports right04Source right04Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
