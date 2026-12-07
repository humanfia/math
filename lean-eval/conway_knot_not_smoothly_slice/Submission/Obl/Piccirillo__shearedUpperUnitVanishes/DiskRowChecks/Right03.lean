-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right03Cache.ops right03Crossing right03Layout

private theorem right03Port0 : audit (right03Cache.portBook.validAt portCodec (right03Crossing.matchPorts right03Layout)) 0 8 = true := by decide +kernel

theorem right03Port : ∀ i < right03Cache.portBook.size, (right03Cache.portBook.validAt portCodec (right03Crossing.matchPorts right03Layout)) i = true :=
  fun i hi => audit_at right03Port0 (Nat.zero_le i) hi

private theorem right03Source0 : audit (checkOld op right02Reduced right03Expanded right03Chart) 0 4 = true := by decide +kernel

private theorem right03Source : ∀ i < right02Reduced.size, (checkOld op right02Reduced right03Expanded right03Chart) i = true :=
  fun i hi => audit_at right03Source0 (Nat.zero_le i) hi

private theorem right03Target0 : audit (CheckedRows.check right03Cache op right03Crossing right02Reduced right03Expanded right03Chart) 0 9 = true := by decide +kernel

private theorem right03TargetChecked : ∀ i < right03Expanded.size, (CheckedRows.check right03Cache op right03Crossing right02Reduced right03Expanded right03Chart) i = true :=
  fun i hi => audit_at right03Target0 (Nat.zero_le i) hi

private theorem right03Target : ∀ i < right03Expanded.size,
    checkNew op right03Crossing right02Reduced right03Expanded right03Chart i = true :=
  fun i hi => (CheckedRows.check_sound right03Cache right03Crossing right03Layout right02Reduced right03Expanded right03Chart i (right03TargetChecked i hi)).1

theorem right03CoveredRows : ∀ i < right03Expanded.size,
    Coverage.fromRow right03Cache.liftBook right02Reduced (right03Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right03Cache right03Crossing right03Layout right02Reduced right03Expanded right03Chart i (right03TargetChecked i hi)).2

theorem right03Ports : (right03Cache.ops right03Crossing right03Layout).ports = (right03Crossing.geometry right02Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right03Port

theorem right03Rows : Extension right03Crossing right02Reduced right03Expanded right03Chart.fromId right03Chart.idOf (right03Cache.ops right03Crossing right03Layout) :=
  extension_of_port_checks op _ _ _ _ right03Ports right03Source right03Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
