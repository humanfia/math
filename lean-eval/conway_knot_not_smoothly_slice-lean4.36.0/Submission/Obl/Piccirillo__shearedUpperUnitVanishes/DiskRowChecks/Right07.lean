-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right07Cache.ops right07Crossing right07Layout

private theorem right07Port0 : audit (right07Cache.portBook.validAt portCodec (right07Crossing.matchPorts right07Layout)) 0 28 = true := by decide +kernel

theorem right07Port : ∀ i < right07Cache.portBook.size, (right07Cache.portBook.validAt portCodec (right07Crossing.matchPorts right07Layout)) i = true :=
  fun i hi => audit_at right07Port0 (Nat.zero_le i) hi

private theorem right07Source0 : audit (checkOld op right06Reduced right07Expanded right07Chart) 0 32 = true := by decide +kernel

private theorem right07Source : ∀ i < right06Reduced.size, (checkOld op right06Reduced right07Expanded right07Chart) i = true :=
  fun i hi => audit_at right07Source0 (Nat.zero_le i) hi

private theorem right07Target0 : audit (CheckedRows.check right07Cache op right07Crossing right06Reduced right07Expanded right07Chart) 0 38 = true := by decide +kernel

private theorem right07TargetChecked : ∀ i < right07Expanded.size, (CheckedRows.check right07Cache op right07Crossing right06Reduced right07Expanded right07Chart) i = true :=
  fun i hi => audit_at right07Target0 (Nat.zero_le i) hi

private theorem right07Target : ∀ i < right07Expanded.size,
    checkNew op right07Crossing right06Reduced right07Expanded right07Chart i = true :=
  fun i hi => (CheckedRows.check_sound right07Cache right07Crossing right07Layout right06Reduced right07Expanded right07Chart i (right07TargetChecked i hi)).1

theorem right07CoveredRows : ∀ i < right07Expanded.size,
    Coverage.fromRow right07Cache.liftBook right06Reduced (right07Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right07Cache right07Crossing right07Layout right06Reduced right07Expanded right07Chart i (right07TargetChecked i hi)).2

theorem right07Ports : (right07Cache.ops right07Crossing right07Layout).ports = (right07Crossing.geometry right06Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right07Port

theorem right07Rows : Extension right07Crossing right06Reduced right07Expanded right07Chart.fromId right07Chart.idOf (right07Cache.ops right07Crossing right07Layout) :=
  extension_of_port_checks op _ _ _ _ right07Ports right07Source right07Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
