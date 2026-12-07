-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left07Cache.ops left07Crossing left07Layout

private theorem left07Port0 : audit (left07Cache.portBook.validAt portCodec (left07Crossing.matchPorts left07Layout)) 0 20 = true := by decide +kernel

theorem left07Port : ∀ i < left07Cache.portBook.size, (left07Cache.portBook.validAt portCodec (left07Crossing.matchPorts left07Layout)) i = true :=
  fun i hi => audit_at left07Port0 (Nat.zero_le i) hi

private theorem left07Source0 : audit (checkOld op left06Reduced left07Expanded left07Chart) 0 20 = true := by decide +kernel

private theorem left07Source : ∀ i < left06Reduced.size, (checkOld op left06Reduced left07Expanded left07Chart) i = true :=
  fun i hi => audit_at left07Source0 (Nat.zero_le i) hi

private theorem left07Target0 : audit (CheckedRows.check left07Cache op left07Crossing left06Reduced left07Expanded left07Chart) 0 44 = true := by decide +kernel

private theorem left07TargetChecked : ∀ i < left07Expanded.size, (CheckedRows.check left07Cache op left07Crossing left06Reduced left07Expanded left07Chart) i = true :=
  fun i hi => audit_at left07Target0 (Nat.zero_le i) hi

private theorem left07Target : ∀ i < left07Expanded.size,
    checkNew op left07Crossing left06Reduced left07Expanded left07Chart i = true :=
  fun i hi => (CheckedRows.check_sound left07Cache left07Crossing left07Layout left06Reduced left07Expanded left07Chart i (left07TargetChecked i hi)).1

theorem left07CoveredRows : ∀ i < left07Expanded.size,
    Coverage.fromRow left07Cache.liftBook left06Reduced (left07Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left07Cache left07Crossing left07Layout left06Reduced left07Expanded left07Chart i (left07TargetChecked i hi)).2

theorem left07Ports : (left07Cache.ops left07Crossing left07Layout).ports = (left07Crossing.geometry left06Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left07Port

theorem left07Rows : Extension left07Crossing left06Reduced left07Expanded left07Chart.fromId left07Chart.idOf (left07Cache.ops left07Crossing left07Layout) :=
  extension_of_port_checks op _ _ _ _ left07Ports left07Source left07Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
