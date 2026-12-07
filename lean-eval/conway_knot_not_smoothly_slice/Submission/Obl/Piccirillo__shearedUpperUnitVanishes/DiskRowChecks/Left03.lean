-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left03Cache.ops left03Crossing left03Layout

private theorem left03Port0 : audit (left03Cache.portBook.validAt portCodec (left03Crossing.matchPorts left03Layout)) 0 4 = true := by decide +kernel

theorem left03Port : ∀ i < left03Cache.portBook.size, (left03Cache.portBook.validAt portCodec (left03Crossing.matchPorts left03Layout)) i = true :=
  fun i hi => audit_at left03Port0 (Nat.zero_le i) hi

private theorem left03Source0 : audit (checkOld op left02Reduced left03Expanded left03Chart) 0 5 = true := by decide +kernel

private theorem left03Source : ∀ i < left02Reduced.size, (checkOld op left02Reduced left03Expanded left03Chart) i = true :=
  fun i hi => audit_at left03Source0 (Nat.zero_le i) hi

private theorem left03Target0 : audit (CheckedRows.check left03Cache op left03Crossing left02Reduced left03Expanded left03Chart) 0 6 = true := by decide +kernel

private theorem left03TargetChecked : ∀ i < left03Expanded.size, (CheckedRows.check left03Cache op left03Crossing left02Reduced left03Expanded left03Chart) i = true :=
  fun i hi => audit_at left03Target0 (Nat.zero_le i) hi

private theorem left03Target : ∀ i < left03Expanded.size,
    checkNew op left03Crossing left02Reduced left03Expanded left03Chart i = true :=
  fun i hi => (CheckedRows.check_sound left03Cache left03Crossing left03Layout left02Reduced left03Expanded left03Chart i (left03TargetChecked i hi)).1

theorem left03CoveredRows : ∀ i < left03Expanded.size,
    Coverage.fromRow left03Cache.liftBook left02Reduced (left03Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left03Cache left03Crossing left03Layout left02Reduced left03Expanded left03Chart i (left03TargetChecked i hi)).2

theorem left03Ports : (left03Cache.ops left03Crossing left03Layout).ports = (left03Crossing.geometry left02Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left03Port

theorem left03Rows : Extension left03Crossing left02Reduced left03Expanded left03Chart.fromId left03Chart.idOf (left03Cache.ops left03Crossing left03Layout) :=
  extension_of_port_checks op _ _ _ _ left03Ports left03Source left03Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
