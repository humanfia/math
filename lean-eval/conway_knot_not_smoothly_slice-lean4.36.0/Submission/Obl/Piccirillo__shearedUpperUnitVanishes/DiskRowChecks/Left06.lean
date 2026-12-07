-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left06Cache.ops left06Crossing left06Layout

private theorem left06Port0 : audit (left06Cache.portBook.validAt portCodec (left06Crossing.matchPorts left06Layout)) 0 10 = true := by decide +kernel

theorem left06Port : ∀ i < left06Cache.portBook.size, (left06Cache.portBook.validAt portCodec (left06Crossing.matchPorts left06Layout)) i = true :=
  fun i hi => audit_at left06Port0 (Nat.zero_le i) hi

private theorem left06Source0 : audit (checkOld op left05Reduced left06Expanded left06Chart) 0 18 = true := by decide +kernel

private theorem left06Source : ∀ i < left05Reduced.size, (checkOld op left05Reduced left06Expanded left06Chart) i = true :=
  fun i hi => audit_at left06Source0 (Nat.zero_le i) hi

private theorem left06Target0 : audit (CheckedRows.check left06Cache op left06Crossing left05Reduced left06Expanded left06Chart) 0 20 = true := by decide +kernel

private theorem left06TargetChecked : ∀ i < left06Expanded.size, (CheckedRows.check left06Cache op left06Crossing left05Reduced left06Expanded left06Chart) i = true :=
  fun i hi => audit_at left06Target0 (Nat.zero_le i) hi

private theorem left06Target : ∀ i < left06Expanded.size,
    checkNew op left06Crossing left05Reduced left06Expanded left06Chart i = true :=
  fun i hi => (CheckedRows.check_sound left06Cache left06Crossing left06Layout left05Reduced left06Expanded left06Chart i (left06TargetChecked i hi)).1

theorem left06CoveredRows : ∀ i < left06Expanded.size,
    Coverage.fromRow left06Cache.liftBook left05Reduced (left06Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left06Cache left06Crossing left06Layout left05Reduced left06Expanded left06Chart i (left06TargetChecked i hi)).2

theorem left06Ports : (left06Cache.ops left06Crossing left06Layout).ports = (left06Crossing.geometry left05Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left06Port

theorem left06Rows : Extension left06Crossing left05Reduced left06Expanded left06Chart.fromId left06Chart.idOf (left06Cache.ops left06Crossing left06Layout) :=
  extension_of_port_checks op _ _ _ _ left06Ports left06Source left06Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
