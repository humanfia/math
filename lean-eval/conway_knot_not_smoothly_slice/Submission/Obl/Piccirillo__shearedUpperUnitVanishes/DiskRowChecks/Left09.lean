-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left09Cache.ops left09Crossing left09Layout

private theorem left09Port0 : audit (left09Cache.portBook.validAt portCodec (left09Crossing.matchPorts left09Layout)) 0 52 = true := by decide +kernel

theorem left09Port : ∀ i < left09Cache.portBook.size, (left09Cache.portBook.validAt portCodec (left09Crossing.matchPorts left09Layout)) i = true :=
  fun i hi => audit_at left09Port0 (Nat.zero_le i) hi

private theorem left09Source0 : audit (checkOld op left08Reduced left09Expanded left09Chart) 0 56 = true := by decide +kernel

private theorem left09Source : ∀ i < left08Reduced.size, (checkOld op left08Reduced left09Expanded left09Chart) i = true :=
  fun i hi => audit_at left09Source0 (Nat.zero_le i) hi

private theorem left09Target0 : audit (CheckedRows.check left09Cache op left09Crossing left08Reduced left09Expanded left09Chart) 0 64 = true := by decide +kernel

private theorem left09Target64 : audit (CheckedRows.check left09Cache op left09Crossing left08Reduced left09Expanded left09Chart) 64 56 = true := by decide +kernel

private theorem left09Target0N120 : audit (CheckedRows.check left09Cache op left09Crossing left08Reduced left09Expanded left09Chart) 0 120 = true :=
  @audit_join _ 0 64 56 left09Target0 left09Target64

private theorem left09TargetChecked : ∀ i < left09Expanded.size, (CheckedRows.check left09Cache op left09Crossing left08Reduced left09Expanded left09Chart) i = true :=
  fun i hi => audit_at left09Target0N120 (Nat.zero_le i) hi

private theorem left09Target : ∀ i < left09Expanded.size,
    checkNew op left09Crossing left08Reduced left09Expanded left09Chart i = true :=
  fun i hi => (CheckedRows.check_sound left09Cache left09Crossing left09Layout left08Reduced left09Expanded left09Chart i (left09TargetChecked i hi)).1

theorem left09CoveredRows : ∀ i < left09Expanded.size,
    Coverage.fromRow left09Cache.liftBook left08Reduced (left09Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left09Cache left09Crossing left09Layout left08Reduced left09Expanded left09Chart i (left09TargetChecked i hi)).2

theorem left09Ports : (left09Cache.ops left09Crossing left09Layout).ports = (left09Crossing.geometry left08Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left09Port

theorem left09Rows : Extension left09Crossing left08Reduced left09Expanded left09Chart.fromId left09Chart.idOf (left09Cache.ops left09Crossing left09Layout) :=
  extension_of_port_checks op _ _ _ _ left09Ports left09Source left09Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
