-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left11Cache.ops left11Crossing left11Layout

private theorem left11Port0 : audit (left11Cache.portBook.validAt portCodec (left11Crossing.matchPorts left11Layout)) 0 80 = true := by decide +kernel

theorem left11Port : ∀ i < left11Cache.portBook.size, (left11Cache.portBook.validAt portCodec (left11Crossing.matchPorts left11Layout)) i = true :=
  fun i hi => audit_at left11Port0 (Nat.zero_le i) hi

private theorem left11Source0 : audit (checkOld op left10Reduced left11Expanded left11Chart) 0 200 = true := by decide +kernel

private theorem left11Source : ∀ i < left10Reduced.size, (checkOld op left10Reduced left11Expanded left11Chart) i = true :=
  fun i hi => audit_at left11Source0 (Nat.zero_le i) hi

private theorem left11Target0 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 0 64 = true := by decide +kernel

private theorem left11Target64 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 64 64 = true := by decide +kernel

private theorem left11Target128 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 128 64 = true := by decide +kernel

private theorem left11Target192 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 192 48 = true := by decide +kernel

private theorem left11Target0N128 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left11Target0 left11Target64

private theorem left11Target128N112 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 128 112 = true :=
  @audit_join _ 128 64 48 left11Target128 left11Target192

private theorem left11Target0N240 : audit (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) 0 240 = true :=
  @audit_join _ 0 128 112 left11Target0N128 left11Target128N112

private theorem left11TargetChecked : ∀ i < left11Expanded.size, (CheckedRows.check left11Cache op left11Crossing left10Reduced left11Expanded left11Chart) i = true :=
  fun i hi => audit_at left11Target0N240 (Nat.zero_le i) hi

private theorem left11Target : ∀ i < left11Expanded.size,
    checkNew op left11Crossing left10Reduced left11Expanded left11Chart i = true :=
  fun i hi => (CheckedRows.check_sound left11Cache left11Crossing left11Layout left10Reduced left11Expanded left11Chart i (left11TargetChecked i hi)).1

theorem left11CoveredRows : ∀ i < left11Expanded.size,
    Coverage.fromRow left11Cache.liftBook left10Reduced (left11Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left11Cache left11Crossing left11Layout left10Reduced left11Expanded left11Chart i (left11TargetChecked i hi)).2

theorem left11Ports : (left11Cache.ops left11Crossing left11Layout).ports = (left11Crossing.geometry left10Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left11Port

theorem left11Rows : Extension left11Crossing left10Reduced left11Expanded left11Chart.fromId left11Chart.idOf (left11Cache.ops left11Crossing left11Layout) :=
  extension_of_port_checks op _ _ _ _ left11Ports left11Source left11Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
