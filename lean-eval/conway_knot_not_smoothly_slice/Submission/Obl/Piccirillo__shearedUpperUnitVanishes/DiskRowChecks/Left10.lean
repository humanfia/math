-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left10Cache.ops left10Crossing left10Layout

private theorem left10Port0 : audit (left10Cache.portBook.validAt portCodec (left10Crossing.matchPorts left10Layout)) 0 72 = true := by decide +kernel

theorem left10Port : ∀ i < left10Cache.portBook.size, (left10Cache.portBook.validAt portCodec (left10Crossing.matchPorts left10Layout)) i = true :=
  fun i hi => audit_at left10Port0 (Nat.zero_le i) hi

private theorem left10Source0 : audit (checkOld op left09Reduced left10Expanded left10Chart) 0 120 = true := by decide +kernel

private theorem left10Source : ∀ i < left09Reduced.size, (checkOld op left09Reduced left10Expanded left10Chart) i = true :=
  fun i hi => audit_at left10Source0 (Nat.zero_le i) hi

private theorem left10Target0 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 0 64 = true := by decide +kernel

private theorem left10Target64 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 64 64 = true := by decide +kernel

private theorem left10Target128 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 128 64 = true := by decide +kernel

private theorem left10Target192 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 192 8 = true := by decide +kernel

private theorem left10Target0N128 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left10Target0 left10Target64

private theorem left10Target128N72 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 128 72 = true :=
  @audit_join _ 128 64 8 left10Target128 left10Target192

private theorem left10Target0N200 : audit (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) 0 200 = true :=
  @audit_join _ 0 128 72 left10Target0N128 left10Target128N72

private theorem left10TargetChecked : ∀ i < left10Expanded.size, (CheckedRows.check left10Cache op left10Crossing left09Reduced left10Expanded left10Chart) i = true :=
  fun i hi => audit_at left10Target0N200 (Nat.zero_le i) hi

private theorem left10Target : ∀ i < left10Expanded.size,
    checkNew op left10Crossing left09Reduced left10Expanded left10Chart i = true :=
  fun i hi => (CheckedRows.check_sound left10Cache left10Crossing left10Layout left09Reduced left10Expanded left10Chart i (left10TargetChecked i hi)).1

theorem left10CoveredRows : ∀ i < left10Expanded.size,
    Coverage.fromRow left10Cache.liftBook left09Reduced (left10Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left10Cache left10Crossing left10Layout left09Reduced left10Expanded left10Chart i (left10TargetChecked i hi)).2

theorem left10Ports : (left10Cache.ops left10Crossing left10Layout).ports = (left10Crossing.geometry left09Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left10Port

theorem left10Rows : Extension left10Crossing left09Reduced left10Expanded left10Chart.fromId left10Chart.idOf (left10Cache.ops left10Crossing left10Layout) :=
  extension_of_port_checks op _ _ _ _ left10Ports left10Source left10Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
