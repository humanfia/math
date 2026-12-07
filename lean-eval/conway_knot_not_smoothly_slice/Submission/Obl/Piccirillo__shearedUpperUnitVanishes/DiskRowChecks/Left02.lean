-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left02Cache.ops left02Crossing left02Layout

private theorem left02Port0 : audit (left02Cache.portBook.validAt portCodec (left02Crossing.matchPorts left02Layout)) 0 4 = true := by decide +kernel

theorem left02Port : ∀ i < left02Cache.portBook.size, (left02Cache.portBook.validAt portCodec (left02Crossing.matchPorts left02Layout)) i = true :=
  fun i hi => audit_at left02Port0 (Nat.zero_le i) hi

private theorem left02Source0 : audit (checkOld op left01Reduced left02Expanded left02Chart) 0 2 = true := by decide +kernel

private theorem left02Source : ∀ i < left01Reduced.size, (checkOld op left01Reduced left02Expanded left02Chart) i = true :=
  fun i hi => audit_at left02Source0 (Nat.zero_le i) hi

private theorem left02Target0 : audit (CheckedRows.check left02Cache op left02Crossing left01Reduced left02Expanded left02Chart) 0 5 = true := by decide +kernel

private theorem left02TargetChecked : ∀ i < left02Expanded.size, (CheckedRows.check left02Cache op left02Crossing left01Reduced left02Expanded left02Chart) i = true :=
  fun i hi => audit_at left02Target0 (Nat.zero_le i) hi

private theorem left02Target : ∀ i < left02Expanded.size,
    checkNew op left02Crossing left01Reduced left02Expanded left02Chart i = true :=
  fun i hi => (CheckedRows.check_sound left02Cache left02Crossing left02Layout left01Reduced left02Expanded left02Chart i (left02TargetChecked i hi)).1

theorem left02CoveredRows : ∀ i < left02Expanded.size,
    Coverage.fromRow left02Cache.liftBook left01Reduced (left02Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left02Cache left02Crossing left02Layout left01Reduced left02Expanded left02Chart i (left02TargetChecked i hi)).2

theorem left02Ports : (left02Cache.ops left02Crossing left02Layout).ports = (left02Crossing.geometry left01Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left02Port

theorem left02Rows : Extension left02Crossing left01Reduced left02Expanded left02Chart.fromId left02Chart.idOf (left02Cache.ops left02Crossing left02Layout) :=
  extension_of_port_checks op _ _ _ _ left02Ports left02Source left02Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
