-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left08Cache.ops left08Crossing left08Layout

private theorem left08Port0 : audit (left08Cache.portBook.validAt portCodec (left08Crossing.matchPorts left08Layout)) 0 26 = true := by decide +kernel

theorem left08Port : ∀ i < left08Cache.portBook.size, (left08Cache.portBook.validAt portCodec (left08Crossing.matchPorts left08Layout)) i = true :=
  fun i hi => audit_at left08Port0 (Nat.zero_le i) hi

private theorem left08Source0 : audit (checkOld op left07Reduced left08Expanded left08Chart) 0 44 = true := by decide +kernel

private theorem left08Source : ∀ i < left07Reduced.size, (checkOld op left07Reduced left08Expanded left08Chart) i = true :=
  fun i hi => audit_at left08Source0 (Nat.zero_le i) hi

private theorem left08Target0 : audit (CheckedRows.check left08Cache op left08Crossing left07Reduced left08Expanded left08Chart) 0 56 = true := by decide +kernel

private theorem left08TargetChecked : ∀ i < left08Expanded.size, (CheckedRows.check left08Cache op left08Crossing left07Reduced left08Expanded left08Chart) i = true :=
  fun i hi => audit_at left08Target0 (Nat.zero_le i) hi

private theorem left08Target : ∀ i < left08Expanded.size,
    checkNew op left08Crossing left07Reduced left08Expanded left08Chart i = true :=
  fun i hi => (CheckedRows.check_sound left08Cache left08Crossing left08Layout left07Reduced left08Expanded left08Chart i (left08TargetChecked i hi)).1

theorem left08CoveredRows : ∀ i < left08Expanded.size,
    Coverage.fromRow left08Cache.liftBook left07Reduced (left08Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left08Cache left08Crossing left08Layout left07Reduced left08Expanded left08Chart i (left08TargetChecked i hi)).2

theorem left08Ports : (left08Cache.ops left08Crossing left08Layout).ports = (left08Crossing.geometry left07Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left08Port

theorem left08Rows : Extension left08Crossing left07Reduced left08Expanded left08Chart.fromId left08Chart.idOf (left08Cache.ops left08Crossing left08Layout) :=
  extension_of_port_checks op _ _ _ _ left08Ports left08Source left08Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
