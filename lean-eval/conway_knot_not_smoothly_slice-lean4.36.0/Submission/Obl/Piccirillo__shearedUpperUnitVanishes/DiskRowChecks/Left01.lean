-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left01

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left01Cache.ops left01Crossing left01Layout

private theorem left01Port0 : audit (left01Cache.portBook.validAt portCodec (left01Crossing.matchPorts left01Layout)) 0 2 = true := by decide +kernel

theorem left01Port : ∀ i < left01Cache.portBook.size, (left01Cache.portBook.validAt portCodec (left01Crossing.matchPorts left01Layout)) i = true :=
  fun i hi => audit_at left01Port0 (Nat.zero_le i) hi

private theorem left01Source0 : audit (checkOld op emptyDisk left01Expanded left01Chart) 0 1 = true := by decide +kernel

private theorem left01Source : ∀ i < emptyDisk.size, (checkOld op emptyDisk left01Expanded left01Chart) i = true :=
  fun i hi => audit_at left01Source0 (Nat.zero_le i) hi

private theorem left01Target0 : audit (CheckedRows.check left01Cache op left01Crossing emptyDisk left01Expanded left01Chart) 0 2 = true := by decide +kernel

private theorem left01TargetChecked : ∀ i < left01Expanded.size, (CheckedRows.check left01Cache op left01Crossing emptyDisk left01Expanded left01Chart) i = true :=
  fun i hi => audit_at left01Target0 (Nat.zero_le i) hi

private theorem left01Target : ∀ i < left01Expanded.size,
    checkNew op left01Crossing emptyDisk left01Expanded left01Chart i = true :=
  fun i hi => (CheckedRows.check_sound left01Cache left01Crossing left01Layout emptyDisk left01Expanded left01Chart i (left01TargetChecked i hi)).1

theorem left01CoveredRows : ∀ i < left01Expanded.size,
    Coverage.fromRow left01Cache.liftBook emptyDisk (left01Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left01Cache left01Crossing left01Layout emptyDisk left01Expanded left01Chart i (left01TargetChecked i hi)).2

theorem left01Ports : (left01Cache.ops left01Crossing left01Layout).ports = (left01Crossing.geometry emptyDisk).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left01Port

theorem left01Rows : Extension left01Crossing emptyDisk left01Expanded left01Chart.fromId left01Chart.idOf (left01Cache.ops left01Crossing left01Layout) :=
  extension_of_port_checks op _ _ _ _ left01Ports left01Source left01Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
