-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right01

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right01Cache.ops right01Crossing right01Layout

private theorem right01Port0 : audit (right01Cache.portBook.validAt portCodec (right01Crossing.matchPorts right01Layout)) 0 2 = true := by decide +kernel

theorem right01Port : ∀ i < right01Cache.portBook.size, (right01Cache.portBook.validAt portCodec (right01Crossing.matchPorts right01Layout)) i = true :=
  fun i hi => audit_at right01Port0 (Nat.zero_le i) hi

private theorem right01Source0 : audit (checkOld op emptyDisk right01Expanded right01Chart) 0 1 = true := by decide +kernel

private theorem right01Source : ∀ i < emptyDisk.size, (checkOld op emptyDisk right01Expanded right01Chart) i = true :=
  fun i hi => audit_at right01Source0 (Nat.zero_le i) hi

private theorem right01Target0 : audit (CheckedRows.check right01Cache op right01Crossing emptyDisk right01Expanded right01Chart) 0 2 = true := by decide +kernel

private theorem right01TargetChecked : ∀ i < right01Expanded.size, (CheckedRows.check right01Cache op right01Crossing emptyDisk right01Expanded right01Chart) i = true :=
  fun i hi => audit_at right01Target0 (Nat.zero_le i) hi

private theorem right01Target : ∀ i < right01Expanded.size,
    checkNew op right01Crossing emptyDisk right01Expanded right01Chart i = true :=
  fun i hi => (CheckedRows.check_sound right01Cache right01Crossing right01Layout emptyDisk right01Expanded right01Chart i (right01TargetChecked i hi)).1

theorem right01CoveredRows : ∀ i < right01Expanded.size,
    Coverage.fromRow right01Cache.liftBook emptyDisk (right01Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right01Cache right01Crossing right01Layout emptyDisk right01Expanded right01Chart i (right01TargetChecked i hi)).2

theorem right01Ports : (right01Cache.ops right01Crossing right01Layout).ports = (right01Crossing.geometry emptyDisk).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right01Port

theorem right01Rows : Extension right01Crossing emptyDisk right01Expanded right01Chart.fromId right01Chart.idOf (right01Cache.ops right01Crossing right01Layout) :=
  extension_of_port_checks op _ _ _ _ right01Ports right01Source right01Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
