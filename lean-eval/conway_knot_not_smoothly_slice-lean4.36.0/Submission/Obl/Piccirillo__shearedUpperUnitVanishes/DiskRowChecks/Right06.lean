-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right06Cache.ops right06Crossing right06Layout

private theorem right06Port0 : audit (right06Cache.portBook.validAt portCodec (right06Crossing.matchPorts right06Layout)) 0 26 = true := by decide +kernel

theorem right06Port : ∀ i < right06Cache.portBook.size, (right06Cache.portBook.validAt portCodec (right06Crossing.matchPorts right06Layout)) i = true :=
  fun i hi => audit_at right06Port0 (Nat.zero_le i) hi

private theorem right06Source0 : audit (checkOld op right05Reduced right06Expanded right06Chart) 0 22 = true := by decide +kernel

private theorem right06Source : ∀ i < right05Reduced.size, (checkOld op right05Reduced right06Expanded right06Chart) i = true :=
  fun i hi => audit_at right06Source0 (Nat.zero_le i) hi

private theorem right06Target0 : audit (CheckedRows.check right06Cache op right06Crossing right05Reduced right06Expanded right06Chart) 0 32 = true := by decide +kernel

private theorem right06TargetChecked : ∀ i < right06Expanded.size, (CheckedRows.check right06Cache op right06Crossing right05Reduced right06Expanded right06Chart) i = true :=
  fun i hi => audit_at right06Target0 (Nat.zero_le i) hi

private theorem right06Target : ∀ i < right06Expanded.size,
    checkNew op right06Crossing right05Reduced right06Expanded right06Chart i = true :=
  fun i hi => (CheckedRows.check_sound right06Cache right06Crossing right06Layout right05Reduced right06Expanded right06Chart i (right06TargetChecked i hi)).1

theorem right06CoveredRows : ∀ i < right06Expanded.size,
    Coverage.fromRow right06Cache.liftBook right05Reduced (right06Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right06Cache right06Crossing right06Layout right05Reduced right06Expanded right06Chart i (right06TargetChecked i hi)).2

theorem right06Ports : (right06Cache.ops right06Crossing right06Layout).ports = (right06Crossing.geometry right05Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right06Port

theorem right06Rows : Extension right06Crossing right05Reduced right06Expanded right06Chart.fromId right06Chart.idOf (right06Cache.ops right06Crossing right06Layout) :=
  extension_of_port_checks op _ _ _ _ right06Ports right06Source right06Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
