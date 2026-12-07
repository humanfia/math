-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right10Cache.ops right10Crossing right10Layout

private theorem right10Port0 : audit (right10Cache.portBook.validAt portCodec (right10Crossing.matchPorts right10Layout)) 0 28 = true := by decide +kernel

theorem right10Port : ∀ i < right10Cache.portBook.size, (right10Cache.portBook.validAt portCodec (right10Crossing.matchPorts right10Layout)) i = true :=
  fun i hi => audit_at right10Port0 (Nat.zero_le i) hi

private theorem right10Source0 : audit (checkOld op right09Reduced right10Expanded right10Chart) 0 52 = true := by decide +kernel

private theorem right10Source : ∀ i < right09Reduced.size, (checkOld op right09Reduced right10Expanded right10Chart) i = true :=
  fun i hi => audit_at right10Source0 (Nat.zero_le i) hi

private theorem right10Target0 : audit (CheckedRows.check right10Cache op right10Crossing right09Reduced right10Expanded right10Chart) 0 64 = true := by decide +kernel

private theorem right10TargetChecked : ∀ i < right10Expanded.size, (CheckedRows.check right10Cache op right10Crossing right09Reduced right10Expanded right10Chart) i = true :=
  fun i hi => audit_at right10Target0 (Nat.zero_le i) hi

private theorem right10Target : ∀ i < right10Expanded.size,
    checkNew op right10Crossing right09Reduced right10Expanded right10Chart i = true :=
  fun i hi => (CheckedRows.check_sound right10Cache right10Crossing right10Layout right09Reduced right10Expanded right10Chart i (right10TargetChecked i hi)).1

theorem right10CoveredRows : ∀ i < right10Expanded.size,
    Coverage.fromRow right10Cache.liftBook right09Reduced (right10Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right10Cache right10Crossing right10Layout right09Reduced right10Expanded right10Chart i (right10TargetChecked i hi)).2

theorem right10Ports : (right10Cache.ops right10Crossing right10Layout).ports = (right10Crossing.geometry right09Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right10Port

theorem right10Rows : Extension right10Crossing right09Reduced right10Expanded right10Chart.fromId right10Chart.idOf (right10Cache.ops right10Crossing right10Layout) :=
  extension_of_port_checks op _ _ _ _ right10Ports right10Source right10Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
