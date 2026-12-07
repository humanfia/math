-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right02Cache.ops right02Crossing right02Layout

private theorem right02Port0 : audit (right02Cache.portBook.validAt portCodec (right02Crossing.matchPorts right02Layout)) 0 4 = true := by decide +kernel

theorem right02Port : ∀ i < right02Cache.portBook.size, (right02Cache.portBook.validAt portCodec (right02Crossing.matchPorts right02Layout)) i = true :=
  fun i hi => audit_at right02Port0 (Nat.zero_le i) hi

private theorem right02Source0 : audit (checkOld op right01Reduced right02Expanded right02Chart) 0 2 = true := by decide +kernel

private theorem right02Source : ∀ i < right01Reduced.size, (checkOld op right01Reduced right02Expanded right02Chart) i = true :=
  fun i hi => audit_at right02Source0 (Nat.zero_le i) hi

private theorem right02Target0 : audit (CheckedRows.check right02Cache op right02Crossing right01Reduced right02Expanded right02Chart) 0 4 = true := by decide +kernel

private theorem right02TargetChecked : ∀ i < right02Expanded.size, (CheckedRows.check right02Cache op right02Crossing right01Reduced right02Expanded right02Chart) i = true :=
  fun i hi => audit_at right02Target0 (Nat.zero_le i) hi

private theorem right02Target : ∀ i < right02Expanded.size,
    checkNew op right02Crossing right01Reduced right02Expanded right02Chart i = true :=
  fun i hi => (CheckedRows.check_sound right02Cache right02Crossing right02Layout right01Reduced right02Expanded right02Chart i (right02TargetChecked i hi)).1

theorem right02CoveredRows : ∀ i < right02Expanded.size,
    Coverage.fromRow right02Cache.liftBook right01Reduced (right02Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right02Cache right02Crossing right02Layout right01Reduced right02Expanded right02Chart i (right02TargetChecked i hi)).2

theorem right02Ports : (right02Cache.ops right02Crossing right02Layout).ports = (right02Crossing.geometry right01Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right02Port

theorem right02Rows : Extension right02Crossing right01Reduced right02Expanded right02Chart.fromId right02Chart.idOf (right02Cache.ops right02Crossing right02Layout) :=
  extension_of_port_checks op _ _ _ _ right02Ports right02Source right02Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
