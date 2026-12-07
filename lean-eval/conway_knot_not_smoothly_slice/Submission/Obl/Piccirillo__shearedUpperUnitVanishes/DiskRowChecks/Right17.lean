-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right16

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right17Cache.ops right17Crossing right17Layout

private theorem right17Port0 : audit (right17Cache.portBook.validAt portCodec (right17Crossing.matchPorts right17Layout)) 0 84 = true := by decide +kernel

theorem right17Port : ∀ i < right17Cache.portBook.size, (right17Cache.portBook.validAt portCodec (right17Crossing.matchPorts right17Layout)) i = true :=
  fun i hi => audit_at right17Port0 (Nat.zero_le i) hi

private theorem right17Source0 : audit (checkOld op right16Reduced right17Expanded right17Chart) 0 256 = true := by decide +kernel

private theorem right17Source256 : audit (checkOld op right16Reduced right17Expanded right17Chart) 256 68 = true := by decide +kernel

private theorem right17Source0N324 : audit (checkOld op right16Reduced right17Expanded right17Chart) 0 324 = true :=
  @audit_join _ 0 256 68 right17Source0 right17Source256

private theorem right17Source : ∀ i < right16Reduced.size, (checkOld op right16Reduced right17Expanded right17Chart) i = true :=
  fun i hi => audit_at right17Source0N324 (Nat.zero_le i) hi

private theorem right17Target0 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 0 64 = true := by decide +kernel

private theorem right17Target64 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 64 64 = true := by decide +kernel

private theorem right17Target128 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 128 64 = true := by decide +kernel

private theorem right17Target192 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 192 64 = true := by decide +kernel

private theorem right17Target256 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 256 64 = true := by decide +kernel

private theorem right17Target320 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 320 60 = true := by decide +kernel

private theorem right17Target0N128 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right17Target0 right17Target64

private theorem right17Target128N128 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right17Target128 right17Target192

private theorem right17Target256N124 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 256 124 = true :=
  @audit_join _ 256 64 60 right17Target256 right17Target320

private theorem right17Target0N256 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right17Target0N128 right17Target128N128

private theorem right17Target0N380 : audit (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) 0 380 = true :=
  @audit_join _ 0 256 124 right17Target0N256 right17Target256N124

private theorem right17TargetChecked : ∀ i < right17Expanded.size, (CheckedRows.check right17Cache op right17Crossing right16Reduced right17Expanded right17Chart) i = true :=
  fun i hi => audit_at right17Target0N380 (Nat.zero_le i) hi

private theorem right17Target : ∀ i < right17Expanded.size,
    checkNew op right17Crossing right16Reduced right17Expanded right17Chart i = true :=
  fun i hi => (CheckedRows.check_sound right17Cache right17Crossing right17Layout right16Reduced right17Expanded right17Chart i (right17TargetChecked i hi)).1

theorem right17CoveredRows : ∀ i < right17Expanded.size,
    Coverage.fromRow right17Cache.liftBook right16Reduced (right17Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right17Cache right17Crossing right17Layout right16Reduced right17Expanded right17Chart i (right17TargetChecked i hi)).2

theorem right17Ports : (right17Cache.ops right17Crossing right17Layout).ports = (right17Crossing.geometry right16Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right17Port

theorem right17Rows : Extension right17Crossing right16Reduced right17Expanded right17Chart.fromId right17Chart.idOf (right17Cache.ops right17Crossing right17Layout) :=
  extension_of_port_checks op _ _ _ _ right17Ports right17Source right17Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
