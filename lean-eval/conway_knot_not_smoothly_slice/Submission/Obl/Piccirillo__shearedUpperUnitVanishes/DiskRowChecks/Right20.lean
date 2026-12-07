-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right20Cache.ops right20Crossing right20Layout

private theorem right20Port0 : audit (right20Cache.portBook.validAt portCodec (right20Crossing.matchPorts right20Layout)) 0 84 = true := by decide +kernel

theorem right20Port : ∀ i < right20Cache.portBook.size, (right20Cache.portBook.validAt portCodec (right20Crossing.matchPorts right20Layout)) i = true :=
  fun i hi => audit_at right20Port0 (Nat.zero_le i) hi

private theorem right20Source0 : audit (checkOld op right19Reduced right20Expanded right20Chart) 0 256 = true := by decide +kernel

private theorem right20Source256 : audit (checkOld op right19Reduced right20Expanded right20Chart) 256 156 = true := by decide +kernel

private theorem right20Source0N412 : audit (checkOld op right19Reduced right20Expanded right20Chart) 0 412 = true :=
  @audit_join _ 0 256 156 right20Source0 right20Source256

private theorem right20Source : ∀ i < right19Reduced.size, (checkOld op right19Reduced right20Expanded right20Chart) i = true :=
  fun i hi => audit_at right20Source0N412 (Nat.zero_le i) hi

private theorem right20Target0 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 0 64 = true := by decide +kernel

private theorem right20Target64 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 64 64 = true := by decide +kernel

private theorem right20Target128 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 128 64 = true := by decide +kernel

private theorem right20Target192 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 192 64 = true := by decide +kernel

private theorem right20Target256 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 256 64 = true := by decide +kernel

private theorem right20Target320 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 320 32 = true := by decide +kernel

private theorem right20Target0N128 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right20Target0 right20Target64

private theorem right20Target128N128 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right20Target128 right20Target192

private theorem right20Target256N96 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 256 96 = true :=
  @audit_join _ 256 64 32 right20Target256 right20Target320

private theorem right20Target0N256 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right20Target0N128 right20Target128N128

private theorem right20Target0N352 : audit (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) 0 352 = true :=
  @audit_join _ 0 256 96 right20Target0N256 right20Target256N96

private theorem right20TargetChecked : ∀ i < right20Expanded.size, (CheckedRows.check right20Cache op right20Crossing right19Reduced right20Expanded right20Chart) i = true :=
  fun i hi => audit_at right20Target0N352 (Nat.zero_le i) hi

private theorem right20Target : ∀ i < right20Expanded.size,
    checkNew op right20Crossing right19Reduced right20Expanded right20Chart i = true :=
  fun i hi => (CheckedRows.check_sound right20Cache right20Crossing right20Layout right19Reduced right20Expanded right20Chart i (right20TargetChecked i hi)).1

theorem right20CoveredRows : ∀ i < right20Expanded.size,
    Coverage.fromRow right20Cache.liftBook right19Reduced (right20Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right20Cache right20Crossing right20Layout right19Reduced right20Expanded right20Chart i (right20TargetChecked i hi)).2

theorem right20Ports : (right20Cache.ops right20Crossing right20Layout).ports = (right20Crossing.geometry right19Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right20Port

theorem right20Rows : Extension right20Crossing right19Reduced right20Expanded right20Chart.fromId right20Chart.idOf (right20Cache.ops right20Crossing right20Layout) :=
  extension_of_port_checks op _ _ _ _ right20Ports right20Source right20Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
