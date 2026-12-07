-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right19Cache.ops right19Crossing right19Layout

private theorem right19Port0 : audit (right19Cache.portBook.validAt portCodec (right19Crossing.matchPorts right19Layout)) 0 84 = true := by decide +kernel

theorem right19Port : ∀ i < right19Cache.portBook.size, (right19Cache.portBook.validAt portCodec (right19Crossing.matchPorts right19Layout)) i = true :=
  fun i hi => audit_at right19Port0 (Nat.zero_le i) hi

private theorem right19Source0 : audit (checkOld op right18Reduced right19Expanded right19Chart) 0 256 = true := by decide +kernel

private theorem right19Source256 : audit (checkOld op right18Reduced right19Expanded right19Chart) 256 178 = true := by decide +kernel

private theorem right19Source0N434 : audit (checkOld op right18Reduced right19Expanded right19Chart) 0 434 = true :=
  @audit_join _ 0 256 178 right19Source0 right19Source256

private theorem right19Source : ∀ i < right18Reduced.size, (checkOld op right18Reduced right19Expanded right19Chart) i = true :=
  fun i hi => audit_at right19Source0N434 (Nat.zero_le i) hi

private theorem right19Target0 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 0 64 = true := by decide +kernel

private theorem right19Target64 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 64 64 = true := by decide +kernel

private theorem right19Target128 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 128 64 = true := by decide +kernel

private theorem right19Target192 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 192 64 = true := by decide +kernel

private theorem right19Target256 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 256 64 = true := by decide +kernel

private theorem right19Target320 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 320 64 = true := by decide +kernel

private theorem right19Target384 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 384 28 = true := by decide +kernel

private theorem right19Target0N128 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right19Target0 right19Target64

private theorem right19Target128N128 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right19Target128 right19Target192

private theorem right19Target256N128 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 256 128 = true :=
  @audit_join _ 256 64 64 right19Target256 right19Target320

private theorem right19Target0N256 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right19Target0N128 right19Target128N128

private theorem right19Target256N156 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 256 156 = true :=
  @audit_join _ 256 128 28 right19Target256N128 right19Target384

private theorem right19Target0N412 : audit (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) 0 412 = true :=
  @audit_join _ 0 256 156 right19Target0N256 right19Target256N156

private theorem right19TargetChecked : ∀ i < right19Expanded.size, (CheckedRows.check right19Cache op right19Crossing right18Reduced right19Expanded right19Chart) i = true :=
  fun i hi => audit_at right19Target0N412 (Nat.zero_le i) hi

private theorem right19Target : ∀ i < right19Expanded.size,
    checkNew op right19Crossing right18Reduced right19Expanded right19Chart i = true :=
  fun i hi => (CheckedRows.check_sound right19Cache right19Crossing right19Layout right18Reduced right19Expanded right19Chart i (right19TargetChecked i hi)).1

theorem right19CoveredRows : ∀ i < right19Expanded.size,
    Coverage.fromRow right19Cache.liftBook right18Reduced (right19Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right19Cache right19Crossing right19Layout right18Reduced right19Expanded right19Chart i (right19TargetChecked i hi)).2

theorem right19Ports : (right19Cache.ops right19Crossing right19Layout).ports = (right19Crossing.geometry right18Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right19Port

theorem right19Rows : Extension right19Crossing right18Reduced right19Expanded right19Chart.fromId right19Chart.idOf (right19Cache.ops right19Crossing right19Layout) :=
  extension_of_port_checks op _ _ _ _ right19Ports right19Source right19Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
