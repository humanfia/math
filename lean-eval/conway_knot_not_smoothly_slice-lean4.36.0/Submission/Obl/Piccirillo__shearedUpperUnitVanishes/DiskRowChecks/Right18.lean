-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right17

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right18Cache.ops right18Crossing right18Layout

private theorem right18Port0 : audit (right18Cache.portBook.validAt portCodec (right18Crossing.matchPorts right18Layout)) 0 84 = true := by decide +kernel

theorem right18Port : ∀ i < right18Cache.portBook.size, (right18Cache.portBook.validAt portCodec (right18Crossing.matchPorts right18Layout)) i = true :=
  fun i hi => audit_at right18Port0 (Nat.zero_le i) hi

private theorem right18Source0 : audit (checkOld op right17Reduced right18Expanded right18Chart) 0 256 = true := by decide +kernel

private theorem right18Source256 : audit (checkOld op right17Reduced right18Expanded right18Chart) 256 124 = true := by decide +kernel

private theorem right18Source0N380 : audit (checkOld op right17Reduced right18Expanded right18Chart) 0 380 = true :=
  @audit_join _ 0 256 124 right18Source0 right18Source256

private theorem right18Source : ∀ i < right17Reduced.size, (checkOld op right17Reduced right18Expanded right18Chart) i = true :=
  fun i hi => audit_at right18Source0N380 (Nat.zero_le i) hi

private theorem right18Target0 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 0 64 = true := by decide +kernel

private theorem right18Target64 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 64 64 = true := by decide +kernel

private theorem right18Target128 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 128 64 = true := by decide +kernel

private theorem right18Target192 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 192 64 = true := by decide +kernel

private theorem right18Target256 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 256 64 = true := by decide +kernel

private theorem right18Target320 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 320 64 = true := by decide +kernel

private theorem right18Target384 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 384 50 = true := by decide +kernel

private theorem right18Target0N128 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right18Target0 right18Target64

private theorem right18Target128N128 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right18Target128 right18Target192

private theorem right18Target256N128 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 256 128 = true :=
  @audit_join _ 256 64 64 right18Target256 right18Target320

private theorem right18Target0N256 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right18Target0N128 right18Target128N128

private theorem right18Target256N178 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 256 178 = true :=
  @audit_join _ 256 128 50 right18Target256N128 right18Target384

private theorem right18Target0N434 : audit (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) 0 434 = true :=
  @audit_join _ 0 256 178 right18Target0N256 right18Target256N178

private theorem right18TargetChecked : ∀ i < right18Expanded.size, (CheckedRows.check right18Cache op right18Crossing right17Reduced right18Expanded right18Chart) i = true :=
  fun i hi => audit_at right18Target0N434 (Nat.zero_le i) hi

private theorem right18Target : ∀ i < right18Expanded.size,
    checkNew op right18Crossing right17Reduced right18Expanded right18Chart i = true :=
  fun i hi => (CheckedRows.check_sound right18Cache right18Crossing right18Layout right17Reduced right18Expanded right18Chart i (right18TargetChecked i hi)).1

theorem right18CoveredRows : ∀ i < right18Expanded.size,
    Coverage.fromRow right18Cache.liftBook right17Reduced (right18Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right18Cache right18Crossing right18Layout right17Reduced right18Expanded right18Chart i (right18TargetChecked i hi)).2

theorem right18Ports : (right18Cache.ops right18Crossing right18Layout).ports = (right18Crossing.geometry right17Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right18Port

theorem right18Rows : Extension right18Crossing right17Reduced right18Expanded right18Chart.fromId right18Chart.idOf (right18Cache.ops right18Crossing right18Layout) :=
  extension_of_port_checks op _ _ _ _ right18Ports right18Source right18Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
