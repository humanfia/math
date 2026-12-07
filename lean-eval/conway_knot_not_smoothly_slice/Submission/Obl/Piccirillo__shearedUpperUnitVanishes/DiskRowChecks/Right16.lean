-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right15

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right16Cache.ops right16Crossing right16Layout

private theorem right16Port0 : audit (right16Cache.portBook.validAt portCodec (right16Crossing.matchPorts right16Layout)) 0 84 = true := by decide +kernel

theorem right16Port : ∀ i < right16Cache.portBook.size, (right16Cache.portBook.validAt portCodec (right16Crossing.matchPorts right16Layout)) i = true :=
  fun i hi => audit_at right16Port0 (Nat.zero_le i) hi

private theorem right16Source0 : audit (checkOld op right15Reduced right16Expanded right16Chart) 0 256 = true := by decide +kernel

private theorem right16Source256 : audit (checkOld op right15Reduced right16Expanded right16Chart) 256 76 = true := by decide +kernel

private theorem right16Source0N332 : audit (checkOld op right15Reduced right16Expanded right16Chart) 0 332 = true :=
  @audit_join _ 0 256 76 right16Source0 right16Source256

private theorem right16Source : ∀ i < right15Reduced.size, (checkOld op right15Reduced right16Expanded right16Chart) i = true :=
  fun i hi => audit_at right16Source0N332 (Nat.zero_le i) hi

private theorem right16Target0 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 0 64 = true := by decide +kernel

private theorem right16Target64 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 64 64 = true := by decide +kernel

private theorem right16Target128 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 128 64 = true := by decide +kernel

private theorem right16Target192 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 192 64 = true := by decide +kernel

private theorem right16Target256 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 256 64 = true := by decide +kernel

private theorem right16Target320 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 320 4 = true := by decide +kernel

private theorem right16Target0N128 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right16Target0 right16Target64

private theorem right16Target128N128 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right16Target128 right16Target192

private theorem right16Target256N68 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 256 68 = true :=
  @audit_join _ 256 64 4 right16Target256 right16Target320

private theorem right16Target0N256 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right16Target0N128 right16Target128N128

private theorem right16Target0N324 : audit (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) 0 324 = true :=
  @audit_join _ 0 256 68 right16Target0N256 right16Target256N68

private theorem right16TargetChecked : ∀ i < right16Expanded.size, (CheckedRows.check right16Cache op right16Crossing right15Reduced right16Expanded right16Chart) i = true :=
  fun i hi => audit_at right16Target0N324 (Nat.zero_le i) hi

private theorem right16Target : ∀ i < right16Expanded.size,
    checkNew op right16Crossing right15Reduced right16Expanded right16Chart i = true :=
  fun i hi => (CheckedRows.check_sound right16Cache right16Crossing right16Layout right15Reduced right16Expanded right16Chart i (right16TargetChecked i hi)).1

theorem right16CoveredRows : ∀ i < right16Expanded.size,
    Coverage.fromRow right16Cache.liftBook right15Reduced (right16Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right16Cache right16Crossing right16Layout right15Reduced right16Expanded right16Chart i (right16TargetChecked i hi)).2

theorem right16Ports : (right16Cache.ops right16Crossing right16Layout).ports = (right16Crossing.geometry right15Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right16Port

theorem right16Rows : Extension right16Crossing right15Reduced right16Expanded right16Chart.fromId right16Chart.idOf (right16Cache.ops right16Crossing right16Layout) :=
  extension_of_port_checks op _ _ _ _ right16Ports right16Source right16Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
