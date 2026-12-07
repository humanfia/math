-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right14

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right15Cache.ops right15Crossing right15Layout

private theorem right15Port0 : audit (right15Cache.portBook.validAt portCodec (right15Crossing.matchPorts right15Layout)) 0 84 = true := by decide +kernel

theorem right15Port : ∀ i < right15Cache.portBook.size, (right15Cache.portBook.validAt portCodec (right15Crossing.matchPorts right15Layout)) i = true :=
  fun i hi => audit_at right15Port0 (Nat.zero_le i) hi

private theorem right15Source0 : audit (checkOld op right14Reduced right15Expanded right15Chart) 0 256 = true := by decide +kernel

private theorem right15Source256 : audit (checkOld op right14Reduced right15Expanded right15Chart) 256 82 = true := by decide +kernel

private theorem right15Source0N338 : audit (checkOld op right14Reduced right15Expanded right15Chart) 0 338 = true :=
  @audit_join _ 0 256 82 right15Source0 right15Source256

private theorem right15Source : ∀ i < right14Reduced.size, (checkOld op right14Reduced right15Expanded right15Chart) i = true :=
  fun i hi => audit_at right15Source0N338 (Nat.zero_le i) hi

private theorem right15Target0 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 0 64 = true := by decide +kernel

private theorem right15Target64 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 64 64 = true := by decide +kernel

private theorem right15Target128 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 128 64 = true := by decide +kernel

private theorem right15Target192 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 192 64 = true := by decide +kernel

private theorem right15Target256 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 256 64 = true := by decide +kernel

private theorem right15Target320 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 320 12 = true := by decide +kernel

private theorem right15Target0N128 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right15Target0 right15Target64

private theorem right15Target128N128 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right15Target128 right15Target192

private theorem right15Target256N76 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 256 76 = true :=
  @audit_join _ 256 64 12 right15Target256 right15Target320

private theorem right15Target0N256 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right15Target0N128 right15Target128N128

private theorem right15Target0N332 : audit (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) 0 332 = true :=
  @audit_join _ 0 256 76 right15Target0N256 right15Target256N76

private theorem right15TargetChecked : ∀ i < right15Expanded.size, (CheckedRows.check right15Cache op right15Crossing right14Reduced right15Expanded right15Chart) i = true :=
  fun i hi => audit_at right15Target0N332 (Nat.zero_le i) hi

private theorem right15Target : ∀ i < right15Expanded.size,
    checkNew op right15Crossing right14Reduced right15Expanded right15Chart i = true :=
  fun i hi => (CheckedRows.check_sound right15Cache right15Crossing right15Layout right14Reduced right15Expanded right15Chart i (right15TargetChecked i hi)).1

theorem right15CoveredRows : ∀ i < right15Expanded.size,
    Coverage.fromRow right15Cache.liftBook right14Reduced (right15Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right15Cache right15Crossing right15Layout right14Reduced right15Expanded right15Chart i (right15TargetChecked i hi)).2

theorem right15Ports : (right15Cache.ops right15Crossing right15Layout).ports = (right15Crossing.geometry right14Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right15Port

theorem right15Rows : Extension right15Crossing right14Reduced right15Expanded right15Chart.fromId right15Chart.idOf (right15Cache.ops right15Crossing right15Layout) :=
  extension_of_port_checks op _ _ _ _ right15Ports right15Source right15Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
