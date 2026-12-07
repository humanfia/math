-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right14Cache.ops right14Crossing right14Layout

private theorem right14Port0 : audit (right14Cache.portBook.validAt portCodec (right14Crossing.matchPorts right14Layout)) 0 82 = true := by decide +kernel

theorem right14Port : ∀ i < right14Cache.portBook.size, (right14Cache.portBook.validAt portCodec (right14Crossing.matchPorts right14Layout)) i = true :=
  fun i hi => audit_at right14Port0 (Nat.zero_le i) hi

private theorem right14Source0 : audit (checkOld op right13Reduced right14Expanded right14Chart) 0 256 = true := by decide +kernel

private theorem right14Source : ∀ i < right13Reduced.size, (checkOld op right13Reduced right14Expanded right14Chart) i = true :=
  fun i hi => audit_at right14Source0 (Nat.zero_le i) hi

private theorem right14Target0 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 0 64 = true := by decide +kernel

private theorem right14Target64 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 64 64 = true := by decide +kernel

private theorem right14Target128 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 128 64 = true := by decide +kernel

private theorem right14Target192 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 192 64 = true := by decide +kernel

private theorem right14Target256 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 256 64 = true := by decide +kernel

private theorem right14Target320 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 320 18 = true := by decide +kernel

private theorem right14Target0N128 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right14Target0 right14Target64

private theorem right14Target128N128 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right14Target128 right14Target192

private theorem right14Target256N82 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 256 82 = true :=
  @audit_join _ 256 64 18 right14Target256 right14Target320

private theorem right14Target0N256 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right14Target0N128 right14Target128N128

private theorem right14Target0N338 : audit (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) 0 338 = true :=
  @audit_join _ 0 256 82 right14Target0N256 right14Target256N82

private theorem right14TargetChecked : ∀ i < right14Expanded.size, (CheckedRows.check right14Cache op right14Crossing right13Reduced right14Expanded right14Chart) i = true :=
  fun i hi => audit_at right14Target0N338 (Nat.zero_le i) hi

private theorem right14Target : ∀ i < right14Expanded.size,
    checkNew op right14Crossing right13Reduced right14Expanded right14Chart i = true :=
  fun i hi => (CheckedRows.check_sound right14Cache right14Crossing right14Layout right13Reduced right14Expanded right14Chart i (right14TargetChecked i hi)).1

theorem right14CoveredRows : ∀ i < right14Expanded.size,
    Coverage.fromRow right14Cache.liftBook right13Reduced (right14Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right14Cache right14Crossing right14Layout right13Reduced right14Expanded right14Chart i (right14TargetChecked i hi)).2

theorem right14Ports : (right14Cache.ops right14Crossing right14Layout).ports = (right14Crossing.geometry right13Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right14Port

theorem right14Rows : Extension right14Crossing right13Reduced right14Expanded right14Chart.fromId right14Chart.idOf (right14Cache.ops right14Crossing right14Layout) :=
  extension_of_port_checks op _ _ _ _ right14Ports right14Source right14Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
