-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right13Cache.ops right13Crossing right13Layout

private theorem right13Port0 : audit (right13Cache.portBook.validAt portCodec (right13Crossing.matchPorts right13Layout)) 0 74 = true := by decide +kernel

theorem right13Port : ∀ i < right13Cache.portBook.size, (right13Cache.portBook.validAt portCodec (right13Crossing.matchPorts right13Layout)) i = true :=
  fun i hi => audit_at right13Port0 (Nat.zero_le i) hi

private theorem right13Source0 : audit (checkOld op right12Reduced right13Expanded right13Chart) 0 154 = true := by decide +kernel

private theorem right13Source : ∀ i < right12Reduced.size, (checkOld op right12Reduced right13Expanded right13Chart) i = true :=
  fun i hi => audit_at right13Source0 (Nat.zero_le i) hi

private theorem right13Target0 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 0 64 = true := by decide +kernel

private theorem right13Target64 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 64 64 = true := by decide +kernel

private theorem right13Target128 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 128 64 = true := by decide +kernel

private theorem right13Target192 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 192 64 = true := by decide +kernel

private theorem right13Target0N128 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right13Target0 right13Target64

private theorem right13Target128N128 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right13Target128 right13Target192

private theorem right13Target0N256 : audit (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right13Target0N128 right13Target128N128

private theorem right13TargetChecked : ∀ i < right13Expanded.size, (CheckedRows.check right13Cache op right13Crossing right12Reduced right13Expanded right13Chart) i = true :=
  fun i hi => audit_at right13Target0N256 (Nat.zero_le i) hi

private theorem right13Target : ∀ i < right13Expanded.size,
    checkNew op right13Crossing right12Reduced right13Expanded right13Chart i = true :=
  fun i hi => (CheckedRows.check_sound right13Cache right13Crossing right13Layout right12Reduced right13Expanded right13Chart i (right13TargetChecked i hi)).1

theorem right13CoveredRows : ∀ i < right13Expanded.size,
    Coverage.fromRow right13Cache.liftBook right12Reduced (right13Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right13Cache right13Crossing right13Layout right12Reduced right13Expanded right13Chart i (right13TargetChecked i hi)).2

theorem right13Ports : (right13Cache.ops right13Crossing right13Layout).ports = (right13Crossing.geometry right12Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right13Port

theorem right13Rows : Extension right13Crossing right12Reduced right13Expanded right13Chart.fromId right13Chart.idOf (right13Cache.ops right13Crossing right13Layout) :=
  extension_of_port_checks op _ _ _ _ right13Ports right13Source right13Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
