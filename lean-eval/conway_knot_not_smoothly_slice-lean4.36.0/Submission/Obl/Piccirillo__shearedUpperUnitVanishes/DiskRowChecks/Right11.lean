-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right11Cache.ops right11Crossing right11Layout

private theorem right11Port0 : audit (right11Cache.portBook.validAt portCodec (right11Crossing.matchPorts right11Layout)) 0 28 = true := by decide +kernel

theorem right11Port : ∀ i < right11Cache.portBook.size, (right11Cache.portBook.validAt portCodec (right11Crossing.matchPorts right11Layout)) i = true :=
  fun i hi => audit_at right11Port0 (Nat.zero_le i) hi

private theorem right11Source0 : audit (checkOld op right10Reduced right11Expanded right11Chart) 0 64 = true := by decide +kernel

private theorem right11Source : ∀ i < right10Reduced.size, (checkOld op right10Reduced right11Expanded right11Chart) i = true :=
  fun i hi => audit_at right11Source0 (Nat.zero_le i) hi

private theorem right11Target0 : audit (CheckedRows.check right11Cache op right11Crossing right10Reduced right11Expanded right11Chart) 0 64 = true := by decide +kernel

private theorem right11Target64 : audit (CheckedRows.check right11Cache op right11Crossing right10Reduced right11Expanded right11Chart) 64 8 = true := by decide +kernel

private theorem right11Target0N72 : audit (CheckedRows.check right11Cache op right11Crossing right10Reduced right11Expanded right11Chart) 0 72 = true :=
  @audit_join _ 0 64 8 right11Target0 right11Target64

private theorem right11TargetChecked : ∀ i < right11Expanded.size, (CheckedRows.check right11Cache op right11Crossing right10Reduced right11Expanded right11Chart) i = true :=
  fun i hi => audit_at right11Target0N72 (Nat.zero_le i) hi

private theorem right11Target : ∀ i < right11Expanded.size,
    checkNew op right11Crossing right10Reduced right11Expanded right11Chart i = true :=
  fun i hi => (CheckedRows.check_sound right11Cache right11Crossing right11Layout right10Reduced right11Expanded right11Chart i (right11TargetChecked i hi)).1

theorem right11CoveredRows : ∀ i < right11Expanded.size,
    Coverage.fromRow right11Cache.liftBook right10Reduced (right11Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right11Cache right11Crossing right11Layout right10Reduced right11Expanded right11Chart i (right11TargetChecked i hi)).2

theorem right11Ports : (right11Cache.ops right11Crossing right11Layout).ports = (right11Crossing.geometry right10Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right11Port

theorem right11Rows : Extension right11Crossing right10Reduced right11Expanded right11Chart.fromId right11Chart.idOf (right11Cache.ops right11Crossing right11Layout) :=
  extension_of_port_checks op _ _ _ _ right11Ports right11Source right11Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
