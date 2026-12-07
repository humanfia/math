-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right09Cache.ops right09Crossing right09Layout

private theorem right09Port0 : audit (right09Cache.portBook.validAt portCodec (right09Crossing.matchPorts right09Layout)) 0 28 = true := by decide +kernel

theorem right09Port : ∀ i < right09Cache.portBook.size, (right09Cache.portBook.validAt portCodec (right09Crossing.matchPorts right09Layout)) i = true :=
  fun i hi => audit_at right09Port0 (Nat.zero_le i) hi

private theorem right09Source0 : audit (checkOld op right08Reduced right09Expanded right09Chart) 0 42 = true := by decide +kernel

private theorem right09Source : ∀ i < right08Reduced.size, (checkOld op right08Reduced right09Expanded right09Chart) i = true :=
  fun i hi => audit_at right09Source0 (Nat.zero_le i) hi

private theorem right09Target0 : audit (CheckedRows.check right09Cache op right09Crossing right08Reduced right09Expanded right09Chart) 0 52 = true := by decide +kernel

private theorem right09TargetChecked : ∀ i < right09Expanded.size, (CheckedRows.check right09Cache op right09Crossing right08Reduced right09Expanded right09Chart) i = true :=
  fun i hi => audit_at right09Target0 (Nat.zero_le i) hi

private theorem right09Target : ∀ i < right09Expanded.size,
    checkNew op right09Crossing right08Reduced right09Expanded right09Chart i = true :=
  fun i hi => (CheckedRows.check_sound right09Cache right09Crossing right09Layout right08Reduced right09Expanded right09Chart i (right09TargetChecked i hi)).1

theorem right09CoveredRows : ∀ i < right09Expanded.size,
    Coverage.fromRow right09Cache.liftBook right08Reduced (right09Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right09Cache right09Crossing right09Layout right08Reduced right09Expanded right09Chart i (right09TargetChecked i hi)).2

theorem right09Ports : (right09Cache.ops right09Crossing right09Layout).ports = (right09Crossing.geometry right08Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right09Port

theorem right09Rows : Extension right09Crossing right08Reduced right09Expanded right09Chart.fromId right09Chart.idOf (right09Cache.ops right09Crossing right09Layout) :=
  extension_of_port_checks op _ _ _ _ right09Ports right09Source right09Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
