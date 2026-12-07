-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right08Cache.ops right08Crossing right08Layout

private theorem right08Port0 : audit (right08Cache.portBook.validAt portCodec (right08Crossing.matchPorts right08Layout)) 0 28 = true := by decide +kernel

theorem right08Port : ∀ i < right08Cache.portBook.size, (right08Cache.portBook.validAt portCodec (right08Crossing.matchPorts right08Layout)) i = true :=
  fun i hi => audit_at right08Port0 (Nat.zero_le i) hi

private theorem right08Source0 : audit (checkOld op right07Reduced right08Expanded right08Chart) 0 38 = true := by decide +kernel

private theorem right08Source : ∀ i < right07Reduced.size, (checkOld op right07Reduced right08Expanded right08Chart) i = true :=
  fun i hi => audit_at right08Source0 (Nat.zero_le i) hi

private theorem right08Target0 : audit (CheckedRows.check right08Cache op right08Crossing right07Reduced right08Expanded right08Chart) 0 42 = true := by decide +kernel

private theorem right08TargetChecked : ∀ i < right08Expanded.size, (CheckedRows.check right08Cache op right08Crossing right07Reduced right08Expanded right08Chart) i = true :=
  fun i hi => audit_at right08Target0 (Nat.zero_le i) hi

private theorem right08Target : ∀ i < right08Expanded.size,
    checkNew op right08Crossing right07Reduced right08Expanded right08Chart i = true :=
  fun i hi => (CheckedRows.check_sound right08Cache right08Crossing right08Layout right07Reduced right08Expanded right08Chart i (right08TargetChecked i hi)).1

theorem right08CoveredRows : ∀ i < right08Expanded.size,
    Coverage.fromRow right08Cache.liftBook right07Reduced (right08Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right08Cache right08Crossing right08Layout right07Reduced right08Expanded right08Chart i (right08TargetChecked i hi)).2

theorem right08Ports : (right08Cache.ops right08Crossing right08Layout).ports = (right08Crossing.geometry right07Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right08Port

theorem right08Rows : Extension right08Crossing right07Reduced right08Expanded right08Chart.fromId right08Chart.idOf (right08Cache.ops right08Crossing right08Layout) :=
  extension_of_port_checks op _ _ _ _ right08Ports right08Source right08Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
