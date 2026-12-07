-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left04Cache.ops left04Crossing left04Layout

private theorem left04Port0 : audit (left04Cache.portBook.validAt portCodec (left04Crossing.matchPorts left04Layout)) 0 8 = true := by decide +kernel

theorem left04Port : ∀ i < left04Cache.portBook.size, (left04Cache.portBook.validAt portCodec (left04Crossing.matchPorts left04Layout)) i = true :=
  fun i hi => audit_at left04Port0 (Nat.zero_le i) hi

private theorem left04Source0 : audit (checkOld op left03Reduced left04Expanded left04Chart) 0 6 = true := by decide +kernel

private theorem left04Source : ∀ i < left03Reduced.size, (checkOld op left03Reduced left04Expanded left04Chart) i = true :=
  fun i hi => audit_at left04Source0 (Nat.zero_le i) hi

private theorem left04Target0 : audit (CheckedRows.check left04Cache op left04Crossing left03Reduced left04Expanded left04Chart) 0 14 = true := by decide +kernel

private theorem left04TargetChecked : ∀ i < left04Expanded.size, (CheckedRows.check left04Cache op left04Crossing left03Reduced left04Expanded left04Chart) i = true :=
  fun i hi => audit_at left04Target0 (Nat.zero_le i) hi

private theorem left04Target : ∀ i < left04Expanded.size,
    checkNew op left04Crossing left03Reduced left04Expanded left04Chart i = true :=
  fun i hi => (CheckedRows.check_sound left04Cache left04Crossing left04Layout left03Reduced left04Expanded left04Chart i (left04TargetChecked i hi)).1

theorem left04CoveredRows : ∀ i < left04Expanded.size,
    Coverage.fromRow left04Cache.liftBook left03Reduced (left04Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left04Cache left04Crossing left04Layout left03Reduced left04Expanded left04Chart i (left04TargetChecked i hi)).2

theorem left04Ports : (left04Cache.ops left04Crossing left04Layout).ports = (left04Crossing.geometry left03Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left04Port

theorem left04Rows : Extension left04Crossing left03Reduced left04Expanded left04Chart.fromId left04Chart.idOf (left04Cache.ops left04Crossing left04Layout) :=
  extension_of_port_checks op _ _ _ _ left04Ports left04Source left04Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
