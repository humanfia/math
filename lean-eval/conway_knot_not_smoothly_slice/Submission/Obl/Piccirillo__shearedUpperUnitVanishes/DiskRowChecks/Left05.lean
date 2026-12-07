-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left05Cache.ops left05Crossing left05Layout

private theorem left05Port0 : audit (left05Cache.portBook.validAt portCodec (left05Crossing.matchPorts left05Layout)) 0 10 = true := by decide +kernel

theorem left05Port : ∀ i < left05Cache.portBook.size, (left05Cache.portBook.validAt portCodec (left05Crossing.matchPorts left05Layout)) i = true :=
  fun i hi => audit_at left05Port0 (Nat.zero_le i) hi

private theorem left05Source0 : audit (checkOld op left04Reduced left05Expanded left05Chart) 0 14 = true := by decide +kernel

private theorem left05Source : ∀ i < left04Reduced.size, (checkOld op left04Reduced left05Expanded left05Chart) i = true :=
  fun i hi => audit_at left05Source0 (Nat.zero_le i) hi

private theorem left05Target0 : audit (CheckedRows.check left05Cache op left05Crossing left04Reduced left05Expanded left05Chart) 0 18 = true := by decide +kernel

private theorem left05TargetChecked : ∀ i < left05Expanded.size, (CheckedRows.check left05Cache op left05Crossing left04Reduced left05Expanded left05Chart) i = true :=
  fun i hi => audit_at left05Target0 (Nat.zero_le i) hi

private theorem left05Target : ∀ i < left05Expanded.size,
    checkNew op left05Crossing left04Reduced left05Expanded left05Chart i = true :=
  fun i hi => (CheckedRows.check_sound left05Cache left05Crossing left05Layout left04Reduced left05Expanded left05Chart i (left05TargetChecked i hi)).1

theorem left05CoveredRows : ∀ i < left05Expanded.size,
    Coverage.fromRow left05Cache.liftBook left04Reduced (left05Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left05Cache left05Crossing left05Layout left04Reduced left05Expanded left05Chart i (left05TargetChecked i hi)).2

theorem left05Ports : (left05Cache.ops left05Crossing left05Layout).ports = (left05Crossing.geometry left04Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left05Port

theorem left05Rows : Extension left05Crossing left04Reduced left05Expanded left05Chart.fromId left05Chart.idOf (left05Cache.ops left05Crossing left05Layout) :=
  extension_of_port_checks op _ _ _ _ left05Ports left05Source left05Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
