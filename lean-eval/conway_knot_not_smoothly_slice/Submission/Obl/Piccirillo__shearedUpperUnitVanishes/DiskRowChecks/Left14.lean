-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left14TargetPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left14Cache.ops left14Crossing left14Layout

private theorem left14Port0 : audit (left14Cache.portBook.validAt portCodec (left14Crossing.matchPorts left14Layout)) 0 128 = true := by decide +kernel

private theorem left14Port128 : audit (left14Cache.portBook.validAt portCodec (left14Crossing.matchPorts left14Layout)) 128 94 = true := by decide +kernel

private theorem left14Port0N222 : audit (left14Cache.portBook.validAt portCodec (left14Crossing.matchPorts left14Layout)) 0 222 = true :=
  @audit_join _ 0 128 94 left14Port0 left14Port128

theorem left14Port : ∀ i < left14Cache.portBook.size, (left14Cache.portBook.validAt portCodec (left14Crossing.matchPorts left14Layout)) i = true :=
  fun i hi => audit_at left14Port0N222 (Nat.zero_le i) hi

private theorem left14Source0 : audit (checkOld op left13Reduced left14Expanded left14Chart) 0 256 = true := by decide +kernel

private theorem left14Source256 : audit (checkOld op left13Reduced left14Expanded left14Chart) 256 226 = true := by decide +kernel

private theorem left14Source0N482 : audit (checkOld op left13Reduced left14Expanded left14Chart) 0 482 = true :=
  @audit_join _ 0 256 226 left14Source0 left14Source256

private theorem left14Source : ∀ i < left13Reduced.size, (checkOld op left13Reduced left14Expanded left14Chart) i = true :=
  fun i hi => audit_at left14Source0N482 (Nat.zero_le i) hi

private theorem left14Target0N804 : audit (CheckedRows.check left14Cache op left14Crossing left13Reduced left14Expanded left14Chart) 0 804 = true :=
  @audit_join _ 0 512 292 Parts.left14TargetPart0 Parts.left14TargetPart1

private theorem left14TargetChecked : ∀ i < left14Expanded.size, (CheckedRows.check left14Cache op left14Crossing left13Reduced left14Expanded left14Chart) i = true :=
  fun i hi => audit_at left14Target0N804 (Nat.zero_le i) hi

private theorem left14Target : ∀ i < left14Expanded.size,
    checkNew op left14Crossing left13Reduced left14Expanded left14Chart i = true :=
  fun i hi => (CheckedRows.check_sound left14Cache left14Crossing left14Layout left13Reduced left14Expanded left14Chart i (left14TargetChecked i hi)).1

theorem left14CoveredRows : ∀ i < left14Expanded.size,
    Coverage.fromRow left14Cache.liftBook left13Reduced (left14Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left14Cache left14Crossing left14Layout left13Reduced left14Expanded left14Chart i (left14TargetChecked i hi)).2

theorem left14Ports : (left14Cache.ops left14Crossing left14Layout).ports = (left14Crossing.geometry left13Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left14Port

theorem left14Rows : Extension left14Crossing left13Reduced left14Expanded left14Chart.fromId left14Chart.idOf (left14Cache.ops left14Crossing left14Layout) :=
  extension_of_port_checks op _ _ _ _ left14Ports left14Source left14Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
