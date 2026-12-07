-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left15SourcePart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left15TargetPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left15Cache.ops left15Crossing left15Layout

private theorem left15Port0 : audit (left15Cache.portBook.validAt portCodec (left15Crossing.matchPorts left15Layout)) 0 128 = true := by decide +kernel

private theorem left15Port128 : audit (left15Cache.portBook.validAt portCodec (left15Crossing.matchPorts left15Layout)) 128 96 = true := by decide +kernel

private theorem left15Port0N224 : audit (left15Cache.portBook.validAt portCodec (left15Crossing.matchPorts left15Layout)) 0 224 = true :=
  @audit_join _ 0 128 96 left15Port0 left15Port128

theorem left15Port : ∀ i < left15Cache.portBook.size, (left15Cache.portBook.validAt portCodec (left15Crossing.matchPorts left15Layout)) i = true :=
  fun i hi => audit_at left15Port0N224 (Nat.zero_le i) hi

private theorem left15Source0N804 : audit (checkOld op left14Reduced left15Expanded left15Chart) 0 804 = true :=
  @audit_join _ 0 512 292 Parts.left15SourcePart0 Parts.left15SourcePart1

private theorem left15Source : ∀ i < left14Reduced.size, (checkOld op left14Reduced left15Expanded left15Chart) i = true :=
  fun i hi => audit_at left15Source0N804 (Nat.zero_le i) hi

private theorem left15Target0N800 : audit (CheckedRows.check left15Cache op left15Crossing left14Reduced left15Expanded left15Chart) 0 800 = true :=
  @audit_join _ 0 512 288 Parts.left15TargetPart0 Parts.left15TargetPart1

private theorem left15TargetChecked : ∀ i < left15Expanded.size, (CheckedRows.check left15Cache op left15Crossing left14Reduced left15Expanded left15Chart) i = true :=
  fun i hi => audit_at left15Target0N800 (Nat.zero_le i) hi

private theorem left15Target : ∀ i < left15Expanded.size,
    checkNew op left15Crossing left14Reduced left15Expanded left15Chart i = true :=
  fun i hi => (CheckedRows.check_sound left15Cache left15Crossing left15Layout left14Reduced left15Expanded left15Chart i (left15TargetChecked i hi)).1

theorem left15CoveredRows : ∀ i < left15Expanded.size,
    Coverage.fromRow left15Cache.liftBook left14Reduced (left15Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left15Cache left15Crossing left15Layout left14Reduced left15Expanded left15Chart i (left15TargetChecked i hi)).2

theorem left15Ports : (left15Cache.ops left15Crossing left15Layout).ports = (left15Crossing.geometry left14Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left15Port

theorem left15Rows : Extension left15Crossing left14Reduced left15Expanded left15Chart.fromId left15Chart.idOf (left15Cache.ops left15Crossing left15Layout) :=
  extension_of_port_checks op _ _ _ _ left15Ports left15Source left15Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
