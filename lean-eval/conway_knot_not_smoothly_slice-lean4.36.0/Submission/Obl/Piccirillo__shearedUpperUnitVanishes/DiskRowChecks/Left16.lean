-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left16SourcePart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left16TargetPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left16Cache.ops left16Crossing left16Layout

private theorem left16Port0 : audit (left16Cache.portBook.validAt portCodec (left16Crossing.matchPorts left16Layout)) 0 128 = true := by decide +kernel

private theorem left16Port128 : audit (left16Cache.portBook.validAt portCodec (left16Crossing.matchPorts left16Layout)) 128 124 = true := by decide +kernel

private theorem left16Port0N252 : audit (left16Cache.portBook.validAt portCodec (left16Crossing.matchPorts left16Layout)) 0 252 = true :=
  @audit_join _ 0 128 124 left16Port0 left16Port128

theorem left16Port : ∀ i < left16Cache.portBook.size, (left16Cache.portBook.validAt portCodec (left16Crossing.matchPorts left16Layout)) i = true :=
  fun i hi => audit_at left16Port0N252 (Nat.zero_le i) hi

private theorem left16Source0N800 : audit (checkOld op left15Reduced left16Expanded left16Chart) 0 800 = true :=
  @audit_join _ 0 512 288 Parts.left16SourcePart0 Parts.left16SourcePart1

private theorem left16Source : ∀ i < left15Reduced.size, (checkOld op left15Reduced left16Expanded left16Chart) i = true :=
  fun i hi => audit_at left16Source0N800 (Nat.zero_le i) hi

private theorem left16TargetChunkAt0Count1024 : audit (CheckedRows.check left16Cache op left16Crossing left15Reduced left16Expanded left16Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left16TargetPart0 Parts.left16TargetPart1

private theorem left16Target0N1052 : audit (CheckedRows.check left16Cache op left16Crossing left15Reduced left16Expanded left16Chart) 0 1052 = true :=
  @audit_join _ 0 1024 28 left16TargetChunkAt0Count1024 Parts.left16TargetPart2

private theorem left16TargetChecked : ∀ i < left16Expanded.size, (CheckedRows.check left16Cache op left16Crossing left15Reduced left16Expanded left16Chart) i = true :=
  fun i hi => audit_at left16Target0N1052 (Nat.zero_le i) hi

private theorem left16Target : ∀ i < left16Expanded.size,
    checkNew op left16Crossing left15Reduced left16Expanded left16Chart i = true :=
  fun i hi => (CheckedRows.check_sound left16Cache left16Crossing left16Layout left15Reduced left16Expanded left16Chart i (left16TargetChecked i hi)).1

theorem left16CoveredRows : ∀ i < left16Expanded.size,
    Coverage.fromRow left16Cache.liftBook left15Reduced (left16Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left16Cache left16Crossing left16Layout left15Reduced left16Expanded left16Chart i (left16TargetChecked i hi)).2

theorem left16Ports : (left16Cache.ops left16Crossing left16Layout).ports = (left16Crossing.geometry left15Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left16Port

theorem left16Rows : Extension left16Crossing left15Reduced left16Expanded left16Chart.fromId left16Chart.idOf (left16Cache.ops left16Crossing left16Layout) :=
  extension_of_port_checks op _ _ _ _ left16Ports left16Source left16Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
