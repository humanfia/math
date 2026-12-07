-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left26SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left26SourcePart4To5
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left26TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left26TargetPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left26Cache.ops left26Crossing left26Layout

private theorem left26Port0 : audit (left26Cache.portBook.validAt portCodec (left26Crossing.matchPorts left26Layout)) 0 128 = true := by decide +kernel

private theorem left26Port128 : audit (left26Cache.portBook.validAt portCodec (left26Crossing.matchPorts left26Layout)) 128 128 = true := by decide +kernel

private theorem left26Port256 : audit (left26Cache.portBook.validAt portCodec (left26Crossing.matchPorts left26Layout)) 256 8 = true := by decide +kernel

private theorem left26Port0N256 : audit (left26Cache.portBook.validAt portCodec (left26Crossing.matchPorts left26Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left26Port0 left26Port128

private theorem left26Port0N264 : audit (left26Cache.portBook.validAt portCodec (left26Crossing.matchPorts left26Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left26Port0N256 left26Port256

theorem left26Port : ∀ i < left26Cache.portBook.size, (left26Cache.portBook.validAt portCodec (left26Crossing.matchPorts left26Layout)) i = true :=
  fun i hi => audit_at left26Port0N264 (Nat.zero_le i) hi

private theorem left26SourceChunkAt0Count1024 : audit (checkOld op left25Reduced left26Expanded left26Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left26SourcePart0 Parts.left26SourcePart1

private theorem left26SourceChunkAt1024Count1024 : audit (checkOld op left25Reduced left26Expanded left26Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left26SourcePart2 Parts.left26SourcePart3

private theorem left26SourceChunkAt2048Count560 : audit (checkOld op left25Reduced left26Expanded left26Chart) 2048 560 = true :=
  @audit_join _ 2048 512 48 Parts.left26SourcePart4 Parts.left26SourcePart5

private theorem left26SourceChunkAt0Count2048 : audit (checkOld op left25Reduced left26Expanded left26Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left26SourceChunkAt0Count1024 left26SourceChunkAt1024Count1024

private theorem left26Source0N2608 : audit (checkOld op left25Reduced left26Expanded left26Chart) 0 2608 = true :=
  @audit_join _ 0 2048 560 left26SourceChunkAt0Count2048 left26SourceChunkAt2048Count560

private theorem left26Source : ∀ i < left25Reduced.size, (checkOld op left25Reduced left26Expanded left26Chart) i = true :=
  fun i hi => audit_at left26Source0N2608 (Nat.zero_le i) hi

private theorem left26TargetChunkAt0Count1024 : audit (CheckedRows.check left26Cache op left26Crossing left25Reduced left26Expanded left26Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left26TargetPart0 Parts.left26TargetPart1

private theorem left26TargetChunkAt1024Count1024 : audit (CheckedRows.check left26Cache op left26Crossing left25Reduced left26Expanded left26Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left26TargetPart2 Parts.left26TargetPart3

private theorem left26TargetChunkAt0Count2048 : audit (CheckedRows.check left26Cache op left26Crossing left25Reduced left26Expanded left26Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left26TargetChunkAt0Count1024 left26TargetChunkAt1024Count1024

private theorem left26Target0N2498 : audit (CheckedRows.check left26Cache op left26Crossing left25Reduced left26Expanded left26Chart) 0 2498 = true :=
  @audit_join _ 0 2048 450 left26TargetChunkAt0Count2048 Parts.left26TargetPart4

private theorem left26TargetChecked : ∀ i < left26Expanded.size, (CheckedRows.check left26Cache op left26Crossing left25Reduced left26Expanded left26Chart) i = true :=
  fun i hi => audit_at left26Target0N2498 (Nat.zero_le i) hi

private theorem left26Target : ∀ i < left26Expanded.size,
    checkNew op left26Crossing left25Reduced left26Expanded left26Chart i = true :=
  fun i hi => (CheckedRows.check_sound left26Cache left26Crossing left26Layout left25Reduced left26Expanded left26Chart i (left26TargetChecked i hi)).1

theorem left26CoveredRows : ∀ i < left26Expanded.size,
    Coverage.fromRow left26Cache.liftBook left25Reduced (left26Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left26Cache left26Crossing left26Layout left25Reduced left26Expanded left26Chart i (left26TargetChecked i hi)).2

theorem left26Ports : (left26Cache.ops left26Crossing left26Layout).ports = (left26Crossing.geometry left25Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left26Port

theorem left26Rows : Extension left26Crossing left25Reduced left26Expanded left26Chart.fromId left26Chart.idOf (left26Cache.ops left26Crossing left26Layout) :=
  extension_of_port_checks op _ _ _ _ left26Ports left26Source left26Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
