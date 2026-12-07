-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left29SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left29SourcePart4To6
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left29TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left29TargetPart4To6
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left29Cache.ops left29Crossing left29Layout

private theorem left29Port0 : audit (left29Cache.portBook.validAt portCodec (left29Crossing.matchPorts left29Layout)) 0 128 = true := by decide +kernel

private theorem left29Port128 : audit (left29Cache.portBook.validAt portCodec (left29Crossing.matchPorts left29Layout)) 128 128 = true := by decide +kernel

private theorem left29Port256 : audit (left29Cache.portBook.validAt portCodec (left29Crossing.matchPorts left29Layout)) 256 8 = true := by decide +kernel

private theorem left29Port0N256 : audit (left29Cache.portBook.validAt portCodec (left29Crossing.matchPorts left29Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left29Port0 left29Port128

private theorem left29Port0N264 : audit (left29Cache.portBook.validAt portCodec (left29Crossing.matchPorts left29Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left29Port0N256 left29Port256

theorem left29Port : ∀ i < left29Cache.portBook.size, (left29Cache.portBook.validAt portCodec (left29Crossing.matchPorts left29Layout)) i = true :=
  fun i hi => audit_at left29Port0N264 (Nat.zero_le i) hi

private theorem left29SourceChunkAt0Count1024 : audit (checkOld op left28Reduced left29Expanded left29Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left29SourcePart0 Parts.left29SourcePart1

private theorem left29SourceChunkAt1024Count1024 : audit (checkOld op left28Reduced left29Expanded left29Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left29SourcePart2 Parts.left29SourcePart3

private theorem left29SourceChunkAt2048Count1024 : audit (checkOld op left28Reduced left29Expanded left29Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left29SourcePart4 Parts.left29SourcePart5

private theorem left29SourceChunkAt0Count2048 : audit (checkOld op left28Reduced left29Expanded left29Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left29SourceChunkAt0Count1024 left29SourceChunkAt1024Count1024

private theorem left29SourceChunkAt2048Count1136 : audit (checkOld op left28Reduced left29Expanded left29Chart) 2048 1136 = true :=
  @audit_join _ 2048 1024 112 left29SourceChunkAt2048Count1024 Parts.left29SourcePart6

private theorem left29Source0N3184 : audit (checkOld op left28Reduced left29Expanded left29Chart) 0 3184 = true :=
  @audit_join _ 0 2048 1136 left29SourceChunkAt0Count2048 left29SourceChunkAt2048Count1136

private theorem left29Source : ∀ i < left28Reduced.size, (checkOld op left28Reduced left29Expanded left29Chart) i = true :=
  fun i hi => audit_at left29Source0N3184 (Nat.zero_le i) hi

private theorem left29TargetChunkAt0Count1024 : audit (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left29TargetPart0 Parts.left29TargetPart1

private theorem left29TargetChunkAt1024Count1024 : audit (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left29TargetPart2 Parts.left29TargetPart3

private theorem left29TargetChunkAt2048Count1024 : audit (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left29TargetPart4 Parts.left29TargetPart5

private theorem left29TargetChunkAt0Count2048 : audit (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left29TargetChunkAt0Count1024 left29TargetChunkAt1024Count1024

private theorem left29TargetChunkAt2048Count1030 : audit (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) 2048 1030 = true :=
  @audit_join _ 2048 1024 6 left29TargetChunkAt2048Count1024 Parts.left29TargetPart6

private theorem left29Target0N3078 : audit (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) 0 3078 = true :=
  @audit_join _ 0 2048 1030 left29TargetChunkAt0Count2048 left29TargetChunkAt2048Count1030

private theorem left29TargetChecked : ∀ i < left29Expanded.size, (CheckedRows.check left29Cache op left29Crossing left28Reduced left29Expanded left29Chart) i = true :=
  fun i hi => audit_at left29Target0N3078 (Nat.zero_le i) hi

private theorem left29Target : ∀ i < left29Expanded.size,
    checkNew op left29Crossing left28Reduced left29Expanded left29Chart i = true :=
  fun i hi => (CheckedRows.check_sound left29Cache left29Crossing left29Layout left28Reduced left29Expanded left29Chart i (left29TargetChecked i hi)).1

theorem left29CoveredRows : ∀ i < left29Expanded.size,
    Coverage.fromRow left29Cache.liftBook left28Reduced (left29Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left29Cache left29Crossing left29Layout left28Reduced left29Expanded left29Chart i (left29TargetChecked i hi)).2

theorem left29Ports : (left29Cache.ops left29Crossing left29Layout).ports = (left29Crossing.geometry left28Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left29Port

theorem left29Rows : Extension left29Crossing left28Reduced left29Expanded left29Chart.fromId left29Chart.idOf (left29Cache.ops left29Crossing left29Layout) :=
  extension_of_port_checks op _ _ _ _ left29Ports left29Source left29Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
