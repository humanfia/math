-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left30SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left30SourcePart4To6
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left30TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left30TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left30TargetPart8
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left30Cache.ops left30Crossing left30Layout

private theorem left30Port0 : audit (left30Cache.portBook.validAt portCodec (left30Crossing.matchPorts left30Layout)) 0 128 = true := by decide +kernel

private theorem left30Port128 : audit (left30Cache.portBook.validAt portCodec (left30Crossing.matchPorts left30Layout)) 128 128 = true := by decide +kernel

private theorem left30Port256 : audit (left30Cache.portBook.validAt portCodec (left30Crossing.matchPorts left30Layout)) 256 8 = true := by decide +kernel

private theorem left30Port0N256 : audit (left30Cache.portBook.validAt portCodec (left30Crossing.matchPorts left30Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left30Port0 left30Port128

private theorem left30Port0N264 : audit (left30Cache.portBook.validAt portCodec (left30Crossing.matchPorts left30Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left30Port0N256 left30Port256

theorem left30Port : ∀ i < left30Cache.portBook.size, (left30Cache.portBook.validAt portCodec (left30Crossing.matchPorts left30Layout)) i = true :=
  fun i hi => audit_at left30Port0N264 (Nat.zero_le i) hi

private theorem left30SourceChunkAt0Count1024 : audit (checkOld op left29Reduced left30Expanded left30Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left30SourcePart0 Parts.left30SourcePart1

private theorem left30SourceChunkAt1024Count1024 : audit (checkOld op left29Reduced left30Expanded left30Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left30SourcePart2 Parts.left30SourcePart3

private theorem left30SourceChunkAt2048Count1024 : audit (checkOld op left29Reduced left30Expanded left30Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left30SourcePart4 Parts.left30SourcePart5

private theorem left30SourceChunkAt0Count2048 : audit (checkOld op left29Reduced left30Expanded left30Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left30SourceChunkAt0Count1024 left30SourceChunkAt1024Count1024

private theorem left30SourceChunkAt2048Count1030 : audit (checkOld op left29Reduced left30Expanded left30Chart) 2048 1030 = true :=
  @audit_join _ 2048 1024 6 left30SourceChunkAt2048Count1024 Parts.left30SourcePart6

private theorem left30Source0N3078 : audit (checkOld op left29Reduced left30Expanded left30Chart) 0 3078 = true :=
  @audit_join _ 0 2048 1030 left30SourceChunkAt0Count2048 left30SourceChunkAt2048Count1030

private theorem left30Source : ∀ i < left29Reduced.size, (checkOld op left29Reduced left30Expanded left30Chart) i = true :=
  fun i hi => audit_at left30Source0N3078 (Nat.zero_le i) hi

private theorem left30TargetChunkAt0Count1024 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left30TargetPart0 Parts.left30TargetPart1

private theorem left30TargetChunkAt1024Count1024 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left30TargetPart2 Parts.left30TargetPart3

private theorem left30TargetChunkAt2048Count1024 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left30TargetPart4 Parts.left30TargetPart5

private theorem left30TargetChunkAt3072Count1024 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.left30TargetPart6 Parts.left30TargetPart7

private theorem left30TargetChunkAt0Count2048 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left30TargetChunkAt0Count1024 left30TargetChunkAt1024Count1024

private theorem left30TargetChunkAt2048Count2048 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left30TargetChunkAt2048Count1024 left30TargetChunkAt3072Count1024

private theorem left30TargetChunkAt0Count4096 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 left30TargetChunkAt0Count2048 left30TargetChunkAt2048Count2048

private theorem left30Target0N4396 : audit (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) 0 4396 = true :=
  @audit_join _ 0 4096 300 left30TargetChunkAt0Count4096 Parts.left30TargetPart8

private theorem left30TargetChecked : ∀ i < left30Expanded.size, (CheckedRows.check left30Cache op left30Crossing left29Reduced left30Expanded left30Chart) i = true :=
  fun i hi => audit_at left30Target0N4396 (Nat.zero_le i) hi

private theorem left30Target : ∀ i < left30Expanded.size,
    checkNew op left30Crossing left29Reduced left30Expanded left30Chart i = true :=
  fun i hi => (CheckedRows.check_sound left30Cache left30Crossing left30Layout left29Reduced left30Expanded left30Chart i (left30TargetChecked i hi)).1

theorem left30CoveredRows : ∀ i < left30Expanded.size,
    Coverage.fromRow left30Cache.liftBook left29Reduced (left30Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left30Cache left30Crossing left30Layout left29Reduced left30Expanded left30Chart i (left30TargetChecked i hi)).2

theorem left30Ports : (left30Cache.ops left30Crossing left30Layout).ports = (left30Crossing.geometry left29Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left30Port

theorem left30Rows : Extension left30Crossing left29Reduced left30Expanded left30Chart.fromId left30Chart.idOf (left30Cache.ops left30Crossing left30Layout) :=
  extension_of_port_checks op _ _ _ _ left30Ports left30Source left30Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
