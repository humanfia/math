-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left31SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left31SourcePart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left31SourcePart8
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left31TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left31TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left31TargetPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left31Cache.ops left31Crossing left31Layout

private theorem left31Port0 : audit (left31Cache.portBook.validAt portCodec (left31Crossing.matchPorts left31Layout)) 0 128 = true := by decide +kernel

private theorem left31Port128 : audit (left31Cache.portBook.validAt portCodec (left31Crossing.matchPorts left31Layout)) 128 128 = true := by decide +kernel

private theorem left31Port256 : audit (left31Cache.portBook.validAt portCodec (left31Crossing.matchPorts left31Layout)) 256 8 = true := by decide +kernel

private theorem left31Port0N256 : audit (left31Cache.portBook.validAt portCodec (left31Crossing.matchPorts left31Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left31Port0 left31Port128

private theorem left31Port0N264 : audit (left31Cache.portBook.validAt portCodec (left31Crossing.matchPorts left31Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left31Port0N256 left31Port256

theorem left31Port : ∀ i < left31Cache.portBook.size, (left31Cache.portBook.validAt portCodec (left31Crossing.matchPorts left31Layout)) i = true :=
  fun i hi => audit_at left31Port0N264 (Nat.zero_le i) hi

private theorem left31SourceChunkAt0Count1024 : audit (checkOld op left30Reduced left31Expanded left31Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left31SourcePart0 Parts.left31SourcePart1

private theorem left31SourceChunkAt1024Count1024 : audit (checkOld op left30Reduced left31Expanded left31Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left31SourcePart2 Parts.left31SourcePart3

private theorem left31SourceChunkAt2048Count1024 : audit (checkOld op left30Reduced left31Expanded left31Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left31SourcePart4 Parts.left31SourcePart5

private theorem left31SourceChunkAt3072Count1024 : audit (checkOld op left30Reduced left31Expanded left31Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.left31SourcePart6 Parts.left31SourcePart7

private theorem left31SourceChunkAt0Count2048 : audit (checkOld op left30Reduced left31Expanded left31Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left31SourceChunkAt0Count1024 left31SourceChunkAt1024Count1024

private theorem left31SourceChunkAt2048Count2048 : audit (checkOld op left30Reduced left31Expanded left31Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left31SourceChunkAt2048Count1024 left31SourceChunkAt3072Count1024

private theorem left31SourceChunkAt0Count4096 : audit (checkOld op left30Reduced left31Expanded left31Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 left31SourceChunkAt0Count2048 left31SourceChunkAt2048Count2048

private theorem left31Source0N4396 : audit (checkOld op left30Reduced left31Expanded left31Chart) 0 4396 = true :=
  @audit_join _ 0 4096 300 left31SourceChunkAt0Count4096 Parts.left31SourcePart8

private theorem left31Source : ∀ i < left30Reduced.size, (checkOld op left30Reduced left31Expanded left31Chart) i = true :=
  fun i hi => audit_at left31Source0N4396 (Nat.zero_le i) hi

private theorem left31TargetChunkAt0Count1024 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left31TargetPart0 Parts.left31TargetPart1

private theorem left31TargetChunkAt1024Count1024 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left31TargetPart2 Parts.left31TargetPart3

private theorem left31TargetChunkAt2048Count1024 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left31TargetPart4 Parts.left31TargetPart5

private theorem left31TargetChunkAt3072Count1024 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.left31TargetPart6 Parts.left31TargetPart7

private theorem left31TargetChunkAt4096Count1024 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 4096 1024 = true :=
  @audit_join _ 4096 512 512 Parts.left31TargetPart8 Parts.left31TargetPart9

private theorem left31TargetChunkAt5120Count750 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 5120 750 = true :=
  @audit_join _ 5120 512 238 Parts.left31TargetPart10 Parts.left31TargetPart11

private theorem left31TargetChunkAt0Count2048 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left31TargetChunkAt0Count1024 left31TargetChunkAt1024Count1024

private theorem left31TargetChunkAt2048Count2048 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left31TargetChunkAt2048Count1024 left31TargetChunkAt3072Count1024

private theorem left31TargetChunkAt4096Count1774 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 4096 1774 = true :=
  @audit_join _ 4096 1024 750 left31TargetChunkAt4096Count1024 left31TargetChunkAt5120Count750

private theorem left31TargetChunkAt0Count4096 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 left31TargetChunkAt0Count2048 left31TargetChunkAt2048Count2048

private theorem left31Target0N5870 : audit (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) 0 5870 = true :=
  @audit_join _ 0 4096 1774 left31TargetChunkAt0Count4096 left31TargetChunkAt4096Count1774

private theorem left31TargetChecked : ∀ i < left31Expanded.size, (CheckedRows.check left31Cache op left31Crossing left30Reduced left31Expanded left31Chart) i = true :=
  fun i hi => audit_at left31Target0N5870 (Nat.zero_le i) hi

private theorem left31Target : ∀ i < left31Expanded.size,
    checkNew op left31Crossing left30Reduced left31Expanded left31Chart i = true :=
  fun i hi => (CheckedRows.check_sound left31Cache left31Crossing left31Layout left30Reduced left31Expanded left31Chart i (left31TargetChecked i hi)).1

theorem left31CoveredRows : ∀ i < left31Expanded.size,
    Coverage.fromRow left31Cache.liftBook left30Reduced (left31Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left31Cache left31Crossing left31Layout left30Reduced left31Expanded left31Chart i (left31TargetChecked i hi)).2

theorem left31Ports : (left31Cache.ops left31Crossing left31Layout).ports = (left31Crossing.geometry left30Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left31Port

theorem left31Rows : Extension left31Crossing left30Reduced left31Expanded left31Chart.fromId left31Chart.idOf (left31Cache.ops left31Crossing left31Layout) :=
  extension_of_port_checks op _ _ _ _ left31Ports left31Source left31Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
