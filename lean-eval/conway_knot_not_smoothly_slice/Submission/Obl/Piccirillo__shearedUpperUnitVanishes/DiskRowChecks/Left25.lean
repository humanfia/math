-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left25SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left25SourcePart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left25TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left25TargetPart4To5
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left25Cache.ops left25Crossing left25Layout

private theorem left25Port0 : audit (left25Cache.portBook.validAt portCodec (left25Crossing.matchPorts left25Layout)) 0 128 = true := by decide +kernel

private theorem left25Port128 : audit (left25Cache.portBook.validAt portCodec (left25Crossing.matchPorts left25Layout)) 128 128 = true := by decide +kernel

private theorem left25Port256 : audit (left25Cache.portBook.validAt portCodec (left25Crossing.matchPorts left25Layout)) 256 8 = true := by decide +kernel

private theorem left25Port0N256 : audit (left25Cache.portBook.validAt portCodec (left25Crossing.matchPorts left25Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left25Port0 left25Port128

private theorem left25Port0N264 : audit (left25Cache.portBook.validAt portCodec (left25Crossing.matchPorts left25Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left25Port0N256 left25Port256

theorem left25Port : ∀ i < left25Cache.portBook.size, (left25Cache.portBook.validAt portCodec (left25Crossing.matchPorts left25Layout)) i = true :=
  fun i hi => audit_at left25Port0N264 (Nat.zero_le i) hi

private theorem left25SourceChunkAt0Count1024 : audit (checkOld op left24Reduced left25Expanded left25Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left25SourcePart0 Parts.left25SourcePart1

private theorem left25SourceChunkAt1024Count1024 : audit (checkOld op left24Reduced left25Expanded left25Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left25SourcePart2 Parts.left25SourcePart3

private theorem left25SourceChunkAt0Count2048 : audit (checkOld op left24Reduced left25Expanded left25Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left25SourceChunkAt0Count1024 left25SourceChunkAt1024Count1024

private theorem left25Source0N2254 : audit (checkOld op left24Reduced left25Expanded left25Chart) 0 2254 = true :=
  @audit_join _ 0 2048 206 left25SourceChunkAt0Count2048 Parts.left25SourcePart4

private theorem left25Source : ∀ i < left24Reduced.size, (checkOld op left24Reduced left25Expanded left25Chart) i = true :=
  fun i hi => audit_at left25Source0N2254 (Nat.zero_le i) hi

private theorem left25TargetChunkAt0Count1024 : audit (CheckedRows.check left25Cache op left25Crossing left24Reduced left25Expanded left25Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left25TargetPart0 Parts.left25TargetPart1

private theorem left25TargetChunkAt1024Count1024 : audit (CheckedRows.check left25Cache op left25Crossing left24Reduced left25Expanded left25Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left25TargetPart2 Parts.left25TargetPart3

private theorem left25TargetChunkAt2048Count560 : audit (CheckedRows.check left25Cache op left25Crossing left24Reduced left25Expanded left25Chart) 2048 560 = true :=
  @audit_join _ 2048 512 48 Parts.left25TargetPart4 Parts.left25TargetPart5

private theorem left25TargetChunkAt0Count2048 : audit (CheckedRows.check left25Cache op left25Crossing left24Reduced left25Expanded left25Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left25TargetChunkAt0Count1024 left25TargetChunkAt1024Count1024

private theorem left25Target0N2608 : audit (CheckedRows.check left25Cache op left25Crossing left24Reduced left25Expanded left25Chart) 0 2608 = true :=
  @audit_join _ 0 2048 560 left25TargetChunkAt0Count2048 left25TargetChunkAt2048Count560

private theorem left25TargetChecked : ∀ i < left25Expanded.size, (CheckedRows.check left25Cache op left25Crossing left24Reduced left25Expanded left25Chart) i = true :=
  fun i hi => audit_at left25Target0N2608 (Nat.zero_le i) hi

private theorem left25Target : ∀ i < left25Expanded.size,
    checkNew op left25Crossing left24Reduced left25Expanded left25Chart i = true :=
  fun i hi => (CheckedRows.check_sound left25Cache left25Crossing left25Layout left24Reduced left25Expanded left25Chart i (left25TargetChecked i hi)).1

theorem left25CoveredRows : ∀ i < left25Expanded.size,
    Coverage.fromRow left25Cache.liftBook left24Reduced (left25Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left25Cache left25Crossing left25Layout left24Reduced left25Expanded left25Chart i (left25TargetChecked i hi)).2

theorem left25Ports : (left25Cache.ops left25Crossing left25Layout).ports = (left25Crossing.geometry left24Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left25Port

theorem left25Rows : Extension left25Crossing left24Reduced left25Expanded left25Chart.fromId left25Chart.idOf (left25Cache.ops left25Crossing left25Layout) :=
  extension_of_port_checks op _ _ _ _ left25Ports left25Source left25Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
