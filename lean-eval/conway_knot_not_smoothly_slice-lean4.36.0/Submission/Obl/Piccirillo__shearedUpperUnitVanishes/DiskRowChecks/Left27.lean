-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left27SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left27SourcePart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left27TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left27TargetPart4To5
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left27Cache.ops left27Crossing left27Layout

private theorem left27Port0 : audit (left27Cache.portBook.validAt portCodec (left27Crossing.matchPorts left27Layout)) 0 128 = true := by decide +kernel

private theorem left27Port128 : audit (left27Cache.portBook.validAt portCodec (left27Crossing.matchPorts left27Layout)) 128 128 = true := by decide +kernel

private theorem left27Port256 : audit (left27Cache.portBook.validAt portCodec (left27Crossing.matchPorts left27Layout)) 256 8 = true := by decide +kernel

private theorem left27Port0N256 : audit (left27Cache.portBook.validAt portCodec (left27Crossing.matchPorts left27Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left27Port0 left27Port128

private theorem left27Port0N264 : audit (left27Cache.portBook.validAt portCodec (left27Crossing.matchPorts left27Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left27Port0N256 left27Port256

theorem left27Port : ∀ i < left27Cache.portBook.size, (left27Cache.portBook.validAt portCodec (left27Crossing.matchPorts left27Layout)) i = true :=
  fun i hi => audit_at left27Port0N264 (Nat.zero_le i) hi

private theorem left27SourceChunkAt0Count1024 : audit (checkOld op left26Reduced left27Expanded left27Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left27SourcePart0 Parts.left27SourcePart1

private theorem left27SourceChunkAt1024Count1024 : audit (checkOld op left26Reduced left27Expanded left27Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left27SourcePart2 Parts.left27SourcePart3

private theorem left27SourceChunkAt0Count2048 : audit (checkOld op left26Reduced left27Expanded left27Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left27SourceChunkAt0Count1024 left27SourceChunkAt1024Count1024

private theorem left27Source0N2498 : audit (checkOld op left26Reduced left27Expanded left27Chart) 0 2498 = true :=
  @audit_join _ 0 2048 450 left27SourceChunkAt0Count2048 Parts.left27SourcePart4

private theorem left27Source : ∀ i < left26Reduced.size, (checkOld op left26Reduced left27Expanded left27Chart) i = true :=
  fun i hi => audit_at left27Source0N2498 (Nat.zero_le i) hi

private theorem left27TargetChunkAt0Count1024 : audit (CheckedRows.check left27Cache op left27Crossing left26Reduced left27Expanded left27Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left27TargetPart0 Parts.left27TargetPart1

private theorem left27TargetChunkAt1024Count1024 : audit (CheckedRows.check left27Cache op left27Crossing left26Reduced left27Expanded left27Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left27TargetPart2 Parts.left27TargetPart3

private theorem left27TargetChunkAt2048Count1008 : audit (CheckedRows.check left27Cache op left27Crossing left26Reduced left27Expanded left27Chart) 2048 1008 = true :=
  @audit_join _ 2048 512 496 Parts.left27TargetPart4 Parts.left27TargetPart5

private theorem left27TargetChunkAt0Count2048 : audit (CheckedRows.check left27Cache op left27Crossing left26Reduced left27Expanded left27Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left27TargetChunkAt0Count1024 left27TargetChunkAt1024Count1024

private theorem left27Target0N3056 : audit (CheckedRows.check left27Cache op left27Crossing left26Reduced left27Expanded left27Chart) 0 3056 = true :=
  @audit_join _ 0 2048 1008 left27TargetChunkAt0Count2048 left27TargetChunkAt2048Count1008

private theorem left27TargetChecked : ∀ i < left27Expanded.size, (CheckedRows.check left27Cache op left27Crossing left26Reduced left27Expanded left27Chart) i = true :=
  fun i hi => audit_at left27Target0N3056 (Nat.zero_le i) hi

private theorem left27Target : ∀ i < left27Expanded.size,
    checkNew op left27Crossing left26Reduced left27Expanded left27Chart i = true :=
  fun i hi => (CheckedRows.check_sound left27Cache left27Crossing left27Layout left26Reduced left27Expanded left27Chart i (left27TargetChecked i hi)).1

theorem left27CoveredRows : ∀ i < left27Expanded.size,
    Coverage.fromRow left27Cache.liftBook left26Reduced (left27Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left27Cache left27Crossing left27Layout left26Reduced left27Expanded left27Chart i (left27TargetChecked i hi)).2

theorem left27Ports : (left27Cache.ops left27Crossing left27Layout).ports = (left27Crossing.geometry left26Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left27Port

theorem left27Rows : Extension left27Crossing left26Reduced left27Expanded left27Chart.fromId left27Chart.idOf (left27Cache.ops left27Crossing left27Layout) :=
  extension_of_port_checks op _ _ _ _ left27Ports left27Source left27Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
