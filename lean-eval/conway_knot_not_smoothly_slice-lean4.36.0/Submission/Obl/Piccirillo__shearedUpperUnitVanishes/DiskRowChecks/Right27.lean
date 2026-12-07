-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right27SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right27SourcePart4To5
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right27TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right27TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right27Cache.ops right27Crossing right27Layout

private theorem right27Port0 : audit (right27Cache.portBook.validAt portCodec (right27Crossing.matchPorts right27Layout)) 0 128 = true := by decide +kernel

private theorem right27Port128 : audit (right27Cache.portBook.validAt portCodec (right27Crossing.matchPorts right27Layout)) 128 128 = true := by decide +kernel

private theorem right27Port256 : audit (right27Cache.portBook.validAt portCodec (right27Crossing.matchPorts right27Layout)) 256 8 = true := by decide +kernel

private theorem right27Port0N256 : audit (right27Cache.portBook.validAt portCodec (right27Crossing.matchPorts right27Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right27Port0 right27Port128

private theorem right27Port0N264 : audit (right27Cache.portBook.validAt portCodec (right27Crossing.matchPorts right27Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right27Port0N256 right27Port256

theorem right27Port : ∀ i < right27Cache.portBook.size, (right27Cache.portBook.validAt portCodec (right27Crossing.matchPorts right27Layout)) i = true :=
  fun i hi => audit_at right27Port0N264 (Nat.zero_le i) hi

private theorem right27SourceChunkAt0Count1024 : audit (checkOld op right26Reduced right27Expanded right27Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right27SourcePart0 Parts.right27SourcePart1

private theorem right27SourceChunkAt1024Count1024 : audit (checkOld op right26Reduced right27Expanded right27Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right27SourcePart2 Parts.right27SourcePart3

private theorem right27SourceChunkAt2048Count550 : audit (checkOld op right26Reduced right27Expanded right27Chart) 2048 550 = true :=
  @audit_join _ 2048 512 38 Parts.right27SourcePart4 Parts.right27SourcePart5

private theorem right27SourceChunkAt0Count2048 : audit (checkOld op right26Reduced right27Expanded right27Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right27SourceChunkAt0Count1024 right27SourceChunkAt1024Count1024

private theorem right27Source0N2598 : audit (checkOld op right26Reduced right27Expanded right27Chart) 0 2598 = true :=
  @audit_join _ 0 2048 550 right27SourceChunkAt0Count2048 right27SourceChunkAt2048Count550

private theorem right27Source : ∀ i < right26Reduced.size, (checkOld op right26Reduced right27Expanded right27Chart) i = true :=
  fun i hi => audit_at right27Source0N2598 (Nat.zero_le i) hi

private theorem right27TargetChunkAt0Count1024 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right27TargetPart0 Parts.right27TargetPart1

private theorem right27TargetChunkAt1024Count1024 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right27TargetPart2 Parts.right27TargetPart3

private theorem right27TargetChunkAt2048Count1024 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right27TargetPart4 Parts.right27TargetPart5

private theorem right27TargetChunkAt3072Count521 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 3072 521 = true :=
  @audit_join _ 3072 512 9 Parts.right27TargetPart6 Parts.right27TargetPart7

private theorem right27TargetChunkAt0Count2048 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right27TargetChunkAt0Count1024 right27TargetChunkAt1024Count1024

private theorem right27TargetChunkAt2048Count1545 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 2048 1545 = true :=
  @audit_join _ 2048 1024 521 right27TargetChunkAt2048Count1024 right27TargetChunkAt3072Count521

private theorem right27Target0N3593 : audit (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) 0 3593 = true :=
  @audit_join _ 0 2048 1545 right27TargetChunkAt0Count2048 right27TargetChunkAt2048Count1545

private theorem right27TargetChecked : ∀ i < right27Expanded.size, (CheckedRows.check right27Cache op right27Crossing right26Reduced right27Expanded right27Chart) i = true :=
  fun i hi => audit_at right27Target0N3593 (Nat.zero_le i) hi

private theorem right27Target : ∀ i < right27Expanded.size,
    checkNew op right27Crossing right26Reduced right27Expanded right27Chart i = true :=
  fun i hi => (CheckedRows.check_sound right27Cache right27Crossing right27Layout right26Reduced right27Expanded right27Chart i (right27TargetChecked i hi)).1

theorem right27CoveredRows : ∀ i < right27Expanded.size,
    Coverage.fromRow right27Cache.liftBook right26Reduced (right27Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right27Cache right27Crossing right27Layout right26Reduced right27Expanded right27Chart i (right27TargetChecked i hi)).2

theorem right27Ports : (right27Cache.ops right27Crossing right27Layout).ports = (right27Crossing.geometry right26Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right27Port

theorem right27Rows : Extension right27Crossing right26Reduced right27Expanded right27Chart.fromId right27Chart.idOf (right27Cache.ops right27Crossing right27Layout) :=
  extension_of_port_checks op _ _ _ _ right27Ports right27Source right27Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
