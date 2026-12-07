-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right28SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right28SourcePart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right28TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right28TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right28Cache.ops right28Crossing right28Layout

private theorem right28Port0 : audit (right28Cache.portBook.validAt portCodec (right28Crossing.matchPorts right28Layout)) 0 128 = true := by decide +kernel

private theorem right28Port128 : audit (right28Cache.portBook.validAt portCodec (right28Crossing.matchPorts right28Layout)) 128 128 = true := by decide +kernel

private theorem right28Port256 : audit (right28Cache.portBook.validAt portCodec (right28Crossing.matchPorts right28Layout)) 256 8 = true := by decide +kernel

private theorem right28Port0N256 : audit (right28Cache.portBook.validAt portCodec (right28Crossing.matchPorts right28Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right28Port0 right28Port128

private theorem right28Port0N264 : audit (right28Cache.portBook.validAt portCodec (right28Crossing.matchPorts right28Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right28Port0N256 right28Port256

theorem right28Port : ∀ i < right28Cache.portBook.size, (right28Cache.portBook.validAt portCodec (right28Crossing.matchPorts right28Layout)) i = true :=
  fun i hi => audit_at right28Port0N264 (Nat.zero_le i) hi

private theorem right28SourceChunkAt0Count1024 : audit (checkOld op right27Reduced right28Expanded right28Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right28SourcePart0 Parts.right28SourcePart1

private theorem right28SourceChunkAt1024Count1024 : audit (checkOld op right27Reduced right28Expanded right28Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right28SourcePart2 Parts.right28SourcePart3

private theorem right28SourceChunkAt2048Count1024 : audit (checkOld op right27Reduced right28Expanded right28Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right28SourcePart4 Parts.right28SourcePart5

private theorem right28SourceChunkAt3072Count521 : audit (checkOld op right27Reduced right28Expanded right28Chart) 3072 521 = true :=
  @audit_join _ 3072 512 9 Parts.right28SourcePart6 Parts.right28SourcePart7

private theorem right28SourceChunkAt0Count2048 : audit (checkOld op right27Reduced right28Expanded right28Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right28SourceChunkAt0Count1024 right28SourceChunkAt1024Count1024

private theorem right28SourceChunkAt2048Count1545 : audit (checkOld op right27Reduced right28Expanded right28Chart) 2048 1545 = true :=
  @audit_join _ 2048 1024 521 right28SourceChunkAt2048Count1024 right28SourceChunkAt3072Count521

private theorem right28Source0N3593 : audit (checkOld op right27Reduced right28Expanded right28Chart) 0 3593 = true :=
  @audit_join _ 0 2048 1545 right28SourceChunkAt0Count2048 right28SourceChunkAt2048Count1545

private theorem right28Source : ∀ i < right27Reduced.size, (checkOld op right27Reduced right28Expanded right28Chart) i = true :=
  fun i hi => audit_at right28Source0N3593 (Nat.zero_le i) hi

private theorem right28TargetChunkAt0Count1024 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right28TargetPart0 Parts.right28TargetPart1

private theorem right28TargetChunkAt1024Count1024 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right28TargetPart2 Parts.right28TargetPart3

private theorem right28TargetChunkAt2048Count1024 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right28TargetPart4 Parts.right28TargetPart5

private theorem right28TargetChunkAt3072Count1023 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 3072 1023 = true :=
  @audit_join _ 3072 512 511 Parts.right28TargetPart6 Parts.right28TargetPart7

private theorem right28TargetChunkAt0Count2048 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right28TargetChunkAt0Count1024 right28TargetChunkAt1024Count1024

private theorem right28TargetChunkAt2048Count2047 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 2048 2047 = true :=
  @audit_join _ 2048 1024 1023 right28TargetChunkAt2048Count1024 right28TargetChunkAt3072Count1023

private theorem right28Target0N4095 : audit (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) 0 4095 = true :=
  @audit_join _ 0 2048 2047 right28TargetChunkAt0Count2048 right28TargetChunkAt2048Count2047

private theorem right28TargetChecked : ∀ i < right28Expanded.size, (CheckedRows.check right28Cache op right28Crossing right27Reduced right28Expanded right28Chart) i = true :=
  fun i hi => audit_at right28Target0N4095 (Nat.zero_le i) hi

private theorem right28Target : ∀ i < right28Expanded.size,
    checkNew op right28Crossing right27Reduced right28Expanded right28Chart i = true :=
  fun i hi => (CheckedRows.check_sound right28Cache right28Crossing right28Layout right27Reduced right28Expanded right28Chart i (right28TargetChecked i hi)).1

theorem right28CoveredRows : ∀ i < right28Expanded.size,
    Coverage.fromRow right28Cache.liftBook right27Reduced (right28Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right28Cache right28Crossing right28Layout right27Reduced right28Expanded right28Chart i (right28TargetChecked i hi)).2

theorem right28Ports : (right28Cache.ops right28Crossing right28Layout).ports = (right28Crossing.geometry right27Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right28Port

theorem right28Rows : Extension right28Crossing right27Reduced right28Expanded right28Chart.fromId right28Chart.idOf (right28Cache.ops right28Crossing right28Layout) :=
  extension_of_port_checks op _ _ _ _ right28Ports right28Source right28Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
