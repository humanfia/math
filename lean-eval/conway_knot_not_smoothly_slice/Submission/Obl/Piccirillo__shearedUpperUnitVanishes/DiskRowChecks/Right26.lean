-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right26SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right26SourcePart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right26TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right26TargetPart4To5
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right26Cache.ops right26Crossing right26Layout

private theorem right26Port0 : audit (right26Cache.portBook.validAt portCodec (right26Crossing.matchPorts right26Layout)) 0 128 = true := by decide +kernel

private theorem right26Port128 : audit (right26Cache.portBook.validAt portCodec (right26Crossing.matchPorts right26Layout)) 128 128 = true := by decide +kernel

private theorem right26Port256 : audit (right26Cache.portBook.validAt portCodec (right26Crossing.matchPorts right26Layout)) 256 8 = true := by decide +kernel

private theorem right26Port0N256 : audit (right26Cache.portBook.validAt portCodec (right26Crossing.matchPorts right26Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right26Port0 right26Port128

private theorem right26Port0N264 : audit (right26Cache.portBook.validAt portCodec (right26Crossing.matchPorts right26Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right26Port0N256 right26Port256

theorem right26Port : ∀ i < right26Cache.portBook.size, (right26Cache.portBook.validAt portCodec (right26Crossing.matchPorts right26Layout)) i = true :=
  fun i hi => audit_at right26Port0N264 (Nat.zero_le i) hi

private theorem right26SourceChunkAt0Count1024 : audit (checkOld op right25Reduced right26Expanded right26Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right26SourcePart0 Parts.right26SourcePart1

private theorem right26SourceChunkAt1024Count1024 : audit (checkOld op right25Reduced right26Expanded right26Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right26SourcePart2 Parts.right26SourcePart3

private theorem right26SourceChunkAt0Count2048 : audit (checkOld op right25Reduced right26Expanded right26Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right26SourceChunkAt0Count1024 right26SourceChunkAt1024Count1024

private theorem right26Source0N2100 : audit (checkOld op right25Reduced right26Expanded right26Chart) 0 2100 = true :=
  @audit_join _ 0 2048 52 right26SourceChunkAt0Count2048 Parts.right26SourcePart4

private theorem right26Source : ∀ i < right25Reduced.size, (checkOld op right25Reduced right26Expanded right26Chart) i = true :=
  fun i hi => audit_at right26Source0N2100 (Nat.zero_le i) hi

private theorem right26TargetChunkAt0Count1024 : audit (CheckedRows.check right26Cache op right26Crossing right25Reduced right26Expanded right26Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right26TargetPart0 Parts.right26TargetPart1

private theorem right26TargetChunkAt1024Count1024 : audit (CheckedRows.check right26Cache op right26Crossing right25Reduced right26Expanded right26Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right26TargetPart2 Parts.right26TargetPart3

private theorem right26TargetChunkAt2048Count550 : audit (CheckedRows.check right26Cache op right26Crossing right25Reduced right26Expanded right26Chart) 2048 550 = true :=
  @audit_join _ 2048 512 38 Parts.right26TargetPart4 Parts.right26TargetPart5

private theorem right26TargetChunkAt0Count2048 : audit (CheckedRows.check right26Cache op right26Crossing right25Reduced right26Expanded right26Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right26TargetChunkAt0Count1024 right26TargetChunkAt1024Count1024

private theorem right26Target0N2598 : audit (CheckedRows.check right26Cache op right26Crossing right25Reduced right26Expanded right26Chart) 0 2598 = true :=
  @audit_join _ 0 2048 550 right26TargetChunkAt0Count2048 right26TargetChunkAt2048Count550

private theorem right26TargetChecked : ∀ i < right26Expanded.size, (CheckedRows.check right26Cache op right26Crossing right25Reduced right26Expanded right26Chart) i = true :=
  fun i hi => audit_at right26Target0N2598 (Nat.zero_le i) hi

private theorem right26Target : ∀ i < right26Expanded.size,
    checkNew op right26Crossing right25Reduced right26Expanded right26Chart i = true :=
  fun i hi => (CheckedRows.check_sound right26Cache right26Crossing right26Layout right25Reduced right26Expanded right26Chart i (right26TargetChecked i hi)).1

theorem right26CoveredRows : ∀ i < right26Expanded.size,
    Coverage.fromRow right26Cache.liftBook right25Reduced (right26Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right26Cache right26Crossing right26Layout right25Reduced right26Expanded right26Chart i (right26TargetChecked i hi)).2

theorem right26Ports : (right26Cache.ops right26Crossing right26Layout).ports = (right26Crossing.geometry right25Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right26Port

theorem right26Rows : Extension right26Crossing right25Reduced right26Expanded right26Chart.fromId right26Chart.idOf (right26Cache.ops right26Crossing right26Layout) :=
  extension_of_port_checks op _ _ _ _ right26Ports right26Source right26Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
