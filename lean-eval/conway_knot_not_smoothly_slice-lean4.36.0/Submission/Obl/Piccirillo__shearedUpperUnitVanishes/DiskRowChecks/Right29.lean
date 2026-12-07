-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right29SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right29SourcePart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right29TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right29TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right29TargetPart8
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right29Cache.ops right29Crossing right29Layout

private theorem right29Port0 : audit (right29Cache.portBook.validAt portCodec (right29Crossing.matchPorts right29Layout)) 0 128 = true := by decide +kernel

private theorem right29Port128 : audit (right29Cache.portBook.validAt portCodec (right29Crossing.matchPorts right29Layout)) 128 128 = true := by decide +kernel

private theorem right29Port256 : audit (right29Cache.portBook.validAt portCodec (right29Crossing.matchPorts right29Layout)) 256 8 = true := by decide +kernel

private theorem right29Port0N256 : audit (right29Cache.portBook.validAt portCodec (right29Crossing.matchPorts right29Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right29Port0 right29Port128

private theorem right29Port0N264 : audit (right29Cache.portBook.validAt portCodec (right29Crossing.matchPorts right29Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right29Port0N256 right29Port256

theorem right29Port : ∀ i < right29Cache.portBook.size, (right29Cache.portBook.validAt portCodec (right29Crossing.matchPorts right29Layout)) i = true :=
  fun i hi => audit_at right29Port0N264 (Nat.zero_le i) hi

private theorem right29SourceChunkAt0Count1024 : audit (checkOld op right28Reduced right29Expanded right29Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right29SourcePart0 Parts.right29SourcePart1

private theorem right29SourceChunkAt1024Count1024 : audit (checkOld op right28Reduced right29Expanded right29Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right29SourcePart2 Parts.right29SourcePart3

private theorem right29SourceChunkAt2048Count1024 : audit (checkOld op right28Reduced right29Expanded right29Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right29SourcePart4 Parts.right29SourcePart5

private theorem right29SourceChunkAt3072Count1023 : audit (checkOld op right28Reduced right29Expanded right29Chart) 3072 1023 = true :=
  @audit_join _ 3072 512 511 Parts.right29SourcePart6 Parts.right29SourcePart7

private theorem right29SourceChunkAt0Count2048 : audit (checkOld op right28Reduced right29Expanded right29Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right29SourceChunkAt0Count1024 right29SourceChunkAt1024Count1024

private theorem right29SourceChunkAt2048Count2047 : audit (checkOld op right28Reduced right29Expanded right29Chart) 2048 2047 = true :=
  @audit_join _ 2048 1024 1023 right29SourceChunkAt2048Count1024 right29SourceChunkAt3072Count1023

private theorem right29Source0N4095 : audit (checkOld op right28Reduced right29Expanded right29Chart) 0 4095 = true :=
  @audit_join _ 0 2048 2047 right29SourceChunkAt0Count2048 right29SourceChunkAt2048Count2047

private theorem right29Source : ∀ i < right28Reduced.size, (checkOld op right28Reduced right29Expanded right29Chart) i = true :=
  fun i hi => audit_at right29Source0N4095 (Nat.zero_le i) hi

private theorem right29TargetChunkAt0Count1024 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right29TargetPart0 Parts.right29TargetPart1

private theorem right29TargetChunkAt1024Count1024 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right29TargetPart2 Parts.right29TargetPart3

private theorem right29TargetChunkAt2048Count1024 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right29TargetPart4 Parts.right29TargetPart5

private theorem right29TargetChunkAt3072Count1024 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.right29TargetPart6 Parts.right29TargetPart7

private theorem right29TargetChunkAt0Count2048 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right29TargetChunkAt0Count1024 right29TargetChunkAt1024Count1024

private theorem right29TargetChunkAt2048Count2048 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 right29TargetChunkAt2048Count1024 right29TargetChunkAt3072Count1024

private theorem right29TargetChunkAt0Count4096 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 right29TargetChunkAt0Count2048 right29TargetChunkAt2048Count2048

private theorem right29Target0N4133 : audit (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) 0 4133 = true :=
  @audit_join _ 0 4096 37 right29TargetChunkAt0Count4096 Parts.right29TargetPart8

private theorem right29TargetChecked : ∀ i < right29Expanded.size, (CheckedRows.check right29Cache op right29Crossing right28Reduced right29Expanded right29Chart) i = true :=
  fun i hi => audit_at right29Target0N4133 (Nat.zero_le i) hi

private theorem right29Target : ∀ i < right29Expanded.size,
    checkNew op right29Crossing right28Reduced right29Expanded right29Chart i = true :=
  fun i hi => (CheckedRows.check_sound right29Cache right29Crossing right29Layout right28Reduced right29Expanded right29Chart i (right29TargetChecked i hi)).1

theorem right29CoveredRows : ∀ i < right29Expanded.size,
    Coverage.fromRow right29Cache.liftBook right28Reduced (right29Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right29Cache right29Crossing right29Layout right28Reduced right29Expanded right29Chart i (right29TargetChecked i hi)).2

theorem right29Ports : (right29Cache.ops right29Crossing right29Layout).ports = (right29Crossing.geometry right28Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right29Port

theorem right29Rows : Extension right29Crossing right28Reduced right29Expanded right29Chart.fromId right29Chart.idOf (right29Cache.ops right29Crossing right29Layout) :=
  extension_of_port_checks op _ _ _ _ right29Ports right29Source right29Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
