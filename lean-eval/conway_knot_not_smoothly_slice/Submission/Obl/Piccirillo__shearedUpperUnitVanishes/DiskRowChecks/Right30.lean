-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right30SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right30SourcePart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right30SourcePart8
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right30TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right30TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right30TargetPart8To10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right30Cache.ops right30Crossing right30Layout

private theorem right30Port0 : audit (right30Cache.portBook.validAt portCodec (right30Crossing.matchPorts right30Layout)) 0 128 = true := by decide +kernel

private theorem right30Port128 : audit (right30Cache.portBook.validAt portCodec (right30Crossing.matchPorts right30Layout)) 128 128 = true := by decide +kernel

private theorem right30Port256 : audit (right30Cache.portBook.validAt portCodec (right30Crossing.matchPorts right30Layout)) 256 8 = true := by decide +kernel

private theorem right30Port0N256 : audit (right30Cache.portBook.validAt portCodec (right30Crossing.matchPorts right30Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right30Port0 right30Port128

private theorem right30Port0N264 : audit (right30Cache.portBook.validAt portCodec (right30Crossing.matchPorts right30Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right30Port0N256 right30Port256

theorem right30Port : ∀ i < right30Cache.portBook.size, (right30Cache.portBook.validAt portCodec (right30Crossing.matchPorts right30Layout)) i = true :=
  fun i hi => audit_at right30Port0N264 (Nat.zero_le i) hi

private theorem right30SourceChunkAt0Count1024 : audit (checkOld op right29Reduced right30Expanded right30Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right30SourcePart0 Parts.right30SourcePart1

private theorem right30SourceChunkAt1024Count1024 : audit (checkOld op right29Reduced right30Expanded right30Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right30SourcePart2 Parts.right30SourcePart3

private theorem right30SourceChunkAt2048Count1024 : audit (checkOld op right29Reduced right30Expanded right30Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right30SourcePart4 Parts.right30SourcePart5

private theorem right30SourceChunkAt3072Count1024 : audit (checkOld op right29Reduced right30Expanded right30Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.right30SourcePart6 Parts.right30SourcePart7

private theorem right30SourceChunkAt0Count2048 : audit (checkOld op right29Reduced right30Expanded right30Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right30SourceChunkAt0Count1024 right30SourceChunkAt1024Count1024

private theorem right30SourceChunkAt2048Count2048 : audit (checkOld op right29Reduced right30Expanded right30Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 right30SourceChunkAt2048Count1024 right30SourceChunkAt3072Count1024

private theorem right30SourceChunkAt0Count4096 : audit (checkOld op right29Reduced right30Expanded right30Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 right30SourceChunkAt0Count2048 right30SourceChunkAt2048Count2048

private theorem right30Source0N4133 : audit (checkOld op right29Reduced right30Expanded right30Chart) 0 4133 = true :=
  @audit_join _ 0 4096 37 right30SourceChunkAt0Count4096 Parts.right30SourcePart8

private theorem right30Source : ∀ i < right29Reduced.size, (checkOld op right29Reduced right30Expanded right30Chart) i = true :=
  fun i hi => audit_at right30Source0N4133 (Nat.zero_le i) hi

private theorem right30TargetChunkAt0Count1024 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right30TargetPart0 Parts.right30TargetPart1

private theorem right30TargetChunkAt1024Count1024 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right30TargetPart2 Parts.right30TargetPart3

private theorem right30TargetChunkAt2048Count1024 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right30TargetPart4 Parts.right30TargetPart5

private theorem right30TargetChunkAt3072Count1024 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.right30TargetPart6 Parts.right30TargetPart7

private theorem right30TargetChunkAt4096Count1024 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 4096 1024 = true :=
  @audit_join _ 4096 512 512 Parts.right30TargetPart8 Parts.right30TargetPart9

private theorem right30TargetChunkAt0Count2048 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right30TargetChunkAt0Count1024 right30TargetChunkAt1024Count1024

private theorem right30TargetChunkAt2048Count2048 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 right30TargetChunkAt2048Count1024 right30TargetChunkAt3072Count1024

private theorem right30TargetChunkAt4096Count1056 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 4096 1056 = true :=
  @audit_join _ 4096 1024 32 right30TargetChunkAt4096Count1024 Parts.right30TargetPart10

private theorem right30TargetChunkAt0Count4096 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 right30TargetChunkAt0Count2048 right30TargetChunkAt2048Count2048

private theorem right30Target0N5152 : audit (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) 0 5152 = true :=
  @audit_join _ 0 4096 1056 right30TargetChunkAt0Count4096 right30TargetChunkAt4096Count1056

private theorem right30TargetChecked : ∀ i < right30Expanded.size, (CheckedRows.check right30Cache op right30Crossing right29Reduced right30Expanded right30Chart) i = true :=
  fun i hi => audit_at right30Target0N5152 (Nat.zero_le i) hi

private theorem right30Target : ∀ i < right30Expanded.size,
    checkNew op right30Crossing right29Reduced right30Expanded right30Chart i = true :=
  fun i hi => (CheckedRows.check_sound right30Cache right30Crossing right30Layout right29Reduced right30Expanded right30Chart i (right30TargetChecked i hi)).1

theorem right30CoveredRows : ∀ i < right30Expanded.size,
    Coverage.fromRow right30Cache.liftBook right29Reduced (right30Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right30Cache right30Crossing right30Layout right29Reduced right30Expanded right30Chart i (right30TargetChecked i hi)).2

theorem right30Ports : (right30Cache.ops right30Crossing right30Layout).ports = (right30Crossing.geometry right29Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right30Port

theorem right30Rows : Extension right30Crossing right29Reduced right30Expanded right30Chart.fromId right30Chart.idOf (right30Cache.ops right30Crossing right30Layout) :=
  extension_of_port_checks op _ _ _ _ right30Ports right30Source right30Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
