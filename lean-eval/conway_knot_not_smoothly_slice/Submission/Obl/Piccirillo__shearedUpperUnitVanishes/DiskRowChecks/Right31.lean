-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right31SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right31SourcePart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right31SourcePart8To10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right31TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right31TargetPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right31TargetPart8To10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right31Cache.ops right31Crossing right31Layout

private theorem right31Port0 : audit (right31Cache.portBook.validAt portCodec (right31Crossing.matchPorts right31Layout)) 0 128 = true := by decide +kernel

private theorem right31Port128 : audit (right31Cache.portBook.validAt portCodec (right31Crossing.matchPorts right31Layout)) 128 128 = true := by decide +kernel

private theorem right31Port256 : audit (right31Cache.portBook.validAt portCodec (right31Crossing.matchPorts right31Layout)) 256 8 = true := by decide +kernel

private theorem right31Port0N256 : audit (right31Cache.portBook.validAt portCodec (right31Crossing.matchPorts right31Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right31Port0 right31Port128

private theorem right31Port0N264 : audit (right31Cache.portBook.validAt portCodec (right31Crossing.matchPorts right31Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right31Port0N256 right31Port256

theorem right31Port : ∀ i < right31Cache.portBook.size, (right31Cache.portBook.validAt portCodec (right31Crossing.matchPorts right31Layout)) i = true :=
  fun i hi => audit_at right31Port0N264 (Nat.zero_le i) hi

private theorem right31SourceChunkAt0Count1024 : audit (checkOld op right30Reduced right31Expanded right31Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right31SourcePart0 Parts.right31SourcePart1

private theorem right31SourceChunkAt1024Count1024 : audit (checkOld op right30Reduced right31Expanded right31Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right31SourcePart2 Parts.right31SourcePart3

private theorem right31SourceChunkAt2048Count1024 : audit (checkOld op right30Reduced right31Expanded right31Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right31SourcePart4 Parts.right31SourcePart5

private theorem right31SourceChunkAt3072Count1024 : audit (checkOld op right30Reduced right31Expanded right31Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.right31SourcePart6 Parts.right31SourcePart7

private theorem right31SourceChunkAt4096Count1024 : audit (checkOld op right30Reduced right31Expanded right31Chart) 4096 1024 = true :=
  @audit_join _ 4096 512 512 Parts.right31SourcePart8 Parts.right31SourcePart9

private theorem right31SourceChunkAt0Count2048 : audit (checkOld op right30Reduced right31Expanded right31Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right31SourceChunkAt0Count1024 right31SourceChunkAt1024Count1024

private theorem right31SourceChunkAt2048Count2048 : audit (checkOld op right30Reduced right31Expanded right31Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 right31SourceChunkAt2048Count1024 right31SourceChunkAt3072Count1024

private theorem right31SourceChunkAt4096Count1056 : audit (checkOld op right30Reduced right31Expanded right31Chart) 4096 1056 = true :=
  @audit_join _ 4096 1024 32 right31SourceChunkAt4096Count1024 Parts.right31SourcePart10

private theorem right31SourceChunkAt0Count4096 : audit (checkOld op right30Reduced right31Expanded right31Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 right31SourceChunkAt0Count2048 right31SourceChunkAt2048Count2048

private theorem right31Source0N5152 : audit (checkOld op right30Reduced right31Expanded right31Chart) 0 5152 = true :=
  @audit_join _ 0 4096 1056 right31SourceChunkAt0Count4096 right31SourceChunkAt4096Count1056

private theorem right31Source : ∀ i < right30Reduced.size, (checkOld op right30Reduced right31Expanded right31Chart) i = true :=
  fun i hi => audit_at right31Source0N5152 (Nat.zero_le i) hi

private theorem right31TargetChunkAt0Count1024 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right31TargetPart0 Parts.right31TargetPart1

private theorem right31TargetChunkAt1024Count1024 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right31TargetPart2 Parts.right31TargetPart3

private theorem right31TargetChunkAt2048Count1024 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.right31TargetPart4 Parts.right31TargetPart5

private theorem right31TargetChunkAt3072Count1024 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 3072 1024 = true :=
  @audit_join _ 3072 512 512 Parts.right31TargetPart6 Parts.right31TargetPart7

private theorem right31TargetChunkAt4096Count1024 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 4096 1024 = true :=
  @audit_join _ 4096 512 512 Parts.right31TargetPart8 Parts.right31TargetPart9

private theorem right31TargetChunkAt0Count2048 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right31TargetChunkAt0Count1024 right31TargetChunkAt1024Count1024

private theorem right31TargetChunkAt2048Count2048 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 right31TargetChunkAt2048Count1024 right31TargetChunkAt3072Count1024

private theorem right31TargetChunkAt4096Count1482 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 4096 1482 = true :=
  @audit_join _ 4096 1024 458 right31TargetChunkAt4096Count1024 Parts.right31TargetPart10

private theorem right31TargetChunkAt0Count4096 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 0 4096 = true :=
  @audit_join _ 0 2048 2048 right31TargetChunkAt0Count2048 right31TargetChunkAt2048Count2048

private theorem right31Target0N5578 : audit (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) 0 5578 = true :=
  @audit_join _ 0 4096 1482 right31TargetChunkAt0Count4096 right31TargetChunkAt4096Count1482

private theorem right31TargetChecked : ∀ i < right31Expanded.size, (CheckedRows.check right31Cache op right31Crossing right30Reduced right31Expanded right31Chart) i = true :=
  fun i hi => audit_at right31Target0N5578 (Nat.zero_le i) hi

private theorem right31Target : ∀ i < right31Expanded.size,
    checkNew op right31Crossing right30Reduced right31Expanded right31Chart i = true :=
  fun i hi => (CheckedRows.check_sound right31Cache right31Crossing right31Layout right30Reduced right31Expanded right31Chart i (right31TargetChecked i hi)).1

theorem right31CoveredRows : ∀ i < right31Expanded.size,
    Coverage.fromRow right31Cache.liftBook right30Reduced (right31Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right31Cache right31Crossing right31Layout right30Reduced right31Expanded right31Chart i (right31TargetChecked i hi)).2

theorem right31Ports : (right31Cache.ops right31Crossing right31Layout).ports = (right31Crossing.geometry right30Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right31Port

theorem right31Rows : Extension right31Crossing right30Reduced right31Expanded right31Chart.fromId right31Chart.idOf (right31Cache.ops right31Crossing right31Layout) :=
  extension_of_port_checks op _ _ _ _ right31Ports right31Source right31Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
