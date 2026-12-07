-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left22SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left22TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left22TargetPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left22Cache.ops left22Crossing left22Layout

private theorem left22Port0 : audit (left22Cache.portBook.validAt portCodec (left22Crossing.matchPorts left22Layout)) 0 128 = true := by decide +kernel

private theorem left22Port128 : audit (left22Cache.portBook.validAt portCodec (left22Crossing.matchPorts left22Layout)) 128 128 = true := by decide +kernel

private theorem left22Port256 : audit (left22Cache.portBook.validAt portCodec (left22Crossing.matchPorts left22Layout)) 256 8 = true := by decide +kernel

private theorem left22Port0N256 : audit (left22Cache.portBook.validAt portCodec (left22Crossing.matchPorts left22Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left22Port0 left22Port128

private theorem left22Port0N264 : audit (left22Cache.portBook.validAt portCodec (left22Crossing.matchPorts left22Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left22Port0N256 left22Port256

theorem left22Port : ∀ i < left22Cache.portBook.size, (left22Cache.portBook.validAt portCodec (left22Crossing.matchPorts left22Layout)) i = true :=
  fun i hi => audit_at left22Port0N264 (Nat.zero_le i) hi

private theorem left22SourceChunkAt0Count1024 : audit (checkOld op left21Reduced left22Expanded left22Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left22SourcePart0 Parts.left22SourcePart1

private theorem left22SourceChunkAt1024Count652 : audit (checkOld op left21Reduced left22Expanded left22Chart) 1024 652 = true :=
  @audit_join _ 1024 512 140 Parts.left22SourcePart2 Parts.left22SourcePart3

private theorem left22Source0N1676 : audit (checkOld op left21Reduced left22Expanded left22Chart) 0 1676 = true :=
  @audit_join _ 0 1024 652 left22SourceChunkAt0Count1024 left22SourceChunkAt1024Count652

private theorem left22Source : ∀ i < left21Reduced.size, (checkOld op left21Reduced left22Expanded left22Chart) i = true :=
  fun i hi => audit_at left22Source0N1676 (Nat.zero_le i) hi

private theorem left22TargetChunkAt0Count1024 : audit (CheckedRows.check left22Cache op left22Crossing left21Reduced left22Expanded left22Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left22TargetPart0 Parts.left22TargetPart1

private theorem left22TargetChunkAt1024Count1024 : audit (CheckedRows.check left22Cache op left22Crossing left21Reduced left22Expanded left22Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left22TargetPart2 Parts.left22TargetPart3

private theorem left22TargetChunkAt0Count2048 : audit (CheckedRows.check left22Cache op left22Crossing left21Reduced left22Expanded left22Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left22TargetChunkAt0Count1024 left22TargetChunkAt1024Count1024

private theorem left22Target0N2174 : audit (CheckedRows.check left22Cache op left22Crossing left21Reduced left22Expanded left22Chart) 0 2174 = true :=
  @audit_join _ 0 2048 126 left22TargetChunkAt0Count2048 Parts.left22TargetPart4

private theorem left22TargetChecked : ∀ i < left22Expanded.size, (CheckedRows.check left22Cache op left22Crossing left21Reduced left22Expanded left22Chart) i = true :=
  fun i hi => audit_at left22Target0N2174 (Nat.zero_le i) hi

private theorem left22Target : ∀ i < left22Expanded.size,
    checkNew op left22Crossing left21Reduced left22Expanded left22Chart i = true :=
  fun i hi => (CheckedRows.check_sound left22Cache left22Crossing left22Layout left21Reduced left22Expanded left22Chart i (left22TargetChecked i hi)).1

theorem left22CoveredRows : ∀ i < left22Expanded.size,
    Coverage.fromRow left22Cache.liftBook left21Reduced (left22Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left22Cache left22Crossing left22Layout left21Reduced left22Expanded left22Chart i (left22TargetChecked i hi)).2

theorem left22Ports : (left22Cache.ops left22Crossing left22Layout).ports = (left22Crossing.geometry left21Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left22Port

theorem left22Rows : Extension left22Crossing left21Reduced left22Expanded left22Chart.fromId left22Chart.idOf (left22Cache.ops left22Crossing left22Layout) :=
  extension_of_port_checks op _ _ _ _ left22Ports left22Source left22Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
