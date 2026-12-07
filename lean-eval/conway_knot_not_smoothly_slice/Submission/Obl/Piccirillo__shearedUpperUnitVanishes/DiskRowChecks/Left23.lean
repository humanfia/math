-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left23SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left23SourcePart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left23TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left23TargetPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left23Cache.ops left23Crossing left23Layout

private theorem left23Port0 : audit (left23Cache.portBook.validAt portCodec (left23Crossing.matchPorts left23Layout)) 0 128 = true := by decide +kernel

private theorem left23Port128 : audit (left23Cache.portBook.validAt portCodec (left23Crossing.matchPorts left23Layout)) 128 128 = true := by decide +kernel

private theorem left23Port256 : audit (left23Cache.portBook.validAt portCodec (left23Crossing.matchPorts left23Layout)) 256 8 = true := by decide +kernel

private theorem left23Port0N256 : audit (left23Cache.portBook.validAt portCodec (left23Crossing.matchPorts left23Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left23Port0 left23Port128

private theorem left23Port0N264 : audit (left23Cache.portBook.validAt portCodec (left23Crossing.matchPorts left23Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left23Port0N256 left23Port256

theorem left23Port : ∀ i < left23Cache.portBook.size, (left23Cache.portBook.validAt portCodec (left23Crossing.matchPorts left23Layout)) i = true :=
  fun i hi => audit_at left23Port0N264 (Nat.zero_le i) hi

private theorem left23SourceChunkAt0Count1024 : audit (checkOld op left22Reduced left23Expanded left23Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left23SourcePart0 Parts.left23SourcePart1

private theorem left23SourceChunkAt1024Count1024 : audit (checkOld op left22Reduced left23Expanded left23Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left23SourcePart2 Parts.left23SourcePart3

private theorem left23SourceChunkAt0Count2048 : audit (checkOld op left22Reduced left23Expanded left23Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left23SourceChunkAt0Count1024 left23SourceChunkAt1024Count1024

private theorem left23Source0N2174 : audit (checkOld op left22Reduced left23Expanded left23Chart) 0 2174 = true :=
  @audit_join _ 0 2048 126 left23SourceChunkAt0Count2048 Parts.left23SourcePart4

private theorem left23Source : ∀ i < left22Reduced.size, (checkOld op left22Reduced left23Expanded left23Chart) i = true :=
  fun i hi => audit_at left23Source0N2174 (Nat.zero_le i) hi

private theorem left23TargetChunkAt0Count1024 : audit (CheckedRows.check left23Cache op left23Crossing left22Reduced left23Expanded left23Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left23TargetPart0 Parts.left23TargetPart1

private theorem left23TargetChunkAt1024Count1024 : audit (CheckedRows.check left23Cache op left23Crossing left22Reduced left23Expanded left23Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left23TargetPart2 Parts.left23TargetPart3

private theorem left23TargetChunkAt0Count2048 : audit (CheckedRows.check left23Cache op left23Crossing left22Reduced left23Expanded left23Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left23TargetChunkAt0Count1024 left23TargetChunkAt1024Count1024

private theorem left23Target0N2126 : audit (CheckedRows.check left23Cache op left23Crossing left22Reduced left23Expanded left23Chart) 0 2126 = true :=
  @audit_join _ 0 2048 78 left23TargetChunkAt0Count2048 Parts.left23TargetPart4

private theorem left23TargetChecked : ∀ i < left23Expanded.size, (CheckedRows.check left23Cache op left23Crossing left22Reduced left23Expanded left23Chart) i = true :=
  fun i hi => audit_at left23Target0N2126 (Nat.zero_le i) hi

private theorem left23Target : ∀ i < left23Expanded.size,
    checkNew op left23Crossing left22Reduced left23Expanded left23Chart i = true :=
  fun i hi => (CheckedRows.check_sound left23Cache left23Crossing left23Layout left22Reduced left23Expanded left23Chart i (left23TargetChecked i hi)).1

theorem left23CoveredRows : ∀ i < left23Expanded.size,
    Coverage.fromRow left23Cache.liftBook left22Reduced (left23Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left23Cache left23Crossing left23Layout left22Reduced left23Expanded left23Chart i (left23TargetChecked i hi)).2

theorem left23Ports : (left23Cache.ops left23Crossing left23Layout).ports = (left23Crossing.geometry left22Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left23Port

theorem left23Rows : Extension left23Crossing left22Reduced left23Expanded left23Chart.fromId left23Chart.idOf (left23Cache.ops left23Crossing left23Layout) :=
  extension_of_port_checks op _ _ _ _ left23Ports left23Source left23Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
