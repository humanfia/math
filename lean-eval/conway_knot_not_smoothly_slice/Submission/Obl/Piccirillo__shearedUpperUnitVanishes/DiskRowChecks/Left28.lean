-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left28SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left28SourcePart4To5
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left28TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left28TargetPart4To6
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left28Cache.ops left28Crossing left28Layout

private theorem left28Port0 : audit (left28Cache.portBook.validAt portCodec (left28Crossing.matchPorts left28Layout)) 0 128 = true := by decide +kernel

private theorem left28Port128 : audit (left28Cache.portBook.validAt portCodec (left28Crossing.matchPorts left28Layout)) 128 128 = true := by decide +kernel

private theorem left28Port256 : audit (left28Cache.portBook.validAt portCodec (left28Crossing.matchPorts left28Layout)) 256 8 = true := by decide +kernel

private theorem left28Port0N256 : audit (left28Cache.portBook.validAt portCodec (left28Crossing.matchPorts left28Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left28Port0 left28Port128

private theorem left28Port0N264 : audit (left28Cache.portBook.validAt portCodec (left28Crossing.matchPorts left28Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left28Port0N256 left28Port256

theorem left28Port : ∀ i < left28Cache.portBook.size, (left28Cache.portBook.validAt portCodec (left28Crossing.matchPorts left28Layout)) i = true :=
  fun i hi => audit_at left28Port0N264 (Nat.zero_le i) hi

private theorem left28SourceChunkAt0Count1024 : audit (checkOld op left27Reduced left28Expanded left28Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left28SourcePart0 Parts.left28SourcePart1

private theorem left28SourceChunkAt1024Count1024 : audit (checkOld op left27Reduced left28Expanded left28Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left28SourcePart2 Parts.left28SourcePart3

private theorem left28SourceChunkAt2048Count1008 : audit (checkOld op left27Reduced left28Expanded left28Chart) 2048 1008 = true :=
  @audit_join _ 2048 512 496 Parts.left28SourcePart4 Parts.left28SourcePart5

private theorem left28SourceChunkAt0Count2048 : audit (checkOld op left27Reduced left28Expanded left28Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left28SourceChunkAt0Count1024 left28SourceChunkAt1024Count1024

private theorem left28Source0N3056 : audit (checkOld op left27Reduced left28Expanded left28Chart) 0 3056 = true :=
  @audit_join _ 0 2048 1008 left28SourceChunkAt0Count2048 left28SourceChunkAt2048Count1008

private theorem left28Source : ∀ i < left27Reduced.size, (checkOld op left27Reduced left28Expanded left28Chart) i = true :=
  fun i hi => audit_at left28Source0N3056 (Nat.zero_le i) hi

private theorem left28TargetChunkAt0Count1024 : audit (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left28TargetPart0 Parts.left28TargetPart1

private theorem left28TargetChunkAt1024Count1024 : audit (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left28TargetPart2 Parts.left28TargetPart3

private theorem left28TargetChunkAt2048Count1024 : audit (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) 2048 1024 = true :=
  @audit_join _ 2048 512 512 Parts.left28TargetPart4 Parts.left28TargetPart5

private theorem left28TargetChunkAt0Count2048 : audit (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left28TargetChunkAt0Count1024 left28TargetChunkAt1024Count1024

private theorem left28TargetChunkAt2048Count1136 : audit (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) 2048 1136 = true :=
  @audit_join _ 2048 1024 112 left28TargetChunkAt2048Count1024 Parts.left28TargetPart6

private theorem left28Target0N3184 : audit (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) 0 3184 = true :=
  @audit_join _ 0 2048 1136 left28TargetChunkAt0Count2048 left28TargetChunkAt2048Count1136

private theorem left28TargetChecked : ∀ i < left28Expanded.size, (CheckedRows.check left28Cache op left28Crossing left27Reduced left28Expanded left28Chart) i = true :=
  fun i hi => audit_at left28Target0N3184 (Nat.zero_le i) hi

private theorem left28Target : ∀ i < left28Expanded.size,
    checkNew op left28Crossing left27Reduced left28Expanded left28Chart i = true :=
  fun i hi => (CheckedRows.check_sound left28Cache left28Crossing left28Layout left27Reduced left28Expanded left28Chart i (left28TargetChecked i hi)).1

theorem left28CoveredRows : ∀ i < left28Expanded.size,
    Coverage.fromRow left28Cache.liftBook left27Reduced (left28Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left28Cache left28Crossing left28Layout left27Reduced left28Expanded left28Chart i (left28TargetChecked i hi)).2

theorem left28Ports : (left28Cache.ops left28Crossing left28Layout).ports = (left28Crossing.geometry left27Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left28Port

theorem left28Rows : Extension left28Crossing left27Reduced left28Expanded left28Chart.fromId left28Chart.idOf (left28Cache.ops left28Crossing left28Layout) :=
  extension_of_port_checks op _ _ _ _ left28Ports left28Source left28Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
