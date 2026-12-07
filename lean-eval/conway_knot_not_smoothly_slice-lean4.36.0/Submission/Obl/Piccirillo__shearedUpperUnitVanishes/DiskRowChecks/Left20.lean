-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left20SourcePart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left20TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left20Cache.ops left20Crossing left20Layout

private theorem left20Port0 : audit (left20Cache.portBook.validAt portCodec (left20Crossing.matchPorts left20Layout)) 0 128 = true := by decide +kernel

private theorem left20Port128 : audit (left20Cache.portBook.validAt portCodec (left20Crossing.matchPorts left20Layout)) 128 128 = true := by decide +kernel

private theorem left20Port256 : audit (left20Cache.portBook.validAt portCodec (left20Crossing.matchPorts left20Layout)) 256 6 = true := by decide +kernel

private theorem left20Port0N256 : audit (left20Cache.portBook.validAt portCodec (left20Crossing.matchPorts left20Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left20Port0 left20Port128

private theorem left20Port0N262 : audit (left20Cache.portBook.validAt portCodec (left20Crossing.matchPorts left20Layout)) 0 262 = true :=
  @audit_join _ 0 256 6 left20Port0N256 left20Port256

theorem left20Port : ∀ i < left20Cache.portBook.size, (left20Cache.portBook.validAt portCodec (left20Crossing.matchPorts left20Layout)) i = true :=
  fun i hi => audit_at left20Port0N262 (Nat.zero_le i) hi

private theorem left20SourceChunkAt0Count1024 : audit (checkOld op left19Reduced left20Expanded left20Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left20SourcePart0 Parts.left20SourcePart1

private theorem left20Source0N1312 : audit (checkOld op left19Reduced left20Expanded left20Chart) 0 1312 = true :=
  @audit_join _ 0 1024 288 left20SourceChunkAt0Count1024 Parts.left20SourcePart2

private theorem left20Source : ∀ i < left19Reduced.size, (checkOld op left19Reduced left20Expanded left20Chart) i = true :=
  fun i hi => audit_at left20Source0N1312 (Nat.zero_le i) hi

private theorem left20TargetChunkAt0Count1024 : audit (CheckedRows.check left20Cache op left20Crossing left19Reduced left20Expanded left20Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left20TargetPart0 Parts.left20TargetPart1

private theorem left20TargetChunkAt1024Count836 : audit (CheckedRows.check left20Cache op left20Crossing left19Reduced left20Expanded left20Chart) 1024 836 = true :=
  @audit_join _ 1024 512 324 Parts.left20TargetPart2 Parts.left20TargetPart3

private theorem left20Target0N1860 : audit (CheckedRows.check left20Cache op left20Crossing left19Reduced left20Expanded left20Chart) 0 1860 = true :=
  @audit_join _ 0 1024 836 left20TargetChunkAt0Count1024 left20TargetChunkAt1024Count836

private theorem left20TargetChecked : ∀ i < left20Expanded.size, (CheckedRows.check left20Cache op left20Crossing left19Reduced left20Expanded left20Chart) i = true :=
  fun i hi => audit_at left20Target0N1860 (Nat.zero_le i) hi

private theorem left20Target : ∀ i < left20Expanded.size,
    checkNew op left20Crossing left19Reduced left20Expanded left20Chart i = true :=
  fun i hi => (CheckedRows.check_sound left20Cache left20Crossing left20Layout left19Reduced left20Expanded left20Chart i (left20TargetChecked i hi)).1

theorem left20CoveredRows : ∀ i < left20Expanded.size,
    Coverage.fromRow left20Cache.liftBook left19Reduced (left20Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left20Cache left20Crossing left20Layout left19Reduced left20Expanded left20Chart i (left20TargetChecked i hi)).2

theorem left20Ports : (left20Cache.ops left20Crossing left20Layout).ports = (left20Crossing.geometry left19Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left20Port

theorem left20Rows : Extension left20Crossing left19Reduced left20Expanded left20Chart.fromId left20Chart.idOf (left20Cache.ops left20Crossing left20Layout) :=
  extension_of_port_checks op _ _ _ _ left20Ports left20Source left20Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
