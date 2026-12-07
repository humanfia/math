-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left21SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left21TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left21Cache.ops left21Crossing left21Layout

private theorem left21Port0 : audit (left21Cache.portBook.validAt portCodec (left21Crossing.matchPorts left21Layout)) 0 128 = true := by decide +kernel

private theorem left21Port128 : audit (left21Cache.portBook.validAt portCodec (left21Crossing.matchPorts left21Layout)) 128 128 = true := by decide +kernel

private theorem left21Port256 : audit (left21Cache.portBook.validAt portCodec (left21Crossing.matchPorts left21Layout)) 256 6 = true := by decide +kernel

private theorem left21Port0N256 : audit (left21Cache.portBook.validAt portCodec (left21Crossing.matchPorts left21Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left21Port0 left21Port128

private theorem left21Port0N262 : audit (left21Cache.portBook.validAt portCodec (left21Crossing.matchPorts left21Layout)) 0 262 = true :=
  @audit_join _ 0 256 6 left21Port0N256 left21Port256

theorem left21Port : ∀ i < left21Cache.portBook.size, (left21Cache.portBook.validAt portCodec (left21Crossing.matchPorts left21Layout)) i = true :=
  fun i hi => audit_at left21Port0N262 (Nat.zero_le i) hi

private theorem left21SourceChunkAt0Count1024 : audit (checkOld op left20Reduced left21Expanded left21Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left21SourcePart0 Parts.left21SourcePart1

private theorem left21SourceChunkAt1024Count836 : audit (checkOld op left20Reduced left21Expanded left21Chart) 1024 836 = true :=
  @audit_join _ 1024 512 324 Parts.left21SourcePart2 Parts.left21SourcePart3

private theorem left21Source0N1860 : audit (checkOld op left20Reduced left21Expanded left21Chart) 0 1860 = true :=
  @audit_join _ 0 1024 836 left21SourceChunkAt0Count1024 left21SourceChunkAt1024Count836

private theorem left21Source : ∀ i < left20Reduced.size, (checkOld op left20Reduced left21Expanded left21Chart) i = true :=
  fun i hi => audit_at left21Source0N1860 (Nat.zero_le i) hi

private theorem left21TargetChunkAt0Count1024 : audit (CheckedRows.check left21Cache op left21Crossing left20Reduced left21Expanded left21Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left21TargetPart0 Parts.left21TargetPart1

private theorem left21TargetChunkAt1024Count652 : audit (CheckedRows.check left21Cache op left21Crossing left20Reduced left21Expanded left21Chart) 1024 652 = true :=
  @audit_join _ 1024 512 140 Parts.left21TargetPart2 Parts.left21TargetPart3

private theorem left21Target0N1676 : audit (CheckedRows.check left21Cache op left21Crossing left20Reduced left21Expanded left21Chart) 0 1676 = true :=
  @audit_join _ 0 1024 652 left21TargetChunkAt0Count1024 left21TargetChunkAt1024Count652

private theorem left21TargetChecked : ∀ i < left21Expanded.size, (CheckedRows.check left21Cache op left21Crossing left20Reduced left21Expanded left21Chart) i = true :=
  fun i hi => audit_at left21Target0N1676 (Nat.zero_le i) hi

private theorem left21Target : ∀ i < left21Expanded.size,
    checkNew op left21Crossing left20Reduced left21Expanded left21Chart i = true :=
  fun i hi => (CheckedRows.check_sound left21Cache left21Crossing left21Layout left20Reduced left21Expanded left21Chart i (left21TargetChecked i hi)).1

theorem left21CoveredRows : ∀ i < left21Expanded.size,
    Coverage.fromRow left21Cache.liftBook left20Reduced (left21Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left21Cache left21Crossing left21Layout left20Reduced left21Expanded left21Chart i (left21TargetChecked i hi)).2

theorem left21Ports : (left21Cache.ops left21Crossing left21Layout).ports = (left21Crossing.geometry left20Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left21Port

theorem left21Rows : Extension left21Crossing left20Reduced left21Expanded left21Chart.fromId left21Chart.idOf (left21Cache.ops left21Crossing left21Layout) :=
  extension_of_port_checks op _ _ _ _ left21Ports left21Source left21Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
