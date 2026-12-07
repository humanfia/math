-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left19SourcePart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left19TargetPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left19Cache.ops left19Crossing left19Layout

private theorem left19Port0 : audit (left19Cache.portBook.validAt portCodec (left19Crossing.matchPorts left19Layout)) 0 128 = true := by decide +kernel

private theorem left19Port128 : audit (left19Cache.portBook.validAt portCodec (left19Crossing.matchPorts left19Layout)) 128 124 = true := by decide +kernel

private theorem left19Port0N252 : audit (left19Cache.portBook.validAt portCodec (left19Crossing.matchPorts left19Layout)) 0 252 = true :=
  @audit_join _ 0 128 124 left19Port0 left19Port128

theorem left19Port : ∀ i < left19Cache.portBook.size, (left19Cache.portBook.validAt portCodec (left19Crossing.matchPorts left19Layout)) i = true :=
  fun i hi => audit_at left19Port0N252 (Nat.zero_le i) hi

private theorem left19SourceChunkAt0Count1024 : audit (checkOld op left18Reduced left19Expanded left19Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left19SourcePart0 Parts.left19SourcePart1

private theorem left19Source0N1106 : audit (checkOld op left18Reduced left19Expanded left19Chart) 0 1106 = true :=
  @audit_join _ 0 1024 82 left19SourceChunkAt0Count1024 Parts.left19SourcePart2

private theorem left19Source : ∀ i < left18Reduced.size, (checkOld op left18Reduced left19Expanded left19Chart) i = true :=
  fun i hi => audit_at left19Source0N1106 (Nat.zero_le i) hi

private theorem left19TargetChunkAt0Count1024 : audit (CheckedRows.check left19Cache op left19Crossing left18Reduced left19Expanded left19Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left19TargetPart0 Parts.left19TargetPart1

private theorem left19Target0N1312 : audit (CheckedRows.check left19Cache op left19Crossing left18Reduced left19Expanded left19Chart) 0 1312 = true :=
  @audit_join _ 0 1024 288 left19TargetChunkAt0Count1024 Parts.left19TargetPart2

private theorem left19TargetChecked : ∀ i < left19Expanded.size, (CheckedRows.check left19Cache op left19Crossing left18Reduced left19Expanded left19Chart) i = true :=
  fun i hi => audit_at left19Target0N1312 (Nat.zero_le i) hi

private theorem left19Target : ∀ i < left19Expanded.size,
    checkNew op left19Crossing left18Reduced left19Expanded left19Chart i = true :=
  fun i hi => (CheckedRows.check_sound left19Cache left19Crossing left19Layout left18Reduced left19Expanded left19Chart i (left19TargetChecked i hi)).1

theorem left19CoveredRows : ∀ i < left19Expanded.size,
    Coverage.fromRow left19Cache.liftBook left18Reduced (left19Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left19Cache left19Crossing left19Layout left18Reduced left19Expanded left19Chart i (left19TargetChecked i hi)).2

theorem left19Ports : (left19Cache.ops left19Crossing left19Layout).ports = (left19Crossing.geometry left18Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left19Port

theorem left19Rows : Extension left19Crossing left18Reduced left19Expanded left19Chart.fromId left19Chart.idOf (left19Cache.ops left19Crossing left19Layout) :=
  extension_of_port_checks op _ _ _ _ left19Ports left19Source left19Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
