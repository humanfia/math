-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left17SourcePart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left17TargetPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left17Cache.ops left17Crossing left17Layout

private theorem left17Port0 : audit (left17Cache.portBook.validAt portCodec (left17Crossing.matchPorts left17Layout)) 0 128 = true := by decide +kernel

private theorem left17Port128 : audit (left17Cache.portBook.validAt portCodec (left17Crossing.matchPorts left17Layout)) 128 124 = true := by decide +kernel

private theorem left17Port0N252 : audit (left17Cache.portBook.validAt portCodec (left17Crossing.matchPorts left17Layout)) 0 252 = true :=
  @audit_join _ 0 128 124 left17Port0 left17Port128

theorem left17Port : ∀ i < left17Cache.portBook.size, (left17Cache.portBook.validAt portCodec (left17Crossing.matchPorts left17Layout)) i = true :=
  fun i hi => audit_at left17Port0N252 (Nat.zero_le i) hi

private theorem left17SourceChunkAt0Count1024 : audit (checkOld op left16Reduced left17Expanded left17Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left17SourcePart0 Parts.left17SourcePart1

private theorem left17Source0N1052 : audit (checkOld op left16Reduced left17Expanded left17Chart) 0 1052 = true :=
  @audit_join _ 0 1024 28 left17SourceChunkAt0Count1024 Parts.left17SourcePart2

private theorem left17Source : ∀ i < left16Reduced.size, (checkOld op left16Reduced left17Expanded left17Chart) i = true :=
  fun i hi => audit_at left17Source0N1052 (Nat.zero_le i) hi

private theorem left17Target0N1012 : audit (CheckedRows.check left17Cache op left17Crossing left16Reduced left17Expanded left17Chart) 0 1012 = true :=
  @audit_join _ 0 512 500 Parts.left17TargetPart0 Parts.left17TargetPart1

private theorem left17TargetChecked : ∀ i < left17Expanded.size, (CheckedRows.check left17Cache op left17Crossing left16Reduced left17Expanded left17Chart) i = true :=
  fun i hi => audit_at left17Target0N1012 (Nat.zero_le i) hi

private theorem left17Target : ∀ i < left17Expanded.size,
    checkNew op left17Crossing left16Reduced left17Expanded left17Chart i = true :=
  fun i hi => (CheckedRows.check_sound left17Cache left17Crossing left17Layout left16Reduced left17Expanded left17Chart i (left17TargetChecked i hi)).1

theorem left17CoveredRows : ∀ i < left17Expanded.size,
    Coverage.fromRow left17Cache.liftBook left16Reduced (left17Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left17Cache left17Crossing left17Layout left16Reduced left17Expanded left17Chart i (left17TargetChecked i hi)).2

theorem left17Ports : (left17Cache.ops left17Crossing left17Layout).ports = (left17Crossing.geometry left16Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left17Port

theorem left17Rows : Extension left17Crossing left16Reduced left17Expanded left17Chart.fromId left17Chart.idOf (left17Cache.ops left17Crossing left17Layout) :=
  extension_of_port_checks op _ _ _ _ left17Ports left17Source left17Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
