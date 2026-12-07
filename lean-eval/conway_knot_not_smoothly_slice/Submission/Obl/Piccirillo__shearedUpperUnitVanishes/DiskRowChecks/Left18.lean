-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left18SourcePart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left18TargetPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left18Cache.ops left18Crossing left18Layout

private theorem left18Port0 : audit (left18Cache.portBook.validAt portCodec (left18Crossing.matchPorts left18Layout)) 0 128 = true := by decide +kernel

private theorem left18Port128 : audit (left18Cache.portBook.validAt portCodec (left18Crossing.matchPorts left18Layout)) 128 124 = true := by decide +kernel

private theorem left18Port0N252 : audit (left18Cache.portBook.validAt portCodec (left18Crossing.matchPorts left18Layout)) 0 252 = true :=
  @audit_join _ 0 128 124 left18Port0 left18Port128

theorem left18Port : ∀ i < left18Cache.portBook.size, (left18Cache.portBook.validAt portCodec (left18Crossing.matchPorts left18Layout)) i = true :=
  fun i hi => audit_at left18Port0N252 (Nat.zero_le i) hi

private theorem left18Source0N1012 : audit (checkOld op left17Reduced left18Expanded left18Chart) 0 1012 = true :=
  @audit_join _ 0 512 500 Parts.left18SourcePart0 Parts.left18SourcePart1

private theorem left18Source : ∀ i < left17Reduced.size, (checkOld op left17Reduced left18Expanded left18Chart) i = true :=
  fun i hi => audit_at left18Source0N1012 (Nat.zero_le i) hi

private theorem left18TargetChunkAt0Count1024 : audit (CheckedRows.check left18Cache op left18Crossing left17Reduced left18Expanded left18Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left18TargetPart0 Parts.left18TargetPart1

private theorem left18Target0N1106 : audit (CheckedRows.check left18Cache op left18Crossing left17Reduced left18Expanded left18Chart) 0 1106 = true :=
  @audit_join _ 0 1024 82 left18TargetChunkAt0Count1024 Parts.left18TargetPart2

private theorem left18TargetChecked : ∀ i < left18Expanded.size, (CheckedRows.check left18Cache op left18Crossing left17Reduced left18Expanded left18Chart) i = true :=
  fun i hi => audit_at left18Target0N1106 (Nat.zero_le i) hi

private theorem left18Target : ∀ i < left18Expanded.size,
    checkNew op left18Crossing left17Reduced left18Expanded left18Chart i = true :=
  fun i hi => (CheckedRows.check_sound left18Cache left18Crossing left18Layout left17Reduced left18Expanded left18Chart i (left18TargetChecked i hi)).1

theorem left18CoveredRows : ∀ i < left18Expanded.size,
    Coverage.fromRow left18Cache.liftBook left17Reduced (left18Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left18Cache left18Crossing left18Layout left17Reduced left18Expanded left18Chart i (left18TargetChecked i hi)).2

theorem left18Ports : (left18Cache.ops left18Crossing left18Layout).ports = (left18Crossing.geometry left17Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left18Port

theorem left18Rows : Extension left18Crossing left17Reduced left18Expanded left18Chart.fromId left18Chart.idOf (left18Cache.ops left18Crossing left18Layout) :=
  extension_of_port_checks op _ _ _ _ left18Ports left18Source left18Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
