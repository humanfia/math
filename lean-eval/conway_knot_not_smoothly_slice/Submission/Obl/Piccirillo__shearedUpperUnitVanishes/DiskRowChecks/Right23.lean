-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right23SourcePart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right23TargetPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right23Cache.ops right23Crossing right23Layout

private theorem right23Port0 : audit (right23Cache.portBook.validAt portCodec (right23Crossing.matchPorts right23Layout)) 0 128 = true := by decide +kernel

private theorem right23Port128 : audit (right23Cache.portBook.validAt portCodec (right23Crossing.matchPorts right23Layout)) 128 124 = true := by decide +kernel

private theorem right23Port0N252 : audit (right23Cache.portBook.validAt portCodec (right23Crossing.matchPorts right23Layout)) 0 252 = true :=
  @audit_join _ 0 128 124 right23Port0 right23Port128

theorem right23Port : ∀ i < right23Cache.portBook.size, (right23Cache.portBook.validAt portCodec (right23Crossing.matchPorts right23Layout)) i = true :=
  fun i hi => audit_at right23Port0N252 (Nat.zero_le i) hi

private theorem right23SourceChunkAt0Count1024 : audit (checkOld op right22Reduced right23Expanded right23Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right23SourcePart0 Parts.right23SourcePart1

private theorem right23Source0N1184 : audit (checkOld op right22Reduced right23Expanded right23Chart) 0 1184 = true :=
  @audit_join _ 0 1024 160 right23SourceChunkAt0Count1024 Parts.right23SourcePart2

private theorem right23Source : ∀ i < right22Reduced.size, (checkOld op right22Reduced right23Expanded right23Chart) i = true :=
  fun i hi => audit_at right23Source0N1184 (Nat.zero_le i) hi

private theorem right23TargetChunkAt0Count1024 : audit (CheckedRows.check right23Cache op right23Crossing right22Reduced right23Expanded right23Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right23TargetPart0 Parts.right23TargetPart1

private theorem right23Target0N1362 : audit (CheckedRows.check right23Cache op right23Crossing right22Reduced right23Expanded right23Chart) 0 1362 = true :=
  @audit_join _ 0 1024 338 right23TargetChunkAt0Count1024 Parts.right23TargetPart2

private theorem right23TargetChecked : ∀ i < right23Expanded.size, (CheckedRows.check right23Cache op right23Crossing right22Reduced right23Expanded right23Chart) i = true :=
  fun i hi => audit_at right23Target0N1362 (Nat.zero_le i) hi

private theorem right23Target : ∀ i < right23Expanded.size,
    checkNew op right23Crossing right22Reduced right23Expanded right23Chart i = true :=
  fun i hi => (CheckedRows.check_sound right23Cache right23Crossing right23Layout right22Reduced right23Expanded right23Chart i (right23TargetChecked i hi)).1

theorem right23CoveredRows : ∀ i < right23Expanded.size,
    Coverage.fromRow right23Cache.liftBook right22Reduced (right23Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right23Cache right23Crossing right23Layout right22Reduced right23Expanded right23Chart i (right23TargetChecked i hi)).2

theorem right23Ports : (right23Cache.ops right23Crossing right23Layout).ports = (right23Crossing.geometry right22Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right23Port

theorem right23Rows : Extension right23Crossing right22Reduced right23Expanded right23Chart.fromId right23Chart.idOf (right23Cache.ops right23Crossing right23Layout) :=
  extension_of_port_checks op _ _ _ _ right23Ports right23Source right23Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
