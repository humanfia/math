-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right22SourcePart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right22TargetPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right22Cache.ops right22Crossing right22Layout

private theorem right22Port0 : audit (right22Cache.portBook.validAt portCodec (right22Crossing.matchPorts right22Layout)) 0 128 = true := by decide +kernel

private theorem right22Port128 : audit (right22Cache.portBook.validAt portCodec (right22Crossing.matchPorts right22Layout)) 128 96 = true := by decide +kernel

private theorem right22Port0N224 : audit (right22Cache.portBook.validAt portCodec (right22Crossing.matchPorts right22Layout)) 0 224 = true :=
  @audit_join _ 0 128 96 right22Port0 right22Port128

theorem right22Port : ∀ i < right22Cache.portBook.size, (right22Cache.portBook.validAt portCodec (right22Crossing.matchPorts right22Layout)) i = true :=
  fun i hi => audit_at right22Port0N224 (Nat.zero_le i) hi

private theorem right22Source0N766 : audit (checkOld op right21Reduced right22Expanded right22Chart) 0 766 = true :=
  @audit_join _ 0 512 254 Parts.right22SourcePart0 Parts.right22SourcePart1

private theorem right22Source : ∀ i < right21Reduced.size, (checkOld op right21Reduced right22Expanded right22Chart) i = true :=
  fun i hi => audit_at right22Source0N766 (Nat.zero_le i) hi

private theorem right22TargetChunkAt0Count1024 : audit (CheckedRows.check right22Cache op right22Crossing right21Reduced right22Expanded right22Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right22TargetPart0 Parts.right22TargetPart1

private theorem right22Target0N1184 : audit (CheckedRows.check right22Cache op right22Crossing right21Reduced right22Expanded right22Chart) 0 1184 = true :=
  @audit_join _ 0 1024 160 right22TargetChunkAt0Count1024 Parts.right22TargetPart2

private theorem right22TargetChecked : ∀ i < right22Expanded.size, (CheckedRows.check right22Cache op right22Crossing right21Reduced right22Expanded right22Chart) i = true :=
  fun i hi => audit_at right22Target0N1184 (Nat.zero_le i) hi

private theorem right22Target : ∀ i < right22Expanded.size,
    checkNew op right22Crossing right21Reduced right22Expanded right22Chart i = true :=
  fun i hi => (CheckedRows.check_sound right22Cache right22Crossing right22Layout right21Reduced right22Expanded right22Chart i (right22TargetChecked i hi)).1

theorem right22CoveredRows : ∀ i < right22Expanded.size,
    Coverage.fromRow right22Cache.liftBook right21Reduced (right22Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right22Cache right22Crossing right22Layout right21Reduced right22Expanded right22Chart i (right22TargetChecked i hi)).2

theorem right22Ports : (right22Cache.ops right22Crossing right22Layout).ports = (right22Crossing.geometry right21Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right22Port

theorem right22Rows : Extension right22Crossing right21Reduced right22Expanded right22Chart.fromId right22Chart.idOf (right22Cache.ops right22Crossing right22Layout) :=
  extension_of_port_checks op _ _ _ _ right22Ports right22Source right22Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
