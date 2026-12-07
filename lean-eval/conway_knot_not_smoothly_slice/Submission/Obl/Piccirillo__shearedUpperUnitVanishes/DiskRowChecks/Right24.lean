-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right24SourcePart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right24TargetPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right24Cache.ops right24Crossing right24Layout

private theorem right24Port0 : audit (right24Cache.portBook.validAt portCodec (right24Crossing.matchPorts right24Layout)) 0 128 = true := by decide +kernel

private theorem right24Port128 : audit (right24Cache.portBook.validAt portCodec (right24Crossing.matchPorts right24Layout)) 128 128 = true := by decide +kernel

private theorem right24Port256 : audit (right24Cache.portBook.validAt portCodec (right24Crossing.matchPorts right24Layout)) 256 6 = true := by decide +kernel

private theorem right24Port0N256 : audit (right24Cache.portBook.validAt portCodec (right24Crossing.matchPorts right24Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right24Port0 right24Port128

private theorem right24Port0N262 : audit (right24Cache.portBook.validAt portCodec (right24Crossing.matchPorts right24Layout)) 0 262 = true :=
  @audit_join _ 0 256 6 right24Port0N256 right24Port256

theorem right24Port : ∀ i < right24Cache.portBook.size, (right24Cache.portBook.validAt portCodec (right24Crossing.matchPorts right24Layout)) i = true :=
  fun i hi => audit_at right24Port0N262 (Nat.zero_le i) hi

private theorem right24SourceChunkAt0Count1024 : audit (checkOld op right23Reduced right24Expanded right24Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right24SourcePart0 Parts.right24SourcePart1

private theorem right24Source0N1362 : audit (checkOld op right23Reduced right24Expanded right24Chart) 0 1362 = true :=
  @audit_join _ 0 1024 338 right24SourceChunkAt0Count1024 Parts.right24SourcePart2

private theorem right24Source : ∀ i < right23Reduced.size, (checkOld op right23Reduced right24Expanded right24Chart) i = true :=
  fun i hi => audit_at right24Source0N1362 (Nat.zero_le i) hi

private theorem right24TargetChunkAt0Count1024 : audit (CheckedRows.check right24Cache op right24Crossing right23Reduced right24Expanded right24Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right24TargetPart0 Parts.right24TargetPart1

private theorem right24Target0N1486 : audit (CheckedRows.check right24Cache op right24Crossing right23Reduced right24Expanded right24Chart) 0 1486 = true :=
  @audit_join _ 0 1024 462 right24TargetChunkAt0Count1024 Parts.right24TargetPart2

private theorem right24TargetChecked : ∀ i < right24Expanded.size, (CheckedRows.check right24Cache op right24Crossing right23Reduced right24Expanded right24Chart) i = true :=
  fun i hi => audit_at right24Target0N1486 (Nat.zero_le i) hi

private theorem right24Target : ∀ i < right24Expanded.size,
    checkNew op right24Crossing right23Reduced right24Expanded right24Chart i = true :=
  fun i hi => (CheckedRows.check_sound right24Cache right24Crossing right24Layout right23Reduced right24Expanded right24Chart i (right24TargetChecked i hi)).1

theorem right24CoveredRows : ∀ i < right24Expanded.size,
    Coverage.fromRow right24Cache.liftBook right23Reduced (right24Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right24Cache right24Crossing right24Layout right23Reduced right24Expanded right24Chart i (right24TargetChecked i hi)).2

theorem right24Ports : (right24Cache.ops right24Crossing right24Layout).ports = (right24Crossing.geometry right23Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right24Port

theorem right24Rows : Extension right24Crossing right23Reduced right24Expanded right24Chart.fromId right24Chart.idOf (right24Cache.ops right24Crossing right24Layout) :=
  extension_of_port_checks op _ _ _ _ right24Ports right24Source right24Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
