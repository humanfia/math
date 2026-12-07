-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right25SourcePart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right25TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right25TargetPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right25Cache.ops right25Crossing right25Layout

private theorem right25Port0 : audit (right25Cache.portBook.validAt portCodec (right25Crossing.matchPorts right25Layout)) 0 128 = true := by decide +kernel

private theorem right25Port128 : audit (right25Cache.portBook.validAt portCodec (right25Crossing.matchPorts right25Layout)) 128 128 = true := by decide +kernel

private theorem right25Port256 : audit (right25Cache.portBook.validAt portCodec (right25Crossing.matchPorts right25Layout)) 256 8 = true := by decide +kernel

private theorem right25Port0N256 : audit (right25Cache.portBook.validAt portCodec (right25Crossing.matchPorts right25Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 right25Port0 right25Port128

private theorem right25Port0N264 : audit (right25Cache.portBook.validAt portCodec (right25Crossing.matchPorts right25Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 right25Port0N256 right25Port256

theorem right25Port : ∀ i < right25Cache.portBook.size, (right25Cache.portBook.validAt portCodec (right25Crossing.matchPorts right25Layout)) i = true :=
  fun i hi => audit_at right25Port0N264 (Nat.zero_le i) hi

private theorem right25SourceChunkAt0Count1024 : audit (checkOld op right24Reduced right25Expanded right25Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right25SourcePart0 Parts.right25SourcePart1

private theorem right25Source0N1486 : audit (checkOld op right24Reduced right25Expanded right25Chart) 0 1486 = true :=
  @audit_join _ 0 1024 462 right25SourceChunkAt0Count1024 Parts.right25SourcePart2

private theorem right25Source : ∀ i < right24Reduced.size, (checkOld op right24Reduced right25Expanded right25Chart) i = true :=
  fun i hi => audit_at right25Source0N1486 (Nat.zero_le i) hi

private theorem right25TargetChunkAt0Count1024 : audit (CheckedRows.check right25Cache op right25Crossing right24Reduced right25Expanded right25Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.right25TargetPart0 Parts.right25TargetPart1

private theorem right25TargetChunkAt1024Count1024 : audit (CheckedRows.check right25Cache op right25Crossing right24Reduced right25Expanded right25Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.right25TargetPart2 Parts.right25TargetPart3

private theorem right25TargetChunkAt0Count2048 : audit (CheckedRows.check right25Cache op right25Crossing right24Reduced right25Expanded right25Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right25TargetChunkAt0Count1024 right25TargetChunkAt1024Count1024

private theorem right25Target0N2100 : audit (CheckedRows.check right25Cache op right25Crossing right24Reduced right25Expanded right25Chart) 0 2100 = true :=
  @audit_join _ 0 2048 52 right25TargetChunkAt0Count2048 Parts.right25TargetPart4

private theorem right25TargetChecked : ∀ i < right25Expanded.size, (CheckedRows.check right25Cache op right25Crossing right24Reduced right25Expanded right25Chart) i = true :=
  fun i hi => audit_at right25Target0N2100 (Nat.zero_le i) hi

private theorem right25Target : ∀ i < right25Expanded.size,
    checkNew op right25Crossing right24Reduced right25Expanded right25Chart i = true :=
  fun i hi => (CheckedRows.check_sound right25Cache right25Crossing right25Layout right24Reduced right25Expanded right25Chart i (right25TargetChecked i hi)).1

theorem right25CoveredRows : ∀ i < right25Expanded.size,
    Coverage.fromRow right25Cache.liftBook right24Reduced (right25Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right25Cache right25Crossing right25Layout right24Reduced right25Expanded right25Chart i (right25TargetChecked i hi)).2

theorem right25Ports : (right25Cache.ops right25Crossing right25Layout).ports = (right25Crossing.geometry right24Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right25Port

theorem right25Rows : Extension right25Crossing right24Reduced right25Expanded right25Chart.fromId right25Chart.idOf (right25Cache.ops right25Crossing right25Layout) :=
  extension_of_port_checks op _ _ _ _ right25Ports right25Source right25Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
