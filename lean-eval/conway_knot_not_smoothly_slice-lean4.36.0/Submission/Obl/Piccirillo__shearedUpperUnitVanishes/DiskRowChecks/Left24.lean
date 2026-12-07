-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left24SourcePart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left24SourcePart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left24TargetPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Left24TargetPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left24Cache.ops left24Crossing left24Layout

private theorem left24Port0 : audit (left24Cache.portBook.validAt portCodec (left24Crossing.matchPorts left24Layout)) 0 128 = true := by decide +kernel

private theorem left24Port128 : audit (left24Cache.portBook.validAt portCodec (left24Crossing.matchPorts left24Layout)) 128 128 = true := by decide +kernel

private theorem left24Port256 : audit (left24Cache.portBook.validAt portCodec (left24Crossing.matchPorts left24Layout)) 256 8 = true := by decide +kernel

private theorem left24Port0N256 : audit (left24Cache.portBook.validAt portCodec (left24Crossing.matchPorts left24Layout)) 0 256 = true :=
  @audit_join _ 0 128 128 left24Port0 left24Port128

private theorem left24Port0N264 : audit (left24Cache.portBook.validAt portCodec (left24Crossing.matchPorts left24Layout)) 0 264 = true :=
  @audit_join _ 0 256 8 left24Port0N256 left24Port256

theorem left24Port : ∀ i < left24Cache.portBook.size, (left24Cache.portBook.validAt portCodec (left24Crossing.matchPorts left24Layout)) i = true :=
  fun i hi => audit_at left24Port0N264 (Nat.zero_le i) hi

private theorem left24SourceChunkAt0Count1024 : audit (checkOld op left23Reduced left24Expanded left24Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left24SourcePart0 Parts.left24SourcePart1

private theorem left24SourceChunkAt1024Count1024 : audit (checkOld op left23Reduced left24Expanded left24Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left24SourcePart2 Parts.left24SourcePart3

private theorem left24SourceChunkAt0Count2048 : audit (checkOld op left23Reduced left24Expanded left24Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left24SourceChunkAt0Count1024 left24SourceChunkAt1024Count1024

private theorem left24Source0N2126 : audit (checkOld op left23Reduced left24Expanded left24Chart) 0 2126 = true :=
  @audit_join _ 0 2048 78 left24SourceChunkAt0Count2048 Parts.left24SourcePart4

private theorem left24Source : ∀ i < left23Reduced.size, (checkOld op left23Reduced left24Expanded left24Chart) i = true :=
  fun i hi => audit_at left24Source0N2126 (Nat.zero_le i) hi

private theorem left24TargetChunkAt0Count1024 : audit (CheckedRows.check left24Cache op left24Crossing left23Reduced left24Expanded left24Chart) 0 1024 = true :=
  @audit_join _ 0 512 512 Parts.left24TargetPart0 Parts.left24TargetPart1

private theorem left24TargetChunkAt1024Count1024 : audit (CheckedRows.check left24Cache op left24Crossing left23Reduced left24Expanded left24Chart) 1024 1024 = true :=
  @audit_join _ 1024 512 512 Parts.left24TargetPart2 Parts.left24TargetPart3

private theorem left24TargetChunkAt0Count2048 : audit (CheckedRows.check left24Cache op left24Crossing left23Reduced left24Expanded left24Chart) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left24TargetChunkAt0Count1024 left24TargetChunkAt1024Count1024

private theorem left24Target0N2254 : audit (CheckedRows.check left24Cache op left24Crossing left23Reduced left24Expanded left24Chart) 0 2254 = true :=
  @audit_join _ 0 2048 206 left24TargetChunkAt0Count2048 Parts.left24TargetPart4

private theorem left24TargetChecked : ∀ i < left24Expanded.size, (CheckedRows.check left24Cache op left24Crossing left23Reduced left24Expanded left24Chart) i = true :=
  fun i hi => audit_at left24Target0N2254 (Nat.zero_le i) hi

private theorem left24Target : ∀ i < left24Expanded.size,
    checkNew op left24Crossing left23Reduced left24Expanded left24Chart i = true :=
  fun i hi => (CheckedRows.check_sound left24Cache left24Crossing left24Layout left23Reduced left24Expanded left24Chart i (left24TargetChecked i hi)).1

theorem left24CoveredRows : ∀ i < left24Expanded.size,
    Coverage.fromRow left24Cache.liftBook left23Reduced (left24Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left24Cache left24Crossing left24Layout left23Reduced left24Expanded left24Chart i (left24TargetChecked i hi)).2

theorem left24Ports : (left24Cache.ops left24Crossing left24Layout).ports = (left24Crossing.geometry left23Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left24Port

theorem left24Rows : Extension left24Crossing left23Reduced left24Expanded left24Chart.fromId left24Chart.idOf (left24Cache.ops left24Crossing left24Layout) :=
  extension_of_port_checks op _ _ _ _ left24Ports left24Source left24Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
