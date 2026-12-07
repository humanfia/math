-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RowChecks.Right21TargetPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right21Cache.ops right21Crossing right21Layout

private theorem right21Port0 : audit (right21Cache.portBook.validAt portCodec (right21Crossing.matchPorts right21Layout)) 0 128 = true := by decide +kernel

private theorem right21Port128 : audit (right21Cache.portBook.validAt portCodec (right21Crossing.matchPorts right21Layout)) 128 40 = true := by decide +kernel

private theorem right21Port0N168 : audit (right21Cache.portBook.validAt portCodec (right21Crossing.matchPorts right21Layout)) 0 168 = true :=
  @audit_join _ 0 128 40 right21Port0 right21Port128

theorem right21Port : ∀ i < right21Cache.portBook.size, (right21Cache.portBook.validAt portCodec (right21Crossing.matchPorts right21Layout)) i = true :=
  fun i hi => audit_at right21Port0N168 (Nat.zero_le i) hi

private theorem right21Source0 : audit (checkOld op right20Reduced right21Expanded right21Chart) 0 256 = true := by decide +kernel

private theorem right21Source256 : audit (checkOld op right20Reduced right21Expanded right21Chart) 256 96 = true := by decide +kernel

private theorem right21Source0N352 : audit (checkOld op right20Reduced right21Expanded right21Chart) 0 352 = true :=
  @audit_join _ 0 256 96 right21Source0 right21Source256

private theorem right21Source : ∀ i < right20Reduced.size, (checkOld op right20Reduced right21Expanded right21Chart) i = true :=
  fun i hi => audit_at right21Source0N352 (Nat.zero_le i) hi

private theorem right21Target0N766 : audit (CheckedRows.check right21Cache op right21Crossing right20Reduced right21Expanded right21Chart) 0 766 = true :=
  @audit_join _ 0 512 254 Parts.right21TargetPart0 Parts.right21TargetPart1

private theorem right21TargetChecked : ∀ i < right21Expanded.size, (CheckedRows.check right21Cache op right21Crossing right20Reduced right21Expanded right21Chart) i = true :=
  fun i hi => audit_at right21Target0N766 (Nat.zero_le i) hi

private theorem right21Target : ∀ i < right21Expanded.size,
    checkNew op right21Crossing right20Reduced right21Expanded right21Chart i = true :=
  fun i hi => (CheckedRows.check_sound right21Cache right21Crossing right21Layout right20Reduced right21Expanded right21Chart i (right21TargetChecked i hi)).1

theorem right21CoveredRows : ∀ i < right21Expanded.size,
    Coverage.fromRow right21Cache.liftBook right20Reduced (right21Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right21Cache right21Crossing right21Layout right20Reduced right21Expanded right21Chart i (right21TargetChecked i hi)).2

theorem right21Ports : (right21Cache.ops right21Crossing right21Layout).ports = (right21Crossing.geometry right20Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right21Port

theorem right21Rows : Extension right21Crossing right20Reduced right21Expanded right21Chart.fromId right21Chart.idOf (right21Cache.ops right21Crossing right21Layout) :=
  extension_of_port_checks op _ _ _ _ right21Ports right21Source right21Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
