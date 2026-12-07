-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Right12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Right12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := right12Cache.ops right12Crossing right12Layout

private theorem right12Port0 : audit (right12Cache.portBook.validAt portCodec (right12Crossing.matchPorts right12Layout)) 0 56 = true := by decide +kernel

theorem right12Port : ∀ i < right12Cache.portBook.size, (right12Cache.portBook.validAt portCodec (right12Crossing.matchPorts right12Layout)) i = true :=
  fun i hi => audit_at right12Port0 (Nat.zero_le i) hi

private theorem right12Source0 : audit (checkOld op right11Reduced right12Expanded right12Chart) 0 72 = true := by decide +kernel

private theorem right12Source : ∀ i < right11Reduced.size, (checkOld op right11Reduced right12Expanded right12Chart) i = true :=
  fun i hi => audit_at right12Source0 (Nat.zero_le i) hi

private theorem right12Target0 : audit (CheckedRows.check right12Cache op right12Crossing right11Reduced right12Expanded right12Chart) 0 64 = true := by decide +kernel

private theorem right12Target64 : audit (CheckedRows.check right12Cache op right12Crossing right11Reduced right12Expanded right12Chart) 64 64 = true := by decide +kernel

private theorem right12Target128 : audit (CheckedRows.check right12Cache op right12Crossing right11Reduced right12Expanded right12Chart) 128 26 = true := by decide +kernel

private theorem right12Target0N128 : audit (CheckedRows.check right12Cache op right12Crossing right11Reduced right12Expanded right12Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right12Target0 right12Target64

private theorem right12Target0N154 : audit (CheckedRows.check right12Cache op right12Crossing right11Reduced right12Expanded right12Chart) 0 154 = true :=
  @audit_join _ 0 128 26 right12Target0N128 right12Target128

private theorem right12TargetChecked : ∀ i < right12Expanded.size, (CheckedRows.check right12Cache op right12Crossing right11Reduced right12Expanded right12Chart) i = true :=
  fun i hi => audit_at right12Target0N154 (Nat.zero_le i) hi

private theorem right12Target : ∀ i < right12Expanded.size,
    checkNew op right12Crossing right11Reduced right12Expanded right12Chart i = true :=
  fun i hi => (CheckedRows.check_sound right12Cache right12Crossing right12Layout right11Reduced right12Expanded right12Chart i (right12TargetChecked i hi)).1

theorem right12CoveredRows : ∀ i < right12Expanded.size,
    Coverage.fromRow right12Cache.liftBook right11Reduced (right12Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound right12Cache right12Crossing right12Layout right11Reduced right12Expanded right12Chart i (right12TargetChecked i hi)).2

theorem right12Ports : (right12Cache.ops right12Crossing right12Layout).ports = (right12Crossing.geometry right11Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) right12Port

theorem right12Rows : Extension right12Crossing right11Reduced right12Expanded right12Chart.fromId right12Chart.idOf (right12Cache.ops right12Crossing right12Layout) :=
  extension_of_port_checks op _ _ _ _ right12Ports right12Source right12Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
