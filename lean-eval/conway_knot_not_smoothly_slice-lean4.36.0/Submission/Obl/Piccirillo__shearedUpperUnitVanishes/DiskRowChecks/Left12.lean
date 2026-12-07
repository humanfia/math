-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left12Cache.ops left12Crossing left12Layout

private theorem left12Port0 : audit (left12Cache.portBook.validAt portCodec (left12Crossing.matchPorts left12Layout)) 0 82 = true := by decide +kernel

theorem left12Port : ∀ i < left12Cache.portBook.size, (left12Cache.portBook.validAt portCodec (left12Crossing.matchPorts left12Layout)) i = true :=
  fun i hi => audit_at left12Port0 (Nat.zero_le i) hi

private theorem left12Source0 : audit (checkOld op left11Reduced left12Expanded left12Chart) 0 240 = true := by decide +kernel

private theorem left12Source : ∀ i < left11Reduced.size, (checkOld op left11Reduced left12Expanded left12Chart) i = true :=
  fun i hi => audit_at left12Source0 (Nat.zero_le i) hi

private theorem left12Target0 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 0 64 = true := by decide +kernel

private theorem left12Target64 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 64 64 = true := by decide +kernel

private theorem left12Target128 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 128 64 = true := by decide +kernel

private theorem left12Target192 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 192 32 = true := by decide +kernel

private theorem left12Target0N128 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left12Target0 left12Target64

private theorem left12Target128N96 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 128 96 = true :=
  @audit_join _ 128 64 32 left12Target128 left12Target192

private theorem left12Target0N224 : audit (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) 0 224 = true :=
  @audit_join _ 0 128 96 left12Target0N128 left12Target128N96

private theorem left12TargetChecked : ∀ i < left12Expanded.size, (CheckedRows.check left12Cache op left12Crossing left11Reduced left12Expanded left12Chart) i = true :=
  fun i hi => audit_at left12Target0N224 (Nat.zero_le i) hi

private theorem left12Target : ∀ i < left12Expanded.size,
    checkNew op left12Crossing left11Reduced left12Expanded left12Chart i = true :=
  fun i hi => (CheckedRows.check_sound left12Cache left12Crossing left12Layout left11Reduced left12Expanded left12Chart i (left12TargetChecked i hi)).1

theorem left12CoveredRows : ∀ i < left12Expanded.size,
    Coverage.fromRow left12Cache.liftBook left11Reduced (left12Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left12Cache left12Crossing left12Layout left11Reduced left12Expanded left12Chart i (left12TargetChecked i hi)).2

theorem left12Ports : (left12Cache.ops left12Crossing left12Layout).ports = (left12Crossing.geometry left11Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left12Port

theorem left12Rows : Extension left12Crossing left11Reduced left12Expanded left12Chart.fromId left12Chart.idOf (left12Cache.ops left12Crossing left12Layout) :=
  extension_of_port_checks op _ _ _ _ left12Ports left12Source left12Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
