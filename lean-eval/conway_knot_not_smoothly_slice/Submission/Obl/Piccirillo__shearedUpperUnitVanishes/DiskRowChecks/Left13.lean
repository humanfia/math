-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRowChecks/Left13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12

/- Ported from this LOT tree, o134/x0351 at d024779, DiskRowChecks/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private abbrev op := left13Cache.ops left13Crossing left13Layout

private theorem left13Port0 : audit (left13Cache.portBook.validAt portCodec (left13Crossing.matchPorts left13Layout)) 0 128 = true := by decide +kernel

private theorem left13Port128 : audit (left13Cache.portBook.validAt portCodec (left13Crossing.matchPorts left13Layout)) 128 36 = true := by decide +kernel

private theorem left13Port0N164 : audit (left13Cache.portBook.validAt portCodec (left13Crossing.matchPorts left13Layout)) 0 164 = true :=
  @audit_join _ 0 128 36 left13Port0 left13Port128

theorem left13Port : ∀ i < left13Cache.portBook.size, (left13Cache.portBook.validAt portCodec (left13Crossing.matchPorts left13Layout)) i = true :=
  fun i hi => audit_at left13Port0N164 (Nat.zero_le i) hi

private theorem left13Source0 : audit (checkOld op left12Reduced left13Expanded left13Chart) 0 224 = true := by decide +kernel

private theorem left13Source : ∀ i < left12Reduced.size, (checkOld op left12Reduced left13Expanded left13Chart) i = true :=
  fun i hi => audit_at left13Source0 (Nat.zero_le i) hi

private theorem left13Target0 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 0 64 = true := by decide +kernel

private theorem left13Target64 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 64 64 = true := by decide +kernel

private theorem left13Target128 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 128 64 = true := by decide +kernel

private theorem left13Target192 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 192 64 = true := by decide +kernel

private theorem left13Target256 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 256 64 = true := by decide +kernel

private theorem left13Target320 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 320 64 = true := by decide +kernel

private theorem left13Target384 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 384 64 = true := by decide +kernel

private theorem left13Target448 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 448 34 = true := by decide +kernel

private theorem left13Target0N128 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left13Target0 left13Target64

private theorem left13Target128N128 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 128 128 = true :=
  @audit_join _ 128 64 64 left13Target128 left13Target192

private theorem left13Target256N128 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 256 128 = true :=
  @audit_join _ 256 64 64 left13Target256 left13Target320

private theorem left13Target384N98 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 384 98 = true :=
  @audit_join _ 384 64 34 left13Target384 left13Target448

private theorem left13Target0N256 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 0 256 = true :=
  @audit_join _ 0 128 128 left13Target0N128 left13Target128N128

private theorem left13Target256N226 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 256 226 = true :=
  @audit_join _ 256 128 98 left13Target256N128 left13Target384N98

private theorem left13Target0N482 : audit (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) 0 482 = true :=
  @audit_join _ 0 256 226 left13Target0N256 left13Target256N226

private theorem left13TargetChecked : ∀ i < left13Expanded.size, (CheckedRows.check left13Cache op left13Crossing left12Reduced left13Expanded left13Chart) i = true :=
  fun i hi => audit_at left13Target0N482 (Nat.zero_le i) hi

private theorem left13Target : ∀ i < left13Expanded.size,
    checkNew op left13Crossing left12Reduced left13Expanded left13Chart i = true :=
  fun i hi => (CheckedRows.check_sound left13Cache left13Crossing left13Layout left12Reduced left13Expanded left13Chart i (left13TargetChecked i hi)).1

theorem left13CoveredRows : ∀ i < left13Expanded.size,
    Coverage.fromRow left13Cache.liftBook left12Reduced (left13Chart.fromId i) = true :=
  fun i hi => (CheckedRows.check_sound left13Cache left13Crossing left13Layout left12Reduced left13Expanded left13Chart i (left13TargetChecked i hi)).2

theorem left13Ports : (left13Cache.ops left13Crossing left13Layout).ports = (left13Crossing.geometry left12Reduced).ports :=
  Lookups.ports_eq _ _ _ _ (by decide +kernel) left13Port

theorem left13Rows : Extension left13Crossing left12Reduced left13Expanded left13Chart.fromId left13Chart.idOf (left13Cache.ops left13Crossing left13Layout) :=
  extension_of_port_checks op _ _ _ _ left13Ports left13Source left13Target (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
