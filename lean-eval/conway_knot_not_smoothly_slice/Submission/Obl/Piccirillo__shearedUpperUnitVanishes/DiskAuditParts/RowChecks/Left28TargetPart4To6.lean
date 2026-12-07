-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left28TargetPart4To6.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left28TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28TargetPart4At2048 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2048 64 = true := by decide +kernel

private theorem left28TargetPart4At2112 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2112 64 = true := by decide +kernel

private theorem left28TargetPart4At2176 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2176 64 = true := by decide +kernel

private theorem left28TargetPart4At2240 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2240 64 = true := by decide +kernel

private theorem left28TargetPart4At2304 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2304 64 = true := by decide +kernel

private theorem left28TargetPart4At2368 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2368 64 = true := by decide +kernel

private theorem left28TargetPart4At2432 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2432 64 = true := by decide +kernel

private theorem left28TargetPart4At2496 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2496 64 = true := by decide +kernel

private theorem left28TargetPart4At2048Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2048 128 = true :=
  @audit_join _ 2048 64 64 left28TargetPart4At2048 left28TargetPart4At2112

private theorem left28TargetPart4At2176Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2176 128 = true :=
  @audit_join _ 2176 64 64 left28TargetPart4At2176 left28TargetPart4At2240

private theorem left28TargetPart4At2304Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2304 128 = true :=
  @audit_join _ 2304 64 64 left28TargetPart4At2304 left28TargetPart4At2368

private theorem left28TargetPart4At2432Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2432 128 = true :=
  @audit_join _ 2432 64 64 left28TargetPart4At2432 left28TargetPart4At2496

private theorem left28TargetPart4At2048Count256 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2048 256 = true :=
  @audit_join _ 2048 128 128 left28TargetPart4At2048Count128 left28TargetPart4At2176Count128

private theorem left28TargetPart4At2304Count256 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2304 256 = true :=
  @audit_join _ 2304 128 128 left28TargetPart4At2304Count128 left28TargetPart4At2432Count128

theorem left28TargetPart4 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left28TargetPart4At2048Count256 left28TargetPart4At2304Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left28TargetPart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28TargetPart5At2560 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2560 64 = true := by decide +kernel

private theorem left28TargetPart5At2624 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2624 64 = true := by decide +kernel

private theorem left28TargetPart5At2688 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2688 64 = true := by decide +kernel

private theorem left28TargetPart5At2752 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2752 64 = true := by decide +kernel

private theorem left28TargetPart5At2816 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2816 64 = true := by decide +kernel

private theorem left28TargetPart5At2880 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2880 64 = true := by decide +kernel

private theorem left28TargetPart5At2944 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2944 64 = true := by decide +kernel

private theorem left28TargetPart5At3008 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 3008 64 = true := by decide +kernel

private theorem left28TargetPart5At2560Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2560 128 = true :=
  @audit_join _ 2560 64 64 left28TargetPart5At2560 left28TargetPart5At2624

private theorem left28TargetPart5At2688Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2688 128 = true :=
  @audit_join _ 2688 64 64 left28TargetPart5At2688 left28TargetPart5At2752

private theorem left28TargetPart5At2816Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2816 128 = true :=
  @audit_join _ 2816 64 64 left28TargetPart5At2816 left28TargetPart5At2880

private theorem left28TargetPart5At2944Count128 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2944 128 = true :=
  @audit_join _ 2944 64 64 left28TargetPart5At2944 left28TargetPart5At3008

private theorem left28TargetPart5At2560Count256 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2560 256 = true :=
  @audit_join _ 2560 128 128 left28TargetPart5At2560Count128 left28TargetPart5At2688Count128

private theorem left28TargetPart5At2816Count256 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2816 256 = true :=
  @audit_join _ 2816 128 128 left28TargetPart5At2816Count128 left28TargetPart5At2944Count128

theorem left28TargetPart5 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 left28TargetPart5At2560Count256 left28TargetPart5At2816Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left28TargetPart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28TargetPart6At3072 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 3072 64 = true := by decide +kernel

private theorem left28TargetPart6At3136 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 3136 48 = true := by decide +kernel

theorem left28TargetPart6 : audit (CheckedRows.check left28Cache (left28Cache.ops left28Crossing left28Layout) left28Crossing left27Reduced left28Expanded left28Chart) 3072 112 = true :=
  @audit_join _ 3072 64 48 left28TargetPart6At3072 left28TargetPart6At3136

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
