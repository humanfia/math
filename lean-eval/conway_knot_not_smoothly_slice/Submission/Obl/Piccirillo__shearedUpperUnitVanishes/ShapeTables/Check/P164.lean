-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P164.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P164

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p164CheckedAt0 : audit (ShapeBank.check p164) 0 16 = true := by decide +kernel

private theorem p164CheckedAt16 : audit (ShapeBank.check p164) 16 16 = true := by decide +kernel

private theorem p164CheckedAt32 : audit (ShapeBank.check p164) 32 13 = true := by decide +kernel

private theorem p164CheckedAt0Size32 : audit (ShapeBank.check p164) 0 32 = true :=
  @audit_join _ 0 16 16 p164CheckedAt0 p164CheckedAt16

private theorem p164CheckedAt0Size45 : audit (ShapeBank.check p164) 0 45 = true :=
  @audit_join _ 0 32 13 p164CheckedAt0Size32 p164CheckedAt32

theorem p164Checked : ShapeBank.Valid p164 45 :=
  fun i hi => audit_at p164CheckedAt0Size45 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables
