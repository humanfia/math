-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P088To091.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P088To091

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p088CheckedAt0 : audit (ShapeBank.check p088) 0 16 = true := by decide +kernel

private theorem p088CheckedAt16 : audit (ShapeBank.check p088) 16 16 = true := by decide +kernel

private theorem p088CheckedAt32 : audit (ShapeBank.check p088) 32 16 = true := by decide +kernel

private theorem p088CheckedAt48 : audit (ShapeBank.check p088) 48 16 = true := by decide +kernel

private theorem p088CheckedAt64 : audit (ShapeBank.check p088) 64 16 = true := by decide +kernel

private theorem p088CheckedAt80 : audit (ShapeBank.check p088) 80 16 = true := by decide +kernel

private theorem p088CheckedAt96 : audit (ShapeBank.check p088) 96 16 = true := by decide +kernel

private theorem p088CheckedAt112 : audit (ShapeBank.check p088) 112 16 = true := by decide +kernel

private theorem p088CheckedAt128 : audit (ShapeBank.check p088) 128 16 = true := by decide +kernel

private theorem p088CheckedAt144 : audit (ShapeBank.check p088) 144 16 = true := by decide +kernel

private theorem p088CheckedAt160 : audit (ShapeBank.check p088) 160 16 = true := by decide +kernel

private theorem p088CheckedAt176 : audit (ShapeBank.check p088) 176 16 = true := by decide +kernel

private theorem p088CheckedAt192 : audit (ShapeBank.check p088) 192 16 = true := by decide +kernel

private theorem p088CheckedAt208 : audit (ShapeBank.check p088) 208 16 = true := by decide +kernel

private theorem p088CheckedAt224 : audit (ShapeBank.check p088) 224 16 = true := by decide +kernel

private theorem p088CheckedAt240 : audit (ShapeBank.check p088) 240 16 = true := by decide +kernel

private theorem p088CheckedAt0Size32 : audit (ShapeBank.check p088) 0 32 = true :=
  @audit_join _ 0 16 16 p088CheckedAt0 p088CheckedAt16

private theorem p088CheckedAt32Size32 : audit (ShapeBank.check p088) 32 32 = true :=
  @audit_join _ 32 16 16 p088CheckedAt32 p088CheckedAt48

private theorem p088CheckedAt64Size32 : audit (ShapeBank.check p088) 64 32 = true :=
  @audit_join _ 64 16 16 p088CheckedAt64 p088CheckedAt80

private theorem p088CheckedAt96Size32 : audit (ShapeBank.check p088) 96 32 = true :=
  @audit_join _ 96 16 16 p088CheckedAt96 p088CheckedAt112

private theorem p088CheckedAt128Size32 : audit (ShapeBank.check p088) 128 32 = true :=
  @audit_join _ 128 16 16 p088CheckedAt128 p088CheckedAt144

private theorem p088CheckedAt160Size32 : audit (ShapeBank.check p088) 160 32 = true :=
  @audit_join _ 160 16 16 p088CheckedAt160 p088CheckedAt176

private theorem p088CheckedAt192Size32 : audit (ShapeBank.check p088) 192 32 = true :=
  @audit_join _ 192 16 16 p088CheckedAt192 p088CheckedAt208

private theorem p088CheckedAt224Size32 : audit (ShapeBank.check p088) 224 32 = true :=
  @audit_join _ 224 16 16 p088CheckedAt224 p088CheckedAt240

private theorem p088CheckedAt0Size64 : audit (ShapeBank.check p088) 0 64 = true :=
  @audit_join _ 0 32 32 p088CheckedAt0Size32 p088CheckedAt32Size32

private theorem p088CheckedAt64Size64 : audit (ShapeBank.check p088) 64 64 = true :=
  @audit_join _ 64 32 32 p088CheckedAt64Size32 p088CheckedAt96Size32

private theorem p088CheckedAt128Size64 : audit (ShapeBank.check p088) 128 64 = true :=
  @audit_join _ 128 32 32 p088CheckedAt128Size32 p088CheckedAt160Size32

private theorem p088CheckedAt192Size64 : audit (ShapeBank.check p088) 192 64 = true :=
  @audit_join _ 192 32 32 p088CheckedAt192Size32 p088CheckedAt224Size32

private theorem p088CheckedAt0Size128 : audit (ShapeBank.check p088) 0 128 = true :=
  @audit_join _ 0 64 64 p088CheckedAt0Size64 p088CheckedAt64Size64

private theorem p088CheckedAt128Size128 : audit (ShapeBank.check p088) 128 128 = true :=
  @audit_join _ 128 64 64 p088CheckedAt128Size64 p088CheckedAt192Size64

private theorem p088CheckedAt0Size256 : audit (ShapeBank.check p088) 0 256 = true :=
  @audit_join _ 0 128 128 p088CheckedAt0Size128 p088CheckedAt128Size128

theorem p088Checked : ShapeBank.Valid p088 256 :=
  fun i hi => audit_at p088CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p089CheckedAt0 : audit (ShapeBank.check p089) 0 16 = true := by decide +kernel

private theorem p089CheckedAt16 : audit (ShapeBank.check p089) 16 16 = true := by decide +kernel

private theorem p089CheckedAt32 : audit (ShapeBank.check p089) 32 16 = true := by decide +kernel

private theorem p089CheckedAt48 : audit (ShapeBank.check p089) 48 16 = true := by decide +kernel

private theorem p089CheckedAt64 : audit (ShapeBank.check p089) 64 16 = true := by decide +kernel

private theorem p089CheckedAt80 : audit (ShapeBank.check p089) 80 16 = true := by decide +kernel

private theorem p089CheckedAt96 : audit (ShapeBank.check p089) 96 16 = true := by decide +kernel

private theorem p089CheckedAt112 : audit (ShapeBank.check p089) 112 16 = true := by decide +kernel

private theorem p089CheckedAt128 : audit (ShapeBank.check p089) 128 16 = true := by decide +kernel

private theorem p089CheckedAt144 : audit (ShapeBank.check p089) 144 16 = true := by decide +kernel

private theorem p089CheckedAt160 : audit (ShapeBank.check p089) 160 16 = true := by decide +kernel

private theorem p089CheckedAt176 : audit (ShapeBank.check p089) 176 16 = true := by decide +kernel

private theorem p089CheckedAt192 : audit (ShapeBank.check p089) 192 16 = true := by decide +kernel

private theorem p089CheckedAt208 : audit (ShapeBank.check p089) 208 16 = true := by decide +kernel

private theorem p089CheckedAt224 : audit (ShapeBank.check p089) 224 16 = true := by decide +kernel

private theorem p089CheckedAt240 : audit (ShapeBank.check p089) 240 16 = true := by decide +kernel

private theorem p089CheckedAt0Size32 : audit (ShapeBank.check p089) 0 32 = true :=
  @audit_join _ 0 16 16 p089CheckedAt0 p089CheckedAt16

private theorem p089CheckedAt32Size32 : audit (ShapeBank.check p089) 32 32 = true :=
  @audit_join _ 32 16 16 p089CheckedAt32 p089CheckedAt48

private theorem p089CheckedAt64Size32 : audit (ShapeBank.check p089) 64 32 = true :=
  @audit_join _ 64 16 16 p089CheckedAt64 p089CheckedAt80

private theorem p089CheckedAt96Size32 : audit (ShapeBank.check p089) 96 32 = true :=
  @audit_join _ 96 16 16 p089CheckedAt96 p089CheckedAt112

private theorem p089CheckedAt128Size32 : audit (ShapeBank.check p089) 128 32 = true :=
  @audit_join _ 128 16 16 p089CheckedAt128 p089CheckedAt144

private theorem p089CheckedAt160Size32 : audit (ShapeBank.check p089) 160 32 = true :=
  @audit_join _ 160 16 16 p089CheckedAt160 p089CheckedAt176

private theorem p089CheckedAt192Size32 : audit (ShapeBank.check p089) 192 32 = true :=
  @audit_join _ 192 16 16 p089CheckedAt192 p089CheckedAt208

private theorem p089CheckedAt224Size32 : audit (ShapeBank.check p089) 224 32 = true :=
  @audit_join _ 224 16 16 p089CheckedAt224 p089CheckedAt240

private theorem p089CheckedAt0Size64 : audit (ShapeBank.check p089) 0 64 = true :=
  @audit_join _ 0 32 32 p089CheckedAt0Size32 p089CheckedAt32Size32

private theorem p089CheckedAt64Size64 : audit (ShapeBank.check p089) 64 64 = true :=
  @audit_join _ 64 32 32 p089CheckedAt64Size32 p089CheckedAt96Size32

private theorem p089CheckedAt128Size64 : audit (ShapeBank.check p089) 128 64 = true :=
  @audit_join _ 128 32 32 p089CheckedAt128Size32 p089CheckedAt160Size32

private theorem p089CheckedAt192Size64 : audit (ShapeBank.check p089) 192 64 = true :=
  @audit_join _ 192 32 32 p089CheckedAt192Size32 p089CheckedAt224Size32

private theorem p089CheckedAt0Size128 : audit (ShapeBank.check p089) 0 128 = true :=
  @audit_join _ 0 64 64 p089CheckedAt0Size64 p089CheckedAt64Size64

private theorem p089CheckedAt128Size128 : audit (ShapeBank.check p089) 128 128 = true :=
  @audit_join _ 128 64 64 p089CheckedAt128Size64 p089CheckedAt192Size64

private theorem p089CheckedAt0Size256 : audit (ShapeBank.check p089) 0 256 = true :=
  @audit_join _ 0 128 128 p089CheckedAt0Size128 p089CheckedAt128Size128

theorem p089Checked : ShapeBank.Valid p089 256 :=
  fun i hi => audit_at p089CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p090CheckedAt0 : audit (ShapeBank.check p090) 0 16 = true := by decide +kernel

private theorem p090CheckedAt16 : audit (ShapeBank.check p090) 16 16 = true := by decide +kernel

private theorem p090CheckedAt32 : audit (ShapeBank.check p090) 32 16 = true := by decide +kernel

private theorem p090CheckedAt48 : audit (ShapeBank.check p090) 48 16 = true := by decide +kernel

private theorem p090CheckedAt64 : audit (ShapeBank.check p090) 64 16 = true := by decide +kernel

private theorem p090CheckedAt80 : audit (ShapeBank.check p090) 80 16 = true := by decide +kernel

private theorem p090CheckedAt96 : audit (ShapeBank.check p090) 96 16 = true := by decide +kernel

private theorem p090CheckedAt112 : audit (ShapeBank.check p090) 112 16 = true := by decide +kernel

private theorem p090CheckedAt128 : audit (ShapeBank.check p090) 128 16 = true := by decide +kernel

private theorem p090CheckedAt144 : audit (ShapeBank.check p090) 144 16 = true := by decide +kernel

private theorem p090CheckedAt160 : audit (ShapeBank.check p090) 160 16 = true := by decide +kernel

private theorem p090CheckedAt176 : audit (ShapeBank.check p090) 176 16 = true := by decide +kernel

private theorem p090CheckedAt192 : audit (ShapeBank.check p090) 192 16 = true := by decide +kernel

private theorem p090CheckedAt208 : audit (ShapeBank.check p090) 208 16 = true := by decide +kernel

private theorem p090CheckedAt224 : audit (ShapeBank.check p090) 224 16 = true := by decide +kernel

private theorem p090CheckedAt240 : audit (ShapeBank.check p090) 240 16 = true := by decide +kernel

private theorem p090CheckedAt0Size32 : audit (ShapeBank.check p090) 0 32 = true :=
  @audit_join _ 0 16 16 p090CheckedAt0 p090CheckedAt16

private theorem p090CheckedAt32Size32 : audit (ShapeBank.check p090) 32 32 = true :=
  @audit_join _ 32 16 16 p090CheckedAt32 p090CheckedAt48

private theorem p090CheckedAt64Size32 : audit (ShapeBank.check p090) 64 32 = true :=
  @audit_join _ 64 16 16 p090CheckedAt64 p090CheckedAt80

private theorem p090CheckedAt96Size32 : audit (ShapeBank.check p090) 96 32 = true :=
  @audit_join _ 96 16 16 p090CheckedAt96 p090CheckedAt112

private theorem p090CheckedAt128Size32 : audit (ShapeBank.check p090) 128 32 = true :=
  @audit_join _ 128 16 16 p090CheckedAt128 p090CheckedAt144

private theorem p090CheckedAt160Size32 : audit (ShapeBank.check p090) 160 32 = true :=
  @audit_join _ 160 16 16 p090CheckedAt160 p090CheckedAt176

private theorem p090CheckedAt192Size32 : audit (ShapeBank.check p090) 192 32 = true :=
  @audit_join _ 192 16 16 p090CheckedAt192 p090CheckedAt208

private theorem p090CheckedAt224Size32 : audit (ShapeBank.check p090) 224 32 = true :=
  @audit_join _ 224 16 16 p090CheckedAt224 p090CheckedAt240

private theorem p090CheckedAt0Size64 : audit (ShapeBank.check p090) 0 64 = true :=
  @audit_join _ 0 32 32 p090CheckedAt0Size32 p090CheckedAt32Size32

private theorem p090CheckedAt64Size64 : audit (ShapeBank.check p090) 64 64 = true :=
  @audit_join _ 64 32 32 p090CheckedAt64Size32 p090CheckedAt96Size32

private theorem p090CheckedAt128Size64 : audit (ShapeBank.check p090) 128 64 = true :=
  @audit_join _ 128 32 32 p090CheckedAt128Size32 p090CheckedAt160Size32

private theorem p090CheckedAt192Size64 : audit (ShapeBank.check p090) 192 64 = true :=
  @audit_join _ 192 32 32 p090CheckedAt192Size32 p090CheckedAt224Size32

private theorem p090CheckedAt0Size128 : audit (ShapeBank.check p090) 0 128 = true :=
  @audit_join _ 0 64 64 p090CheckedAt0Size64 p090CheckedAt64Size64

private theorem p090CheckedAt128Size128 : audit (ShapeBank.check p090) 128 128 = true :=
  @audit_join _ 128 64 64 p090CheckedAt128Size64 p090CheckedAt192Size64

private theorem p090CheckedAt0Size256 : audit (ShapeBank.check p090) 0 256 = true :=
  @audit_join _ 0 128 128 p090CheckedAt0Size128 p090CheckedAt128Size128

theorem p090Checked : ShapeBank.Valid p090 256 :=
  fun i hi => audit_at p090CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p091CheckedAt0 : audit (ShapeBank.check p091) 0 16 = true := by decide +kernel

private theorem p091CheckedAt16 : audit (ShapeBank.check p091) 16 16 = true := by decide +kernel

private theorem p091CheckedAt32 : audit (ShapeBank.check p091) 32 16 = true := by decide +kernel

private theorem p091CheckedAt48 : audit (ShapeBank.check p091) 48 16 = true := by decide +kernel

private theorem p091CheckedAt64 : audit (ShapeBank.check p091) 64 16 = true := by decide +kernel

private theorem p091CheckedAt80 : audit (ShapeBank.check p091) 80 16 = true := by decide +kernel

private theorem p091CheckedAt96 : audit (ShapeBank.check p091) 96 16 = true := by decide +kernel

private theorem p091CheckedAt112 : audit (ShapeBank.check p091) 112 16 = true := by decide +kernel

private theorem p091CheckedAt128 : audit (ShapeBank.check p091) 128 16 = true := by decide +kernel

private theorem p091CheckedAt144 : audit (ShapeBank.check p091) 144 16 = true := by decide +kernel

private theorem p091CheckedAt160 : audit (ShapeBank.check p091) 160 16 = true := by decide +kernel

private theorem p091CheckedAt176 : audit (ShapeBank.check p091) 176 16 = true := by decide +kernel

private theorem p091CheckedAt192 : audit (ShapeBank.check p091) 192 16 = true := by decide +kernel

private theorem p091CheckedAt208 : audit (ShapeBank.check p091) 208 16 = true := by decide +kernel

private theorem p091CheckedAt224 : audit (ShapeBank.check p091) 224 16 = true := by decide +kernel

private theorem p091CheckedAt240 : audit (ShapeBank.check p091) 240 16 = true := by decide +kernel

private theorem p091CheckedAt0Size32 : audit (ShapeBank.check p091) 0 32 = true :=
  @audit_join _ 0 16 16 p091CheckedAt0 p091CheckedAt16

private theorem p091CheckedAt32Size32 : audit (ShapeBank.check p091) 32 32 = true :=
  @audit_join _ 32 16 16 p091CheckedAt32 p091CheckedAt48

private theorem p091CheckedAt64Size32 : audit (ShapeBank.check p091) 64 32 = true :=
  @audit_join _ 64 16 16 p091CheckedAt64 p091CheckedAt80

private theorem p091CheckedAt96Size32 : audit (ShapeBank.check p091) 96 32 = true :=
  @audit_join _ 96 16 16 p091CheckedAt96 p091CheckedAt112

private theorem p091CheckedAt128Size32 : audit (ShapeBank.check p091) 128 32 = true :=
  @audit_join _ 128 16 16 p091CheckedAt128 p091CheckedAt144

private theorem p091CheckedAt160Size32 : audit (ShapeBank.check p091) 160 32 = true :=
  @audit_join _ 160 16 16 p091CheckedAt160 p091CheckedAt176

private theorem p091CheckedAt192Size32 : audit (ShapeBank.check p091) 192 32 = true :=
  @audit_join _ 192 16 16 p091CheckedAt192 p091CheckedAt208

private theorem p091CheckedAt224Size32 : audit (ShapeBank.check p091) 224 32 = true :=
  @audit_join _ 224 16 16 p091CheckedAt224 p091CheckedAt240

private theorem p091CheckedAt0Size64 : audit (ShapeBank.check p091) 0 64 = true :=
  @audit_join _ 0 32 32 p091CheckedAt0Size32 p091CheckedAt32Size32

private theorem p091CheckedAt64Size64 : audit (ShapeBank.check p091) 64 64 = true :=
  @audit_join _ 64 32 32 p091CheckedAt64Size32 p091CheckedAt96Size32

private theorem p091CheckedAt128Size64 : audit (ShapeBank.check p091) 128 64 = true :=
  @audit_join _ 128 32 32 p091CheckedAt128Size32 p091CheckedAt160Size32

private theorem p091CheckedAt192Size64 : audit (ShapeBank.check p091) 192 64 = true :=
  @audit_join _ 192 32 32 p091CheckedAt192Size32 p091CheckedAt224Size32

private theorem p091CheckedAt0Size128 : audit (ShapeBank.check p091) 0 128 = true :=
  @audit_join _ 0 64 64 p091CheckedAt0Size64 p091CheckedAt64Size64

private theorem p091CheckedAt128Size128 : audit (ShapeBank.check p091) 128 128 = true :=
  @audit_join _ 128 64 64 p091CheckedAt128Size64 p091CheckedAt192Size64

private theorem p091CheckedAt0Size256 : audit (ShapeBank.check p091) 0 256 = true :=
  @audit_join _ 0 128 128 p091CheckedAt0Size128 p091CheckedAt128Size128

theorem p091Checked : ShapeBank.Valid p091 256 :=
  fun i hi => audit_at p091CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
