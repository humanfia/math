-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P112To115.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P112To115

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p112CheckedAt0 : audit (ShapeBank.check p112) 0 16 = true := by decide +kernel

private theorem p112CheckedAt16 : audit (ShapeBank.check p112) 16 16 = true := by decide +kernel

private theorem p112CheckedAt32 : audit (ShapeBank.check p112) 32 16 = true := by decide +kernel

private theorem p112CheckedAt48 : audit (ShapeBank.check p112) 48 16 = true := by decide +kernel

private theorem p112CheckedAt64 : audit (ShapeBank.check p112) 64 16 = true := by decide +kernel

private theorem p112CheckedAt80 : audit (ShapeBank.check p112) 80 16 = true := by decide +kernel

private theorem p112CheckedAt96 : audit (ShapeBank.check p112) 96 16 = true := by decide +kernel

private theorem p112CheckedAt112 : audit (ShapeBank.check p112) 112 16 = true := by decide +kernel

private theorem p112CheckedAt128 : audit (ShapeBank.check p112) 128 16 = true := by decide +kernel

private theorem p112CheckedAt144 : audit (ShapeBank.check p112) 144 16 = true := by decide +kernel

private theorem p112CheckedAt160 : audit (ShapeBank.check p112) 160 16 = true := by decide +kernel

private theorem p112CheckedAt176 : audit (ShapeBank.check p112) 176 16 = true := by decide +kernel

private theorem p112CheckedAt192 : audit (ShapeBank.check p112) 192 16 = true := by decide +kernel

private theorem p112CheckedAt208 : audit (ShapeBank.check p112) 208 16 = true := by decide +kernel

private theorem p112CheckedAt224 : audit (ShapeBank.check p112) 224 16 = true := by decide +kernel

private theorem p112CheckedAt240 : audit (ShapeBank.check p112) 240 16 = true := by decide +kernel

private theorem p112CheckedAt0Size32 : audit (ShapeBank.check p112) 0 32 = true :=
  @audit_join _ 0 16 16 p112CheckedAt0 p112CheckedAt16

private theorem p112CheckedAt32Size32 : audit (ShapeBank.check p112) 32 32 = true :=
  @audit_join _ 32 16 16 p112CheckedAt32 p112CheckedAt48

private theorem p112CheckedAt64Size32 : audit (ShapeBank.check p112) 64 32 = true :=
  @audit_join _ 64 16 16 p112CheckedAt64 p112CheckedAt80

private theorem p112CheckedAt96Size32 : audit (ShapeBank.check p112) 96 32 = true :=
  @audit_join _ 96 16 16 p112CheckedAt96 p112CheckedAt112

private theorem p112CheckedAt128Size32 : audit (ShapeBank.check p112) 128 32 = true :=
  @audit_join _ 128 16 16 p112CheckedAt128 p112CheckedAt144

private theorem p112CheckedAt160Size32 : audit (ShapeBank.check p112) 160 32 = true :=
  @audit_join _ 160 16 16 p112CheckedAt160 p112CheckedAt176

private theorem p112CheckedAt192Size32 : audit (ShapeBank.check p112) 192 32 = true :=
  @audit_join _ 192 16 16 p112CheckedAt192 p112CheckedAt208

private theorem p112CheckedAt224Size32 : audit (ShapeBank.check p112) 224 32 = true :=
  @audit_join _ 224 16 16 p112CheckedAt224 p112CheckedAt240

private theorem p112CheckedAt0Size64 : audit (ShapeBank.check p112) 0 64 = true :=
  @audit_join _ 0 32 32 p112CheckedAt0Size32 p112CheckedAt32Size32

private theorem p112CheckedAt64Size64 : audit (ShapeBank.check p112) 64 64 = true :=
  @audit_join _ 64 32 32 p112CheckedAt64Size32 p112CheckedAt96Size32

private theorem p112CheckedAt128Size64 : audit (ShapeBank.check p112) 128 64 = true :=
  @audit_join _ 128 32 32 p112CheckedAt128Size32 p112CheckedAt160Size32

private theorem p112CheckedAt192Size64 : audit (ShapeBank.check p112) 192 64 = true :=
  @audit_join _ 192 32 32 p112CheckedAt192Size32 p112CheckedAt224Size32

private theorem p112CheckedAt0Size128 : audit (ShapeBank.check p112) 0 128 = true :=
  @audit_join _ 0 64 64 p112CheckedAt0Size64 p112CheckedAt64Size64

private theorem p112CheckedAt128Size128 : audit (ShapeBank.check p112) 128 128 = true :=
  @audit_join _ 128 64 64 p112CheckedAt128Size64 p112CheckedAt192Size64

private theorem p112CheckedAt0Size256 : audit (ShapeBank.check p112) 0 256 = true :=
  @audit_join _ 0 128 128 p112CheckedAt0Size128 p112CheckedAt128Size128

theorem p112Checked : ShapeBank.Valid p112 256 :=
  fun i hi => audit_at p112CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p113CheckedAt0 : audit (ShapeBank.check p113) 0 16 = true := by decide +kernel

private theorem p113CheckedAt16 : audit (ShapeBank.check p113) 16 16 = true := by decide +kernel

private theorem p113CheckedAt32 : audit (ShapeBank.check p113) 32 16 = true := by decide +kernel

private theorem p113CheckedAt48 : audit (ShapeBank.check p113) 48 16 = true := by decide +kernel

private theorem p113CheckedAt64 : audit (ShapeBank.check p113) 64 16 = true := by decide +kernel

private theorem p113CheckedAt80 : audit (ShapeBank.check p113) 80 16 = true := by decide +kernel

private theorem p113CheckedAt96 : audit (ShapeBank.check p113) 96 16 = true := by decide +kernel

private theorem p113CheckedAt112 : audit (ShapeBank.check p113) 112 16 = true := by decide +kernel

private theorem p113CheckedAt128 : audit (ShapeBank.check p113) 128 16 = true := by decide +kernel

private theorem p113CheckedAt144 : audit (ShapeBank.check p113) 144 16 = true := by decide +kernel

private theorem p113CheckedAt160 : audit (ShapeBank.check p113) 160 16 = true := by decide +kernel

private theorem p113CheckedAt176 : audit (ShapeBank.check p113) 176 16 = true := by decide +kernel

private theorem p113CheckedAt192 : audit (ShapeBank.check p113) 192 16 = true := by decide +kernel

private theorem p113CheckedAt208 : audit (ShapeBank.check p113) 208 16 = true := by decide +kernel

private theorem p113CheckedAt224 : audit (ShapeBank.check p113) 224 16 = true := by decide +kernel

private theorem p113CheckedAt240 : audit (ShapeBank.check p113) 240 16 = true := by decide +kernel

private theorem p113CheckedAt0Size32 : audit (ShapeBank.check p113) 0 32 = true :=
  @audit_join _ 0 16 16 p113CheckedAt0 p113CheckedAt16

private theorem p113CheckedAt32Size32 : audit (ShapeBank.check p113) 32 32 = true :=
  @audit_join _ 32 16 16 p113CheckedAt32 p113CheckedAt48

private theorem p113CheckedAt64Size32 : audit (ShapeBank.check p113) 64 32 = true :=
  @audit_join _ 64 16 16 p113CheckedAt64 p113CheckedAt80

private theorem p113CheckedAt96Size32 : audit (ShapeBank.check p113) 96 32 = true :=
  @audit_join _ 96 16 16 p113CheckedAt96 p113CheckedAt112

private theorem p113CheckedAt128Size32 : audit (ShapeBank.check p113) 128 32 = true :=
  @audit_join _ 128 16 16 p113CheckedAt128 p113CheckedAt144

private theorem p113CheckedAt160Size32 : audit (ShapeBank.check p113) 160 32 = true :=
  @audit_join _ 160 16 16 p113CheckedAt160 p113CheckedAt176

private theorem p113CheckedAt192Size32 : audit (ShapeBank.check p113) 192 32 = true :=
  @audit_join _ 192 16 16 p113CheckedAt192 p113CheckedAt208

private theorem p113CheckedAt224Size32 : audit (ShapeBank.check p113) 224 32 = true :=
  @audit_join _ 224 16 16 p113CheckedAt224 p113CheckedAt240

private theorem p113CheckedAt0Size64 : audit (ShapeBank.check p113) 0 64 = true :=
  @audit_join _ 0 32 32 p113CheckedAt0Size32 p113CheckedAt32Size32

private theorem p113CheckedAt64Size64 : audit (ShapeBank.check p113) 64 64 = true :=
  @audit_join _ 64 32 32 p113CheckedAt64Size32 p113CheckedAt96Size32

private theorem p113CheckedAt128Size64 : audit (ShapeBank.check p113) 128 64 = true :=
  @audit_join _ 128 32 32 p113CheckedAt128Size32 p113CheckedAt160Size32

private theorem p113CheckedAt192Size64 : audit (ShapeBank.check p113) 192 64 = true :=
  @audit_join _ 192 32 32 p113CheckedAt192Size32 p113CheckedAt224Size32

private theorem p113CheckedAt0Size128 : audit (ShapeBank.check p113) 0 128 = true :=
  @audit_join _ 0 64 64 p113CheckedAt0Size64 p113CheckedAt64Size64

private theorem p113CheckedAt128Size128 : audit (ShapeBank.check p113) 128 128 = true :=
  @audit_join _ 128 64 64 p113CheckedAt128Size64 p113CheckedAt192Size64

private theorem p113CheckedAt0Size256 : audit (ShapeBank.check p113) 0 256 = true :=
  @audit_join _ 0 128 128 p113CheckedAt0Size128 p113CheckedAt128Size128

theorem p113Checked : ShapeBank.Valid p113 256 :=
  fun i hi => audit_at p113CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p114CheckedAt0 : audit (ShapeBank.check p114) 0 16 = true := by decide +kernel

private theorem p114CheckedAt16 : audit (ShapeBank.check p114) 16 16 = true := by decide +kernel

private theorem p114CheckedAt32 : audit (ShapeBank.check p114) 32 16 = true := by decide +kernel

private theorem p114CheckedAt48 : audit (ShapeBank.check p114) 48 16 = true := by decide +kernel

private theorem p114CheckedAt64 : audit (ShapeBank.check p114) 64 16 = true := by decide +kernel

private theorem p114CheckedAt80 : audit (ShapeBank.check p114) 80 16 = true := by decide +kernel

private theorem p114CheckedAt96 : audit (ShapeBank.check p114) 96 16 = true := by decide +kernel

private theorem p114CheckedAt112 : audit (ShapeBank.check p114) 112 16 = true := by decide +kernel

private theorem p114CheckedAt128 : audit (ShapeBank.check p114) 128 16 = true := by decide +kernel

private theorem p114CheckedAt144 : audit (ShapeBank.check p114) 144 16 = true := by decide +kernel

private theorem p114CheckedAt160 : audit (ShapeBank.check p114) 160 16 = true := by decide +kernel

private theorem p114CheckedAt176 : audit (ShapeBank.check p114) 176 16 = true := by decide +kernel

private theorem p114CheckedAt192 : audit (ShapeBank.check p114) 192 16 = true := by decide +kernel

private theorem p114CheckedAt208 : audit (ShapeBank.check p114) 208 16 = true := by decide +kernel

private theorem p114CheckedAt224 : audit (ShapeBank.check p114) 224 16 = true := by decide +kernel

private theorem p114CheckedAt240 : audit (ShapeBank.check p114) 240 16 = true := by decide +kernel

private theorem p114CheckedAt0Size32 : audit (ShapeBank.check p114) 0 32 = true :=
  @audit_join _ 0 16 16 p114CheckedAt0 p114CheckedAt16

private theorem p114CheckedAt32Size32 : audit (ShapeBank.check p114) 32 32 = true :=
  @audit_join _ 32 16 16 p114CheckedAt32 p114CheckedAt48

private theorem p114CheckedAt64Size32 : audit (ShapeBank.check p114) 64 32 = true :=
  @audit_join _ 64 16 16 p114CheckedAt64 p114CheckedAt80

private theorem p114CheckedAt96Size32 : audit (ShapeBank.check p114) 96 32 = true :=
  @audit_join _ 96 16 16 p114CheckedAt96 p114CheckedAt112

private theorem p114CheckedAt128Size32 : audit (ShapeBank.check p114) 128 32 = true :=
  @audit_join _ 128 16 16 p114CheckedAt128 p114CheckedAt144

private theorem p114CheckedAt160Size32 : audit (ShapeBank.check p114) 160 32 = true :=
  @audit_join _ 160 16 16 p114CheckedAt160 p114CheckedAt176

private theorem p114CheckedAt192Size32 : audit (ShapeBank.check p114) 192 32 = true :=
  @audit_join _ 192 16 16 p114CheckedAt192 p114CheckedAt208

private theorem p114CheckedAt224Size32 : audit (ShapeBank.check p114) 224 32 = true :=
  @audit_join _ 224 16 16 p114CheckedAt224 p114CheckedAt240

private theorem p114CheckedAt0Size64 : audit (ShapeBank.check p114) 0 64 = true :=
  @audit_join _ 0 32 32 p114CheckedAt0Size32 p114CheckedAt32Size32

private theorem p114CheckedAt64Size64 : audit (ShapeBank.check p114) 64 64 = true :=
  @audit_join _ 64 32 32 p114CheckedAt64Size32 p114CheckedAt96Size32

private theorem p114CheckedAt128Size64 : audit (ShapeBank.check p114) 128 64 = true :=
  @audit_join _ 128 32 32 p114CheckedAt128Size32 p114CheckedAt160Size32

private theorem p114CheckedAt192Size64 : audit (ShapeBank.check p114) 192 64 = true :=
  @audit_join _ 192 32 32 p114CheckedAt192Size32 p114CheckedAt224Size32

private theorem p114CheckedAt0Size128 : audit (ShapeBank.check p114) 0 128 = true :=
  @audit_join _ 0 64 64 p114CheckedAt0Size64 p114CheckedAt64Size64

private theorem p114CheckedAt128Size128 : audit (ShapeBank.check p114) 128 128 = true :=
  @audit_join _ 128 64 64 p114CheckedAt128Size64 p114CheckedAt192Size64

private theorem p114CheckedAt0Size256 : audit (ShapeBank.check p114) 0 256 = true :=
  @audit_join _ 0 128 128 p114CheckedAt0Size128 p114CheckedAt128Size128

theorem p114Checked : ShapeBank.Valid p114 256 :=
  fun i hi => audit_at p114CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p115CheckedAt0 : audit (ShapeBank.check p115) 0 16 = true := by decide +kernel

private theorem p115CheckedAt16 : audit (ShapeBank.check p115) 16 16 = true := by decide +kernel

private theorem p115CheckedAt32 : audit (ShapeBank.check p115) 32 16 = true := by decide +kernel

private theorem p115CheckedAt48 : audit (ShapeBank.check p115) 48 16 = true := by decide +kernel

private theorem p115CheckedAt64 : audit (ShapeBank.check p115) 64 16 = true := by decide +kernel

private theorem p115CheckedAt80 : audit (ShapeBank.check p115) 80 16 = true := by decide +kernel

private theorem p115CheckedAt96 : audit (ShapeBank.check p115) 96 16 = true := by decide +kernel

private theorem p115CheckedAt112 : audit (ShapeBank.check p115) 112 16 = true := by decide +kernel

private theorem p115CheckedAt128 : audit (ShapeBank.check p115) 128 16 = true := by decide +kernel

private theorem p115CheckedAt144 : audit (ShapeBank.check p115) 144 16 = true := by decide +kernel

private theorem p115CheckedAt160 : audit (ShapeBank.check p115) 160 16 = true := by decide +kernel

private theorem p115CheckedAt176 : audit (ShapeBank.check p115) 176 16 = true := by decide +kernel

private theorem p115CheckedAt192 : audit (ShapeBank.check p115) 192 16 = true := by decide +kernel

private theorem p115CheckedAt208 : audit (ShapeBank.check p115) 208 16 = true := by decide +kernel

private theorem p115CheckedAt224 : audit (ShapeBank.check p115) 224 16 = true := by decide +kernel

private theorem p115CheckedAt240 : audit (ShapeBank.check p115) 240 16 = true := by decide +kernel

private theorem p115CheckedAt0Size32 : audit (ShapeBank.check p115) 0 32 = true :=
  @audit_join _ 0 16 16 p115CheckedAt0 p115CheckedAt16

private theorem p115CheckedAt32Size32 : audit (ShapeBank.check p115) 32 32 = true :=
  @audit_join _ 32 16 16 p115CheckedAt32 p115CheckedAt48

private theorem p115CheckedAt64Size32 : audit (ShapeBank.check p115) 64 32 = true :=
  @audit_join _ 64 16 16 p115CheckedAt64 p115CheckedAt80

private theorem p115CheckedAt96Size32 : audit (ShapeBank.check p115) 96 32 = true :=
  @audit_join _ 96 16 16 p115CheckedAt96 p115CheckedAt112

private theorem p115CheckedAt128Size32 : audit (ShapeBank.check p115) 128 32 = true :=
  @audit_join _ 128 16 16 p115CheckedAt128 p115CheckedAt144

private theorem p115CheckedAt160Size32 : audit (ShapeBank.check p115) 160 32 = true :=
  @audit_join _ 160 16 16 p115CheckedAt160 p115CheckedAt176

private theorem p115CheckedAt192Size32 : audit (ShapeBank.check p115) 192 32 = true :=
  @audit_join _ 192 16 16 p115CheckedAt192 p115CheckedAt208

private theorem p115CheckedAt224Size32 : audit (ShapeBank.check p115) 224 32 = true :=
  @audit_join _ 224 16 16 p115CheckedAt224 p115CheckedAt240

private theorem p115CheckedAt0Size64 : audit (ShapeBank.check p115) 0 64 = true :=
  @audit_join _ 0 32 32 p115CheckedAt0Size32 p115CheckedAt32Size32

private theorem p115CheckedAt64Size64 : audit (ShapeBank.check p115) 64 64 = true :=
  @audit_join _ 64 32 32 p115CheckedAt64Size32 p115CheckedAt96Size32

private theorem p115CheckedAt128Size64 : audit (ShapeBank.check p115) 128 64 = true :=
  @audit_join _ 128 32 32 p115CheckedAt128Size32 p115CheckedAt160Size32

private theorem p115CheckedAt192Size64 : audit (ShapeBank.check p115) 192 64 = true :=
  @audit_join _ 192 32 32 p115CheckedAt192Size32 p115CheckedAt224Size32

private theorem p115CheckedAt0Size128 : audit (ShapeBank.check p115) 0 128 = true :=
  @audit_join _ 0 64 64 p115CheckedAt0Size64 p115CheckedAt64Size64

private theorem p115CheckedAt128Size128 : audit (ShapeBank.check p115) 128 128 = true :=
  @audit_join _ 128 64 64 p115CheckedAt128Size64 p115CheckedAt192Size64

private theorem p115CheckedAt0Size256 : audit (ShapeBank.check p115) 0 256 = true :=
  @audit_join _ 0 128 128 p115CheckedAt0Size128 p115CheckedAt128Size128

theorem p115Checked : ShapeBank.Valid p115 256 :=
  fun i hi => audit_at p115CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
