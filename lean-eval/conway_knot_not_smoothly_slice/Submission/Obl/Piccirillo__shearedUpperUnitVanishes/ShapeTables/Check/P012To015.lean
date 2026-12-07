-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P012To015.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P012To015

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p012CheckedAt0 : audit (ShapeBank.check p012) 0 16 = true := by decide +kernel

private theorem p012CheckedAt16 : audit (ShapeBank.check p012) 16 16 = true := by decide +kernel

private theorem p012CheckedAt32 : audit (ShapeBank.check p012) 32 16 = true := by decide +kernel

private theorem p012CheckedAt48 : audit (ShapeBank.check p012) 48 16 = true := by decide +kernel

private theorem p012CheckedAt64 : audit (ShapeBank.check p012) 64 16 = true := by decide +kernel

private theorem p012CheckedAt80 : audit (ShapeBank.check p012) 80 16 = true := by decide +kernel

private theorem p012CheckedAt96 : audit (ShapeBank.check p012) 96 16 = true := by decide +kernel

private theorem p012CheckedAt112 : audit (ShapeBank.check p012) 112 16 = true := by decide +kernel

private theorem p012CheckedAt128 : audit (ShapeBank.check p012) 128 16 = true := by decide +kernel

private theorem p012CheckedAt144 : audit (ShapeBank.check p012) 144 16 = true := by decide +kernel

private theorem p012CheckedAt160 : audit (ShapeBank.check p012) 160 16 = true := by decide +kernel

private theorem p012CheckedAt176 : audit (ShapeBank.check p012) 176 16 = true := by decide +kernel

private theorem p012CheckedAt192 : audit (ShapeBank.check p012) 192 16 = true := by decide +kernel

private theorem p012CheckedAt208 : audit (ShapeBank.check p012) 208 16 = true := by decide +kernel

private theorem p012CheckedAt224 : audit (ShapeBank.check p012) 224 16 = true := by decide +kernel

private theorem p012CheckedAt240 : audit (ShapeBank.check p012) 240 16 = true := by decide +kernel

private theorem p012CheckedAt0Size32 : audit (ShapeBank.check p012) 0 32 = true :=
  @audit_join _ 0 16 16 p012CheckedAt0 p012CheckedAt16

private theorem p012CheckedAt32Size32 : audit (ShapeBank.check p012) 32 32 = true :=
  @audit_join _ 32 16 16 p012CheckedAt32 p012CheckedAt48

private theorem p012CheckedAt64Size32 : audit (ShapeBank.check p012) 64 32 = true :=
  @audit_join _ 64 16 16 p012CheckedAt64 p012CheckedAt80

private theorem p012CheckedAt96Size32 : audit (ShapeBank.check p012) 96 32 = true :=
  @audit_join _ 96 16 16 p012CheckedAt96 p012CheckedAt112

private theorem p012CheckedAt128Size32 : audit (ShapeBank.check p012) 128 32 = true :=
  @audit_join _ 128 16 16 p012CheckedAt128 p012CheckedAt144

private theorem p012CheckedAt160Size32 : audit (ShapeBank.check p012) 160 32 = true :=
  @audit_join _ 160 16 16 p012CheckedAt160 p012CheckedAt176

private theorem p012CheckedAt192Size32 : audit (ShapeBank.check p012) 192 32 = true :=
  @audit_join _ 192 16 16 p012CheckedAt192 p012CheckedAt208

private theorem p012CheckedAt224Size32 : audit (ShapeBank.check p012) 224 32 = true :=
  @audit_join _ 224 16 16 p012CheckedAt224 p012CheckedAt240

private theorem p012CheckedAt0Size64 : audit (ShapeBank.check p012) 0 64 = true :=
  @audit_join _ 0 32 32 p012CheckedAt0Size32 p012CheckedAt32Size32

private theorem p012CheckedAt64Size64 : audit (ShapeBank.check p012) 64 64 = true :=
  @audit_join _ 64 32 32 p012CheckedAt64Size32 p012CheckedAt96Size32

private theorem p012CheckedAt128Size64 : audit (ShapeBank.check p012) 128 64 = true :=
  @audit_join _ 128 32 32 p012CheckedAt128Size32 p012CheckedAt160Size32

private theorem p012CheckedAt192Size64 : audit (ShapeBank.check p012) 192 64 = true :=
  @audit_join _ 192 32 32 p012CheckedAt192Size32 p012CheckedAt224Size32

private theorem p012CheckedAt0Size128 : audit (ShapeBank.check p012) 0 128 = true :=
  @audit_join _ 0 64 64 p012CheckedAt0Size64 p012CheckedAt64Size64

private theorem p012CheckedAt128Size128 : audit (ShapeBank.check p012) 128 128 = true :=
  @audit_join _ 128 64 64 p012CheckedAt128Size64 p012CheckedAt192Size64

private theorem p012CheckedAt0Size256 : audit (ShapeBank.check p012) 0 256 = true :=
  @audit_join _ 0 128 128 p012CheckedAt0Size128 p012CheckedAt128Size128

theorem p012Checked : ShapeBank.Valid p012 256 :=
  fun i hi => audit_at p012CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p013CheckedAt0 : audit (ShapeBank.check p013) 0 16 = true := by decide +kernel

private theorem p013CheckedAt16 : audit (ShapeBank.check p013) 16 16 = true := by decide +kernel

private theorem p013CheckedAt32 : audit (ShapeBank.check p013) 32 16 = true := by decide +kernel

private theorem p013CheckedAt48 : audit (ShapeBank.check p013) 48 16 = true := by decide +kernel

private theorem p013CheckedAt64 : audit (ShapeBank.check p013) 64 16 = true := by decide +kernel

private theorem p013CheckedAt80 : audit (ShapeBank.check p013) 80 16 = true := by decide +kernel

private theorem p013CheckedAt96 : audit (ShapeBank.check p013) 96 16 = true := by decide +kernel

private theorem p013CheckedAt112 : audit (ShapeBank.check p013) 112 16 = true := by decide +kernel

private theorem p013CheckedAt128 : audit (ShapeBank.check p013) 128 16 = true := by decide +kernel

private theorem p013CheckedAt144 : audit (ShapeBank.check p013) 144 16 = true := by decide +kernel

private theorem p013CheckedAt160 : audit (ShapeBank.check p013) 160 16 = true := by decide +kernel

private theorem p013CheckedAt176 : audit (ShapeBank.check p013) 176 16 = true := by decide +kernel

private theorem p013CheckedAt192 : audit (ShapeBank.check p013) 192 16 = true := by decide +kernel

private theorem p013CheckedAt208 : audit (ShapeBank.check p013) 208 16 = true := by decide +kernel

private theorem p013CheckedAt224 : audit (ShapeBank.check p013) 224 16 = true := by decide +kernel

private theorem p013CheckedAt240 : audit (ShapeBank.check p013) 240 16 = true := by decide +kernel

private theorem p013CheckedAt0Size32 : audit (ShapeBank.check p013) 0 32 = true :=
  @audit_join _ 0 16 16 p013CheckedAt0 p013CheckedAt16

private theorem p013CheckedAt32Size32 : audit (ShapeBank.check p013) 32 32 = true :=
  @audit_join _ 32 16 16 p013CheckedAt32 p013CheckedAt48

private theorem p013CheckedAt64Size32 : audit (ShapeBank.check p013) 64 32 = true :=
  @audit_join _ 64 16 16 p013CheckedAt64 p013CheckedAt80

private theorem p013CheckedAt96Size32 : audit (ShapeBank.check p013) 96 32 = true :=
  @audit_join _ 96 16 16 p013CheckedAt96 p013CheckedAt112

private theorem p013CheckedAt128Size32 : audit (ShapeBank.check p013) 128 32 = true :=
  @audit_join _ 128 16 16 p013CheckedAt128 p013CheckedAt144

private theorem p013CheckedAt160Size32 : audit (ShapeBank.check p013) 160 32 = true :=
  @audit_join _ 160 16 16 p013CheckedAt160 p013CheckedAt176

private theorem p013CheckedAt192Size32 : audit (ShapeBank.check p013) 192 32 = true :=
  @audit_join _ 192 16 16 p013CheckedAt192 p013CheckedAt208

private theorem p013CheckedAt224Size32 : audit (ShapeBank.check p013) 224 32 = true :=
  @audit_join _ 224 16 16 p013CheckedAt224 p013CheckedAt240

private theorem p013CheckedAt0Size64 : audit (ShapeBank.check p013) 0 64 = true :=
  @audit_join _ 0 32 32 p013CheckedAt0Size32 p013CheckedAt32Size32

private theorem p013CheckedAt64Size64 : audit (ShapeBank.check p013) 64 64 = true :=
  @audit_join _ 64 32 32 p013CheckedAt64Size32 p013CheckedAt96Size32

private theorem p013CheckedAt128Size64 : audit (ShapeBank.check p013) 128 64 = true :=
  @audit_join _ 128 32 32 p013CheckedAt128Size32 p013CheckedAt160Size32

private theorem p013CheckedAt192Size64 : audit (ShapeBank.check p013) 192 64 = true :=
  @audit_join _ 192 32 32 p013CheckedAt192Size32 p013CheckedAt224Size32

private theorem p013CheckedAt0Size128 : audit (ShapeBank.check p013) 0 128 = true :=
  @audit_join _ 0 64 64 p013CheckedAt0Size64 p013CheckedAt64Size64

private theorem p013CheckedAt128Size128 : audit (ShapeBank.check p013) 128 128 = true :=
  @audit_join _ 128 64 64 p013CheckedAt128Size64 p013CheckedAt192Size64

private theorem p013CheckedAt0Size256 : audit (ShapeBank.check p013) 0 256 = true :=
  @audit_join _ 0 128 128 p013CheckedAt0Size128 p013CheckedAt128Size128

theorem p013Checked : ShapeBank.Valid p013 256 :=
  fun i hi => audit_at p013CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p014CheckedAt0 : audit (ShapeBank.check p014) 0 16 = true := by decide +kernel

private theorem p014CheckedAt16 : audit (ShapeBank.check p014) 16 16 = true := by decide +kernel

private theorem p014CheckedAt32 : audit (ShapeBank.check p014) 32 16 = true := by decide +kernel

private theorem p014CheckedAt48 : audit (ShapeBank.check p014) 48 16 = true := by decide +kernel

private theorem p014CheckedAt64 : audit (ShapeBank.check p014) 64 16 = true := by decide +kernel

private theorem p014CheckedAt80 : audit (ShapeBank.check p014) 80 16 = true := by decide +kernel

private theorem p014CheckedAt96 : audit (ShapeBank.check p014) 96 16 = true := by decide +kernel

private theorem p014CheckedAt112 : audit (ShapeBank.check p014) 112 16 = true := by decide +kernel

private theorem p014CheckedAt128 : audit (ShapeBank.check p014) 128 16 = true := by decide +kernel

private theorem p014CheckedAt144 : audit (ShapeBank.check p014) 144 16 = true := by decide +kernel

private theorem p014CheckedAt160 : audit (ShapeBank.check p014) 160 16 = true := by decide +kernel

private theorem p014CheckedAt176 : audit (ShapeBank.check p014) 176 16 = true := by decide +kernel

private theorem p014CheckedAt192 : audit (ShapeBank.check p014) 192 16 = true := by decide +kernel

private theorem p014CheckedAt208 : audit (ShapeBank.check p014) 208 16 = true := by decide +kernel

private theorem p014CheckedAt224 : audit (ShapeBank.check p014) 224 16 = true := by decide +kernel

private theorem p014CheckedAt240 : audit (ShapeBank.check p014) 240 16 = true := by decide +kernel

private theorem p014CheckedAt0Size32 : audit (ShapeBank.check p014) 0 32 = true :=
  @audit_join _ 0 16 16 p014CheckedAt0 p014CheckedAt16

private theorem p014CheckedAt32Size32 : audit (ShapeBank.check p014) 32 32 = true :=
  @audit_join _ 32 16 16 p014CheckedAt32 p014CheckedAt48

private theorem p014CheckedAt64Size32 : audit (ShapeBank.check p014) 64 32 = true :=
  @audit_join _ 64 16 16 p014CheckedAt64 p014CheckedAt80

private theorem p014CheckedAt96Size32 : audit (ShapeBank.check p014) 96 32 = true :=
  @audit_join _ 96 16 16 p014CheckedAt96 p014CheckedAt112

private theorem p014CheckedAt128Size32 : audit (ShapeBank.check p014) 128 32 = true :=
  @audit_join _ 128 16 16 p014CheckedAt128 p014CheckedAt144

private theorem p014CheckedAt160Size32 : audit (ShapeBank.check p014) 160 32 = true :=
  @audit_join _ 160 16 16 p014CheckedAt160 p014CheckedAt176

private theorem p014CheckedAt192Size32 : audit (ShapeBank.check p014) 192 32 = true :=
  @audit_join _ 192 16 16 p014CheckedAt192 p014CheckedAt208

private theorem p014CheckedAt224Size32 : audit (ShapeBank.check p014) 224 32 = true :=
  @audit_join _ 224 16 16 p014CheckedAt224 p014CheckedAt240

private theorem p014CheckedAt0Size64 : audit (ShapeBank.check p014) 0 64 = true :=
  @audit_join _ 0 32 32 p014CheckedAt0Size32 p014CheckedAt32Size32

private theorem p014CheckedAt64Size64 : audit (ShapeBank.check p014) 64 64 = true :=
  @audit_join _ 64 32 32 p014CheckedAt64Size32 p014CheckedAt96Size32

private theorem p014CheckedAt128Size64 : audit (ShapeBank.check p014) 128 64 = true :=
  @audit_join _ 128 32 32 p014CheckedAt128Size32 p014CheckedAt160Size32

private theorem p014CheckedAt192Size64 : audit (ShapeBank.check p014) 192 64 = true :=
  @audit_join _ 192 32 32 p014CheckedAt192Size32 p014CheckedAt224Size32

private theorem p014CheckedAt0Size128 : audit (ShapeBank.check p014) 0 128 = true :=
  @audit_join _ 0 64 64 p014CheckedAt0Size64 p014CheckedAt64Size64

private theorem p014CheckedAt128Size128 : audit (ShapeBank.check p014) 128 128 = true :=
  @audit_join _ 128 64 64 p014CheckedAt128Size64 p014CheckedAt192Size64

private theorem p014CheckedAt0Size256 : audit (ShapeBank.check p014) 0 256 = true :=
  @audit_join _ 0 128 128 p014CheckedAt0Size128 p014CheckedAt128Size128

theorem p014Checked : ShapeBank.Valid p014 256 :=
  fun i hi => audit_at p014CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p015CheckedAt0 : audit (ShapeBank.check p015) 0 16 = true := by decide +kernel

private theorem p015CheckedAt16 : audit (ShapeBank.check p015) 16 16 = true := by decide +kernel

private theorem p015CheckedAt32 : audit (ShapeBank.check p015) 32 16 = true := by decide +kernel

private theorem p015CheckedAt48 : audit (ShapeBank.check p015) 48 16 = true := by decide +kernel

private theorem p015CheckedAt64 : audit (ShapeBank.check p015) 64 16 = true := by decide +kernel

private theorem p015CheckedAt80 : audit (ShapeBank.check p015) 80 16 = true := by decide +kernel

private theorem p015CheckedAt96 : audit (ShapeBank.check p015) 96 16 = true := by decide +kernel

private theorem p015CheckedAt112 : audit (ShapeBank.check p015) 112 16 = true := by decide +kernel

private theorem p015CheckedAt128 : audit (ShapeBank.check p015) 128 16 = true := by decide +kernel

private theorem p015CheckedAt144 : audit (ShapeBank.check p015) 144 16 = true := by decide +kernel

private theorem p015CheckedAt160 : audit (ShapeBank.check p015) 160 16 = true := by decide +kernel

private theorem p015CheckedAt176 : audit (ShapeBank.check p015) 176 16 = true := by decide +kernel

private theorem p015CheckedAt192 : audit (ShapeBank.check p015) 192 16 = true := by decide +kernel

private theorem p015CheckedAt208 : audit (ShapeBank.check p015) 208 16 = true := by decide +kernel

private theorem p015CheckedAt224 : audit (ShapeBank.check p015) 224 16 = true := by decide +kernel

private theorem p015CheckedAt240 : audit (ShapeBank.check p015) 240 16 = true := by decide +kernel

private theorem p015CheckedAt0Size32 : audit (ShapeBank.check p015) 0 32 = true :=
  @audit_join _ 0 16 16 p015CheckedAt0 p015CheckedAt16

private theorem p015CheckedAt32Size32 : audit (ShapeBank.check p015) 32 32 = true :=
  @audit_join _ 32 16 16 p015CheckedAt32 p015CheckedAt48

private theorem p015CheckedAt64Size32 : audit (ShapeBank.check p015) 64 32 = true :=
  @audit_join _ 64 16 16 p015CheckedAt64 p015CheckedAt80

private theorem p015CheckedAt96Size32 : audit (ShapeBank.check p015) 96 32 = true :=
  @audit_join _ 96 16 16 p015CheckedAt96 p015CheckedAt112

private theorem p015CheckedAt128Size32 : audit (ShapeBank.check p015) 128 32 = true :=
  @audit_join _ 128 16 16 p015CheckedAt128 p015CheckedAt144

private theorem p015CheckedAt160Size32 : audit (ShapeBank.check p015) 160 32 = true :=
  @audit_join _ 160 16 16 p015CheckedAt160 p015CheckedAt176

private theorem p015CheckedAt192Size32 : audit (ShapeBank.check p015) 192 32 = true :=
  @audit_join _ 192 16 16 p015CheckedAt192 p015CheckedAt208

private theorem p015CheckedAt224Size32 : audit (ShapeBank.check p015) 224 32 = true :=
  @audit_join _ 224 16 16 p015CheckedAt224 p015CheckedAt240

private theorem p015CheckedAt0Size64 : audit (ShapeBank.check p015) 0 64 = true :=
  @audit_join _ 0 32 32 p015CheckedAt0Size32 p015CheckedAt32Size32

private theorem p015CheckedAt64Size64 : audit (ShapeBank.check p015) 64 64 = true :=
  @audit_join _ 64 32 32 p015CheckedAt64Size32 p015CheckedAt96Size32

private theorem p015CheckedAt128Size64 : audit (ShapeBank.check p015) 128 64 = true :=
  @audit_join _ 128 32 32 p015CheckedAt128Size32 p015CheckedAt160Size32

private theorem p015CheckedAt192Size64 : audit (ShapeBank.check p015) 192 64 = true :=
  @audit_join _ 192 32 32 p015CheckedAt192Size32 p015CheckedAt224Size32

private theorem p015CheckedAt0Size128 : audit (ShapeBank.check p015) 0 128 = true :=
  @audit_join _ 0 64 64 p015CheckedAt0Size64 p015CheckedAt64Size64

private theorem p015CheckedAt128Size128 : audit (ShapeBank.check p015) 128 128 = true :=
  @audit_join _ 128 64 64 p015CheckedAt128Size64 p015CheckedAt192Size64

private theorem p015CheckedAt0Size256 : audit (ShapeBank.check p015) 0 256 = true :=
  @audit_join _ 0 128 128 p015CheckedAt0Size128 p015CheckedAt128Size128

theorem p015Checked : ShapeBank.Valid p015 256 :=
  fun i hi => audit_at p015CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
