-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P000To003.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P000To003

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p000CheckedAt0 : audit (ShapeBank.check p000) 0 16 = true := by decide +kernel

private theorem p000CheckedAt16 : audit (ShapeBank.check p000) 16 16 = true := by decide +kernel

private theorem p000CheckedAt32 : audit (ShapeBank.check p000) 32 16 = true := by decide +kernel

private theorem p000CheckedAt48 : audit (ShapeBank.check p000) 48 16 = true := by decide +kernel

private theorem p000CheckedAt64 : audit (ShapeBank.check p000) 64 16 = true := by decide +kernel

private theorem p000CheckedAt80 : audit (ShapeBank.check p000) 80 16 = true := by decide +kernel

private theorem p000CheckedAt96 : audit (ShapeBank.check p000) 96 16 = true := by decide +kernel

private theorem p000CheckedAt112 : audit (ShapeBank.check p000) 112 16 = true := by decide +kernel

private theorem p000CheckedAt128 : audit (ShapeBank.check p000) 128 16 = true := by decide +kernel

private theorem p000CheckedAt144 : audit (ShapeBank.check p000) 144 16 = true := by decide +kernel

private theorem p000CheckedAt160 : audit (ShapeBank.check p000) 160 16 = true := by decide +kernel

private theorem p000CheckedAt176 : audit (ShapeBank.check p000) 176 16 = true := by decide +kernel

private theorem p000CheckedAt192 : audit (ShapeBank.check p000) 192 16 = true := by decide +kernel

private theorem p000CheckedAt208 : audit (ShapeBank.check p000) 208 16 = true := by decide +kernel

private theorem p000CheckedAt224 : audit (ShapeBank.check p000) 224 16 = true := by decide +kernel

private theorem p000CheckedAt240 : audit (ShapeBank.check p000) 240 16 = true := by decide +kernel

private theorem p000CheckedAt0Size32 : audit (ShapeBank.check p000) 0 32 = true :=
  @audit_join _ 0 16 16 p000CheckedAt0 p000CheckedAt16

private theorem p000CheckedAt32Size32 : audit (ShapeBank.check p000) 32 32 = true :=
  @audit_join _ 32 16 16 p000CheckedAt32 p000CheckedAt48

private theorem p000CheckedAt64Size32 : audit (ShapeBank.check p000) 64 32 = true :=
  @audit_join _ 64 16 16 p000CheckedAt64 p000CheckedAt80

private theorem p000CheckedAt96Size32 : audit (ShapeBank.check p000) 96 32 = true :=
  @audit_join _ 96 16 16 p000CheckedAt96 p000CheckedAt112

private theorem p000CheckedAt128Size32 : audit (ShapeBank.check p000) 128 32 = true :=
  @audit_join _ 128 16 16 p000CheckedAt128 p000CheckedAt144

private theorem p000CheckedAt160Size32 : audit (ShapeBank.check p000) 160 32 = true :=
  @audit_join _ 160 16 16 p000CheckedAt160 p000CheckedAt176

private theorem p000CheckedAt192Size32 : audit (ShapeBank.check p000) 192 32 = true :=
  @audit_join _ 192 16 16 p000CheckedAt192 p000CheckedAt208

private theorem p000CheckedAt224Size32 : audit (ShapeBank.check p000) 224 32 = true :=
  @audit_join _ 224 16 16 p000CheckedAt224 p000CheckedAt240

private theorem p000CheckedAt0Size64 : audit (ShapeBank.check p000) 0 64 = true :=
  @audit_join _ 0 32 32 p000CheckedAt0Size32 p000CheckedAt32Size32

private theorem p000CheckedAt64Size64 : audit (ShapeBank.check p000) 64 64 = true :=
  @audit_join _ 64 32 32 p000CheckedAt64Size32 p000CheckedAt96Size32

private theorem p000CheckedAt128Size64 : audit (ShapeBank.check p000) 128 64 = true :=
  @audit_join _ 128 32 32 p000CheckedAt128Size32 p000CheckedAt160Size32

private theorem p000CheckedAt192Size64 : audit (ShapeBank.check p000) 192 64 = true :=
  @audit_join _ 192 32 32 p000CheckedAt192Size32 p000CheckedAt224Size32

private theorem p000CheckedAt0Size128 : audit (ShapeBank.check p000) 0 128 = true :=
  @audit_join _ 0 64 64 p000CheckedAt0Size64 p000CheckedAt64Size64

private theorem p000CheckedAt128Size128 : audit (ShapeBank.check p000) 128 128 = true :=
  @audit_join _ 128 64 64 p000CheckedAt128Size64 p000CheckedAt192Size64

private theorem p000CheckedAt0Size256 : audit (ShapeBank.check p000) 0 256 = true :=
  @audit_join _ 0 128 128 p000CheckedAt0Size128 p000CheckedAt128Size128

theorem p000Checked : ShapeBank.Valid p000 256 :=
  fun i hi => audit_at p000CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p001CheckedAt0 : audit (ShapeBank.check p001) 0 16 = true := by decide +kernel

private theorem p001CheckedAt16 : audit (ShapeBank.check p001) 16 16 = true := by decide +kernel

private theorem p001CheckedAt32 : audit (ShapeBank.check p001) 32 16 = true := by decide +kernel

private theorem p001CheckedAt48 : audit (ShapeBank.check p001) 48 16 = true := by decide +kernel

private theorem p001CheckedAt64 : audit (ShapeBank.check p001) 64 16 = true := by decide +kernel

private theorem p001CheckedAt80 : audit (ShapeBank.check p001) 80 16 = true := by decide +kernel

private theorem p001CheckedAt96 : audit (ShapeBank.check p001) 96 16 = true := by decide +kernel

private theorem p001CheckedAt112 : audit (ShapeBank.check p001) 112 16 = true := by decide +kernel

private theorem p001CheckedAt128 : audit (ShapeBank.check p001) 128 16 = true := by decide +kernel

private theorem p001CheckedAt144 : audit (ShapeBank.check p001) 144 16 = true := by decide +kernel

private theorem p001CheckedAt160 : audit (ShapeBank.check p001) 160 16 = true := by decide +kernel

private theorem p001CheckedAt176 : audit (ShapeBank.check p001) 176 16 = true := by decide +kernel

private theorem p001CheckedAt192 : audit (ShapeBank.check p001) 192 16 = true := by decide +kernel

private theorem p001CheckedAt208 : audit (ShapeBank.check p001) 208 16 = true := by decide +kernel

private theorem p001CheckedAt224 : audit (ShapeBank.check p001) 224 16 = true := by decide +kernel

private theorem p001CheckedAt240 : audit (ShapeBank.check p001) 240 16 = true := by decide +kernel

private theorem p001CheckedAt0Size32 : audit (ShapeBank.check p001) 0 32 = true :=
  @audit_join _ 0 16 16 p001CheckedAt0 p001CheckedAt16

private theorem p001CheckedAt32Size32 : audit (ShapeBank.check p001) 32 32 = true :=
  @audit_join _ 32 16 16 p001CheckedAt32 p001CheckedAt48

private theorem p001CheckedAt64Size32 : audit (ShapeBank.check p001) 64 32 = true :=
  @audit_join _ 64 16 16 p001CheckedAt64 p001CheckedAt80

private theorem p001CheckedAt96Size32 : audit (ShapeBank.check p001) 96 32 = true :=
  @audit_join _ 96 16 16 p001CheckedAt96 p001CheckedAt112

private theorem p001CheckedAt128Size32 : audit (ShapeBank.check p001) 128 32 = true :=
  @audit_join _ 128 16 16 p001CheckedAt128 p001CheckedAt144

private theorem p001CheckedAt160Size32 : audit (ShapeBank.check p001) 160 32 = true :=
  @audit_join _ 160 16 16 p001CheckedAt160 p001CheckedAt176

private theorem p001CheckedAt192Size32 : audit (ShapeBank.check p001) 192 32 = true :=
  @audit_join _ 192 16 16 p001CheckedAt192 p001CheckedAt208

private theorem p001CheckedAt224Size32 : audit (ShapeBank.check p001) 224 32 = true :=
  @audit_join _ 224 16 16 p001CheckedAt224 p001CheckedAt240

private theorem p001CheckedAt0Size64 : audit (ShapeBank.check p001) 0 64 = true :=
  @audit_join _ 0 32 32 p001CheckedAt0Size32 p001CheckedAt32Size32

private theorem p001CheckedAt64Size64 : audit (ShapeBank.check p001) 64 64 = true :=
  @audit_join _ 64 32 32 p001CheckedAt64Size32 p001CheckedAt96Size32

private theorem p001CheckedAt128Size64 : audit (ShapeBank.check p001) 128 64 = true :=
  @audit_join _ 128 32 32 p001CheckedAt128Size32 p001CheckedAt160Size32

private theorem p001CheckedAt192Size64 : audit (ShapeBank.check p001) 192 64 = true :=
  @audit_join _ 192 32 32 p001CheckedAt192Size32 p001CheckedAt224Size32

private theorem p001CheckedAt0Size128 : audit (ShapeBank.check p001) 0 128 = true :=
  @audit_join _ 0 64 64 p001CheckedAt0Size64 p001CheckedAt64Size64

private theorem p001CheckedAt128Size128 : audit (ShapeBank.check p001) 128 128 = true :=
  @audit_join _ 128 64 64 p001CheckedAt128Size64 p001CheckedAt192Size64

private theorem p001CheckedAt0Size256 : audit (ShapeBank.check p001) 0 256 = true :=
  @audit_join _ 0 128 128 p001CheckedAt0Size128 p001CheckedAt128Size128

theorem p001Checked : ShapeBank.Valid p001 256 :=
  fun i hi => audit_at p001CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p002CheckedAt0 : audit (ShapeBank.check p002) 0 16 = true := by decide +kernel

private theorem p002CheckedAt16 : audit (ShapeBank.check p002) 16 16 = true := by decide +kernel

private theorem p002CheckedAt32 : audit (ShapeBank.check p002) 32 16 = true := by decide +kernel

private theorem p002CheckedAt48 : audit (ShapeBank.check p002) 48 16 = true := by decide +kernel

private theorem p002CheckedAt64 : audit (ShapeBank.check p002) 64 16 = true := by decide +kernel

private theorem p002CheckedAt80 : audit (ShapeBank.check p002) 80 16 = true := by decide +kernel

private theorem p002CheckedAt96 : audit (ShapeBank.check p002) 96 16 = true := by decide +kernel

private theorem p002CheckedAt112 : audit (ShapeBank.check p002) 112 16 = true := by decide +kernel

private theorem p002CheckedAt128 : audit (ShapeBank.check p002) 128 16 = true := by decide +kernel

private theorem p002CheckedAt144 : audit (ShapeBank.check p002) 144 16 = true := by decide +kernel

private theorem p002CheckedAt160 : audit (ShapeBank.check p002) 160 16 = true := by decide +kernel

private theorem p002CheckedAt176 : audit (ShapeBank.check p002) 176 16 = true := by decide +kernel

private theorem p002CheckedAt192 : audit (ShapeBank.check p002) 192 16 = true := by decide +kernel

private theorem p002CheckedAt208 : audit (ShapeBank.check p002) 208 16 = true := by decide +kernel

private theorem p002CheckedAt224 : audit (ShapeBank.check p002) 224 16 = true := by decide +kernel

private theorem p002CheckedAt240 : audit (ShapeBank.check p002) 240 16 = true := by decide +kernel

private theorem p002CheckedAt0Size32 : audit (ShapeBank.check p002) 0 32 = true :=
  @audit_join _ 0 16 16 p002CheckedAt0 p002CheckedAt16

private theorem p002CheckedAt32Size32 : audit (ShapeBank.check p002) 32 32 = true :=
  @audit_join _ 32 16 16 p002CheckedAt32 p002CheckedAt48

private theorem p002CheckedAt64Size32 : audit (ShapeBank.check p002) 64 32 = true :=
  @audit_join _ 64 16 16 p002CheckedAt64 p002CheckedAt80

private theorem p002CheckedAt96Size32 : audit (ShapeBank.check p002) 96 32 = true :=
  @audit_join _ 96 16 16 p002CheckedAt96 p002CheckedAt112

private theorem p002CheckedAt128Size32 : audit (ShapeBank.check p002) 128 32 = true :=
  @audit_join _ 128 16 16 p002CheckedAt128 p002CheckedAt144

private theorem p002CheckedAt160Size32 : audit (ShapeBank.check p002) 160 32 = true :=
  @audit_join _ 160 16 16 p002CheckedAt160 p002CheckedAt176

private theorem p002CheckedAt192Size32 : audit (ShapeBank.check p002) 192 32 = true :=
  @audit_join _ 192 16 16 p002CheckedAt192 p002CheckedAt208

private theorem p002CheckedAt224Size32 : audit (ShapeBank.check p002) 224 32 = true :=
  @audit_join _ 224 16 16 p002CheckedAt224 p002CheckedAt240

private theorem p002CheckedAt0Size64 : audit (ShapeBank.check p002) 0 64 = true :=
  @audit_join _ 0 32 32 p002CheckedAt0Size32 p002CheckedAt32Size32

private theorem p002CheckedAt64Size64 : audit (ShapeBank.check p002) 64 64 = true :=
  @audit_join _ 64 32 32 p002CheckedAt64Size32 p002CheckedAt96Size32

private theorem p002CheckedAt128Size64 : audit (ShapeBank.check p002) 128 64 = true :=
  @audit_join _ 128 32 32 p002CheckedAt128Size32 p002CheckedAt160Size32

private theorem p002CheckedAt192Size64 : audit (ShapeBank.check p002) 192 64 = true :=
  @audit_join _ 192 32 32 p002CheckedAt192Size32 p002CheckedAt224Size32

private theorem p002CheckedAt0Size128 : audit (ShapeBank.check p002) 0 128 = true :=
  @audit_join _ 0 64 64 p002CheckedAt0Size64 p002CheckedAt64Size64

private theorem p002CheckedAt128Size128 : audit (ShapeBank.check p002) 128 128 = true :=
  @audit_join _ 128 64 64 p002CheckedAt128Size64 p002CheckedAt192Size64

private theorem p002CheckedAt0Size256 : audit (ShapeBank.check p002) 0 256 = true :=
  @audit_join _ 0 128 128 p002CheckedAt0Size128 p002CheckedAt128Size128

theorem p002Checked : ShapeBank.Valid p002 256 :=
  fun i hi => audit_at p002CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p003CheckedAt0 : audit (ShapeBank.check p003) 0 16 = true := by decide +kernel

private theorem p003CheckedAt16 : audit (ShapeBank.check p003) 16 16 = true := by decide +kernel

private theorem p003CheckedAt32 : audit (ShapeBank.check p003) 32 16 = true := by decide +kernel

private theorem p003CheckedAt48 : audit (ShapeBank.check p003) 48 16 = true := by decide +kernel

private theorem p003CheckedAt64 : audit (ShapeBank.check p003) 64 16 = true := by decide +kernel

private theorem p003CheckedAt80 : audit (ShapeBank.check p003) 80 16 = true := by decide +kernel

private theorem p003CheckedAt96 : audit (ShapeBank.check p003) 96 16 = true := by decide +kernel

private theorem p003CheckedAt112 : audit (ShapeBank.check p003) 112 16 = true := by decide +kernel

private theorem p003CheckedAt128 : audit (ShapeBank.check p003) 128 16 = true := by decide +kernel

private theorem p003CheckedAt144 : audit (ShapeBank.check p003) 144 16 = true := by decide +kernel

private theorem p003CheckedAt160 : audit (ShapeBank.check p003) 160 16 = true := by decide +kernel

private theorem p003CheckedAt176 : audit (ShapeBank.check p003) 176 16 = true := by decide +kernel

private theorem p003CheckedAt192 : audit (ShapeBank.check p003) 192 16 = true := by decide +kernel

private theorem p003CheckedAt208 : audit (ShapeBank.check p003) 208 16 = true := by decide +kernel

private theorem p003CheckedAt224 : audit (ShapeBank.check p003) 224 16 = true := by decide +kernel

private theorem p003CheckedAt240 : audit (ShapeBank.check p003) 240 16 = true := by decide +kernel

private theorem p003CheckedAt0Size32 : audit (ShapeBank.check p003) 0 32 = true :=
  @audit_join _ 0 16 16 p003CheckedAt0 p003CheckedAt16

private theorem p003CheckedAt32Size32 : audit (ShapeBank.check p003) 32 32 = true :=
  @audit_join _ 32 16 16 p003CheckedAt32 p003CheckedAt48

private theorem p003CheckedAt64Size32 : audit (ShapeBank.check p003) 64 32 = true :=
  @audit_join _ 64 16 16 p003CheckedAt64 p003CheckedAt80

private theorem p003CheckedAt96Size32 : audit (ShapeBank.check p003) 96 32 = true :=
  @audit_join _ 96 16 16 p003CheckedAt96 p003CheckedAt112

private theorem p003CheckedAt128Size32 : audit (ShapeBank.check p003) 128 32 = true :=
  @audit_join _ 128 16 16 p003CheckedAt128 p003CheckedAt144

private theorem p003CheckedAt160Size32 : audit (ShapeBank.check p003) 160 32 = true :=
  @audit_join _ 160 16 16 p003CheckedAt160 p003CheckedAt176

private theorem p003CheckedAt192Size32 : audit (ShapeBank.check p003) 192 32 = true :=
  @audit_join _ 192 16 16 p003CheckedAt192 p003CheckedAt208

private theorem p003CheckedAt224Size32 : audit (ShapeBank.check p003) 224 32 = true :=
  @audit_join _ 224 16 16 p003CheckedAt224 p003CheckedAt240

private theorem p003CheckedAt0Size64 : audit (ShapeBank.check p003) 0 64 = true :=
  @audit_join _ 0 32 32 p003CheckedAt0Size32 p003CheckedAt32Size32

private theorem p003CheckedAt64Size64 : audit (ShapeBank.check p003) 64 64 = true :=
  @audit_join _ 64 32 32 p003CheckedAt64Size32 p003CheckedAt96Size32

private theorem p003CheckedAt128Size64 : audit (ShapeBank.check p003) 128 64 = true :=
  @audit_join _ 128 32 32 p003CheckedAt128Size32 p003CheckedAt160Size32

private theorem p003CheckedAt192Size64 : audit (ShapeBank.check p003) 192 64 = true :=
  @audit_join _ 192 32 32 p003CheckedAt192Size32 p003CheckedAt224Size32

private theorem p003CheckedAt0Size128 : audit (ShapeBank.check p003) 0 128 = true :=
  @audit_join _ 0 64 64 p003CheckedAt0Size64 p003CheckedAt64Size64

private theorem p003CheckedAt128Size128 : audit (ShapeBank.check p003) 128 128 = true :=
  @audit_join _ 128 64 64 p003CheckedAt128Size64 p003CheckedAt192Size64

private theorem p003CheckedAt0Size256 : audit (ShapeBank.check p003) 0 256 = true :=
  @audit_join _ 0 128 128 p003CheckedAt0Size128 p003CheckedAt128Size128

theorem p003Checked : ShapeBank.Valid p003 256 :=
  fun i hi => audit_at p003CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
