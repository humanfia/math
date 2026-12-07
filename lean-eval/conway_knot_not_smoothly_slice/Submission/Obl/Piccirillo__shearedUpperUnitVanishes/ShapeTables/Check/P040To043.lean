-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P040To043.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P040To043

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p040CheckedAt0 : audit (ShapeBank.check p040) 0 16 = true := by decide +kernel

private theorem p040CheckedAt16 : audit (ShapeBank.check p040) 16 16 = true := by decide +kernel

private theorem p040CheckedAt32 : audit (ShapeBank.check p040) 32 16 = true := by decide +kernel

private theorem p040CheckedAt48 : audit (ShapeBank.check p040) 48 16 = true := by decide +kernel

private theorem p040CheckedAt64 : audit (ShapeBank.check p040) 64 16 = true := by decide +kernel

private theorem p040CheckedAt80 : audit (ShapeBank.check p040) 80 16 = true := by decide +kernel

private theorem p040CheckedAt96 : audit (ShapeBank.check p040) 96 16 = true := by decide +kernel

private theorem p040CheckedAt112 : audit (ShapeBank.check p040) 112 16 = true := by decide +kernel

private theorem p040CheckedAt128 : audit (ShapeBank.check p040) 128 16 = true := by decide +kernel

private theorem p040CheckedAt144 : audit (ShapeBank.check p040) 144 16 = true := by decide +kernel

private theorem p040CheckedAt160 : audit (ShapeBank.check p040) 160 16 = true := by decide +kernel

private theorem p040CheckedAt176 : audit (ShapeBank.check p040) 176 16 = true := by decide +kernel

private theorem p040CheckedAt192 : audit (ShapeBank.check p040) 192 16 = true := by decide +kernel

private theorem p040CheckedAt208 : audit (ShapeBank.check p040) 208 16 = true := by decide +kernel

private theorem p040CheckedAt224 : audit (ShapeBank.check p040) 224 16 = true := by decide +kernel

private theorem p040CheckedAt240 : audit (ShapeBank.check p040) 240 16 = true := by decide +kernel

private theorem p040CheckedAt0Size32 : audit (ShapeBank.check p040) 0 32 = true :=
  @audit_join _ 0 16 16 p040CheckedAt0 p040CheckedAt16

private theorem p040CheckedAt32Size32 : audit (ShapeBank.check p040) 32 32 = true :=
  @audit_join _ 32 16 16 p040CheckedAt32 p040CheckedAt48

private theorem p040CheckedAt64Size32 : audit (ShapeBank.check p040) 64 32 = true :=
  @audit_join _ 64 16 16 p040CheckedAt64 p040CheckedAt80

private theorem p040CheckedAt96Size32 : audit (ShapeBank.check p040) 96 32 = true :=
  @audit_join _ 96 16 16 p040CheckedAt96 p040CheckedAt112

private theorem p040CheckedAt128Size32 : audit (ShapeBank.check p040) 128 32 = true :=
  @audit_join _ 128 16 16 p040CheckedAt128 p040CheckedAt144

private theorem p040CheckedAt160Size32 : audit (ShapeBank.check p040) 160 32 = true :=
  @audit_join _ 160 16 16 p040CheckedAt160 p040CheckedAt176

private theorem p040CheckedAt192Size32 : audit (ShapeBank.check p040) 192 32 = true :=
  @audit_join _ 192 16 16 p040CheckedAt192 p040CheckedAt208

private theorem p040CheckedAt224Size32 : audit (ShapeBank.check p040) 224 32 = true :=
  @audit_join _ 224 16 16 p040CheckedAt224 p040CheckedAt240

private theorem p040CheckedAt0Size64 : audit (ShapeBank.check p040) 0 64 = true :=
  @audit_join _ 0 32 32 p040CheckedAt0Size32 p040CheckedAt32Size32

private theorem p040CheckedAt64Size64 : audit (ShapeBank.check p040) 64 64 = true :=
  @audit_join _ 64 32 32 p040CheckedAt64Size32 p040CheckedAt96Size32

private theorem p040CheckedAt128Size64 : audit (ShapeBank.check p040) 128 64 = true :=
  @audit_join _ 128 32 32 p040CheckedAt128Size32 p040CheckedAt160Size32

private theorem p040CheckedAt192Size64 : audit (ShapeBank.check p040) 192 64 = true :=
  @audit_join _ 192 32 32 p040CheckedAt192Size32 p040CheckedAt224Size32

private theorem p040CheckedAt0Size128 : audit (ShapeBank.check p040) 0 128 = true :=
  @audit_join _ 0 64 64 p040CheckedAt0Size64 p040CheckedAt64Size64

private theorem p040CheckedAt128Size128 : audit (ShapeBank.check p040) 128 128 = true :=
  @audit_join _ 128 64 64 p040CheckedAt128Size64 p040CheckedAt192Size64

private theorem p040CheckedAt0Size256 : audit (ShapeBank.check p040) 0 256 = true :=
  @audit_join _ 0 128 128 p040CheckedAt0Size128 p040CheckedAt128Size128

theorem p040Checked : ShapeBank.Valid p040 256 :=
  fun i hi => audit_at p040CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p041CheckedAt0 : audit (ShapeBank.check p041) 0 16 = true := by decide +kernel

private theorem p041CheckedAt16 : audit (ShapeBank.check p041) 16 16 = true := by decide +kernel

private theorem p041CheckedAt32 : audit (ShapeBank.check p041) 32 16 = true := by decide +kernel

private theorem p041CheckedAt48 : audit (ShapeBank.check p041) 48 16 = true := by decide +kernel

private theorem p041CheckedAt64 : audit (ShapeBank.check p041) 64 16 = true := by decide +kernel

private theorem p041CheckedAt80 : audit (ShapeBank.check p041) 80 16 = true := by decide +kernel

private theorem p041CheckedAt96 : audit (ShapeBank.check p041) 96 16 = true := by decide +kernel

private theorem p041CheckedAt112 : audit (ShapeBank.check p041) 112 16 = true := by decide +kernel

private theorem p041CheckedAt128 : audit (ShapeBank.check p041) 128 16 = true := by decide +kernel

private theorem p041CheckedAt144 : audit (ShapeBank.check p041) 144 16 = true := by decide +kernel

private theorem p041CheckedAt160 : audit (ShapeBank.check p041) 160 16 = true := by decide +kernel

private theorem p041CheckedAt176 : audit (ShapeBank.check p041) 176 16 = true := by decide +kernel

private theorem p041CheckedAt192 : audit (ShapeBank.check p041) 192 16 = true := by decide +kernel

private theorem p041CheckedAt208 : audit (ShapeBank.check p041) 208 16 = true := by decide +kernel

private theorem p041CheckedAt224 : audit (ShapeBank.check p041) 224 16 = true := by decide +kernel

private theorem p041CheckedAt240 : audit (ShapeBank.check p041) 240 16 = true := by decide +kernel

private theorem p041CheckedAt0Size32 : audit (ShapeBank.check p041) 0 32 = true :=
  @audit_join _ 0 16 16 p041CheckedAt0 p041CheckedAt16

private theorem p041CheckedAt32Size32 : audit (ShapeBank.check p041) 32 32 = true :=
  @audit_join _ 32 16 16 p041CheckedAt32 p041CheckedAt48

private theorem p041CheckedAt64Size32 : audit (ShapeBank.check p041) 64 32 = true :=
  @audit_join _ 64 16 16 p041CheckedAt64 p041CheckedAt80

private theorem p041CheckedAt96Size32 : audit (ShapeBank.check p041) 96 32 = true :=
  @audit_join _ 96 16 16 p041CheckedAt96 p041CheckedAt112

private theorem p041CheckedAt128Size32 : audit (ShapeBank.check p041) 128 32 = true :=
  @audit_join _ 128 16 16 p041CheckedAt128 p041CheckedAt144

private theorem p041CheckedAt160Size32 : audit (ShapeBank.check p041) 160 32 = true :=
  @audit_join _ 160 16 16 p041CheckedAt160 p041CheckedAt176

private theorem p041CheckedAt192Size32 : audit (ShapeBank.check p041) 192 32 = true :=
  @audit_join _ 192 16 16 p041CheckedAt192 p041CheckedAt208

private theorem p041CheckedAt224Size32 : audit (ShapeBank.check p041) 224 32 = true :=
  @audit_join _ 224 16 16 p041CheckedAt224 p041CheckedAt240

private theorem p041CheckedAt0Size64 : audit (ShapeBank.check p041) 0 64 = true :=
  @audit_join _ 0 32 32 p041CheckedAt0Size32 p041CheckedAt32Size32

private theorem p041CheckedAt64Size64 : audit (ShapeBank.check p041) 64 64 = true :=
  @audit_join _ 64 32 32 p041CheckedAt64Size32 p041CheckedAt96Size32

private theorem p041CheckedAt128Size64 : audit (ShapeBank.check p041) 128 64 = true :=
  @audit_join _ 128 32 32 p041CheckedAt128Size32 p041CheckedAt160Size32

private theorem p041CheckedAt192Size64 : audit (ShapeBank.check p041) 192 64 = true :=
  @audit_join _ 192 32 32 p041CheckedAt192Size32 p041CheckedAt224Size32

private theorem p041CheckedAt0Size128 : audit (ShapeBank.check p041) 0 128 = true :=
  @audit_join _ 0 64 64 p041CheckedAt0Size64 p041CheckedAt64Size64

private theorem p041CheckedAt128Size128 : audit (ShapeBank.check p041) 128 128 = true :=
  @audit_join _ 128 64 64 p041CheckedAt128Size64 p041CheckedAt192Size64

private theorem p041CheckedAt0Size256 : audit (ShapeBank.check p041) 0 256 = true :=
  @audit_join _ 0 128 128 p041CheckedAt0Size128 p041CheckedAt128Size128

theorem p041Checked : ShapeBank.Valid p041 256 :=
  fun i hi => audit_at p041CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p042CheckedAt0 : audit (ShapeBank.check p042) 0 16 = true := by decide +kernel

private theorem p042CheckedAt16 : audit (ShapeBank.check p042) 16 16 = true := by decide +kernel

private theorem p042CheckedAt32 : audit (ShapeBank.check p042) 32 16 = true := by decide +kernel

private theorem p042CheckedAt48 : audit (ShapeBank.check p042) 48 16 = true := by decide +kernel

private theorem p042CheckedAt64 : audit (ShapeBank.check p042) 64 16 = true := by decide +kernel

private theorem p042CheckedAt80 : audit (ShapeBank.check p042) 80 16 = true := by decide +kernel

private theorem p042CheckedAt96 : audit (ShapeBank.check p042) 96 16 = true := by decide +kernel

private theorem p042CheckedAt112 : audit (ShapeBank.check p042) 112 16 = true := by decide +kernel

private theorem p042CheckedAt128 : audit (ShapeBank.check p042) 128 16 = true := by decide +kernel

private theorem p042CheckedAt144 : audit (ShapeBank.check p042) 144 16 = true := by decide +kernel

private theorem p042CheckedAt160 : audit (ShapeBank.check p042) 160 16 = true := by decide +kernel

private theorem p042CheckedAt176 : audit (ShapeBank.check p042) 176 16 = true := by decide +kernel

private theorem p042CheckedAt192 : audit (ShapeBank.check p042) 192 16 = true := by decide +kernel

private theorem p042CheckedAt208 : audit (ShapeBank.check p042) 208 16 = true := by decide +kernel

private theorem p042CheckedAt224 : audit (ShapeBank.check p042) 224 16 = true := by decide +kernel

private theorem p042CheckedAt240 : audit (ShapeBank.check p042) 240 16 = true := by decide +kernel

private theorem p042CheckedAt0Size32 : audit (ShapeBank.check p042) 0 32 = true :=
  @audit_join _ 0 16 16 p042CheckedAt0 p042CheckedAt16

private theorem p042CheckedAt32Size32 : audit (ShapeBank.check p042) 32 32 = true :=
  @audit_join _ 32 16 16 p042CheckedAt32 p042CheckedAt48

private theorem p042CheckedAt64Size32 : audit (ShapeBank.check p042) 64 32 = true :=
  @audit_join _ 64 16 16 p042CheckedAt64 p042CheckedAt80

private theorem p042CheckedAt96Size32 : audit (ShapeBank.check p042) 96 32 = true :=
  @audit_join _ 96 16 16 p042CheckedAt96 p042CheckedAt112

private theorem p042CheckedAt128Size32 : audit (ShapeBank.check p042) 128 32 = true :=
  @audit_join _ 128 16 16 p042CheckedAt128 p042CheckedAt144

private theorem p042CheckedAt160Size32 : audit (ShapeBank.check p042) 160 32 = true :=
  @audit_join _ 160 16 16 p042CheckedAt160 p042CheckedAt176

private theorem p042CheckedAt192Size32 : audit (ShapeBank.check p042) 192 32 = true :=
  @audit_join _ 192 16 16 p042CheckedAt192 p042CheckedAt208

private theorem p042CheckedAt224Size32 : audit (ShapeBank.check p042) 224 32 = true :=
  @audit_join _ 224 16 16 p042CheckedAt224 p042CheckedAt240

private theorem p042CheckedAt0Size64 : audit (ShapeBank.check p042) 0 64 = true :=
  @audit_join _ 0 32 32 p042CheckedAt0Size32 p042CheckedAt32Size32

private theorem p042CheckedAt64Size64 : audit (ShapeBank.check p042) 64 64 = true :=
  @audit_join _ 64 32 32 p042CheckedAt64Size32 p042CheckedAt96Size32

private theorem p042CheckedAt128Size64 : audit (ShapeBank.check p042) 128 64 = true :=
  @audit_join _ 128 32 32 p042CheckedAt128Size32 p042CheckedAt160Size32

private theorem p042CheckedAt192Size64 : audit (ShapeBank.check p042) 192 64 = true :=
  @audit_join _ 192 32 32 p042CheckedAt192Size32 p042CheckedAt224Size32

private theorem p042CheckedAt0Size128 : audit (ShapeBank.check p042) 0 128 = true :=
  @audit_join _ 0 64 64 p042CheckedAt0Size64 p042CheckedAt64Size64

private theorem p042CheckedAt128Size128 : audit (ShapeBank.check p042) 128 128 = true :=
  @audit_join _ 128 64 64 p042CheckedAt128Size64 p042CheckedAt192Size64

private theorem p042CheckedAt0Size256 : audit (ShapeBank.check p042) 0 256 = true :=
  @audit_join _ 0 128 128 p042CheckedAt0Size128 p042CheckedAt128Size128

theorem p042Checked : ShapeBank.Valid p042 256 :=
  fun i hi => audit_at p042CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p043CheckedAt0 : audit (ShapeBank.check p043) 0 16 = true := by decide +kernel

private theorem p043CheckedAt16 : audit (ShapeBank.check p043) 16 16 = true := by decide +kernel

private theorem p043CheckedAt32 : audit (ShapeBank.check p043) 32 16 = true := by decide +kernel

private theorem p043CheckedAt48 : audit (ShapeBank.check p043) 48 16 = true := by decide +kernel

private theorem p043CheckedAt64 : audit (ShapeBank.check p043) 64 16 = true := by decide +kernel

private theorem p043CheckedAt80 : audit (ShapeBank.check p043) 80 16 = true := by decide +kernel

private theorem p043CheckedAt96 : audit (ShapeBank.check p043) 96 16 = true := by decide +kernel

private theorem p043CheckedAt112 : audit (ShapeBank.check p043) 112 16 = true := by decide +kernel

private theorem p043CheckedAt128 : audit (ShapeBank.check p043) 128 16 = true := by decide +kernel

private theorem p043CheckedAt144 : audit (ShapeBank.check p043) 144 16 = true := by decide +kernel

private theorem p043CheckedAt160 : audit (ShapeBank.check p043) 160 16 = true := by decide +kernel

private theorem p043CheckedAt176 : audit (ShapeBank.check p043) 176 16 = true := by decide +kernel

private theorem p043CheckedAt192 : audit (ShapeBank.check p043) 192 16 = true := by decide +kernel

private theorem p043CheckedAt208 : audit (ShapeBank.check p043) 208 16 = true := by decide +kernel

private theorem p043CheckedAt224 : audit (ShapeBank.check p043) 224 16 = true := by decide +kernel

private theorem p043CheckedAt240 : audit (ShapeBank.check p043) 240 16 = true := by decide +kernel

private theorem p043CheckedAt0Size32 : audit (ShapeBank.check p043) 0 32 = true :=
  @audit_join _ 0 16 16 p043CheckedAt0 p043CheckedAt16

private theorem p043CheckedAt32Size32 : audit (ShapeBank.check p043) 32 32 = true :=
  @audit_join _ 32 16 16 p043CheckedAt32 p043CheckedAt48

private theorem p043CheckedAt64Size32 : audit (ShapeBank.check p043) 64 32 = true :=
  @audit_join _ 64 16 16 p043CheckedAt64 p043CheckedAt80

private theorem p043CheckedAt96Size32 : audit (ShapeBank.check p043) 96 32 = true :=
  @audit_join _ 96 16 16 p043CheckedAt96 p043CheckedAt112

private theorem p043CheckedAt128Size32 : audit (ShapeBank.check p043) 128 32 = true :=
  @audit_join _ 128 16 16 p043CheckedAt128 p043CheckedAt144

private theorem p043CheckedAt160Size32 : audit (ShapeBank.check p043) 160 32 = true :=
  @audit_join _ 160 16 16 p043CheckedAt160 p043CheckedAt176

private theorem p043CheckedAt192Size32 : audit (ShapeBank.check p043) 192 32 = true :=
  @audit_join _ 192 16 16 p043CheckedAt192 p043CheckedAt208

private theorem p043CheckedAt224Size32 : audit (ShapeBank.check p043) 224 32 = true :=
  @audit_join _ 224 16 16 p043CheckedAt224 p043CheckedAt240

private theorem p043CheckedAt0Size64 : audit (ShapeBank.check p043) 0 64 = true :=
  @audit_join _ 0 32 32 p043CheckedAt0Size32 p043CheckedAt32Size32

private theorem p043CheckedAt64Size64 : audit (ShapeBank.check p043) 64 64 = true :=
  @audit_join _ 64 32 32 p043CheckedAt64Size32 p043CheckedAt96Size32

private theorem p043CheckedAt128Size64 : audit (ShapeBank.check p043) 128 64 = true :=
  @audit_join _ 128 32 32 p043CheckedAt128Size32 p043CheckedAt160Size32

private theorem p043CheckedAt192Size64 : audit (ShapeBank.check p043) 192 64 = true :=
  @audit_join _ 192 32 32 p043CheckedAt192Size32 p043CheckedAt224Size32

private theorem p043CheckedAt0Size128 : audit (ShapeBank.check p043) 0 128 = true :=
  @audit_join _ 0 64 64 p043CheckedAt0Size64 p043CheckedAt64Size64

private theorem p043CheckedAt128Size128 : audit (ShapeBank.check p043) 128 128 = true :=
  @audit_join _ 128 64 64 p043CheckedAt128Size64 p043CheckedAt192Size64

private theorem p043CheckedAt0Size256 : audit (ShapeBank.check p043) 0 256 = true :=
  @audit_join _ 0 128 128 p043CheckedAt0Size128 p043CheckedAt128Size128

theorem p043Checked : ShapeBank.Valid p043 256 :=
  fun i hi => audit_at p043CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
