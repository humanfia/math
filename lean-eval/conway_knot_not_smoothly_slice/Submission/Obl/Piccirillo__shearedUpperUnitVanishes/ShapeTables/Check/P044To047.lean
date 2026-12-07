-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P044To047.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P044To047

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p044CheckedAt0 : audit (ShapeBank.check p044) 0 16 = true := by decide +kernel

private theorem p044CheckedAt16 : audit (ShapeBank.check p044) 16 16 = true := by decide +kernel

private theorem p044CheckedAt32 : audit (ShapeBank.check p044) 32 16 = true := by decide +kernel

private theorem p044CheckedAt48 : audit (ShapeBank.check p044) 48 16 = true := by decide +kernel

private theorem p044CheckedAt64 : audit (ShapeBank.check p044) 64 16 = true := by decide +kernel

private theorem p044CheckedAt80 : audit (ShapeBank.check p044) 80 16 = true := by decide +kernel

private theorem p044CheckedAt96 : audit (ShapeBank.check p044) 96 16 = true := by decide +kernel

private theorem p044CheckedAt112 : audit (ShapeBank.check p044) 112 16 = true := by decide +kernel

private theorem p044CheckedAt128 : audit (ShapeBank.check p044) 128 16 = true := by decide +kernel

private theorem p044CheckedAt144 : audit (ShapeBank.check p044) 144 16 = true := by decide +kernel

private theorem p044CheckedAt160 : audit (ShapeBank.check p044) 160 16 = true := by decide +kernel

private theorem p044CheckedAt176 : audit (ShapeBank.check p044) 176 16 = true := by decide +kernel

private theorem p044CheckedAt192 : audit (ShapeBank.check p044) 192 16 = true := by decide +kernel

private theorem p044CheckedAt208 : audit (ShapeBank.check p044) 208 16 = true := by decide +kernel

private theorem p044CheckedAt224 : audit (ShapeBank.check p044) 224 16 = true := by decide +kernel

private theorem p044CheckedAt240 : audit (ShapeBank.check p044) 240 16 = true := by decide +kernel

private theorem p044CheckedAt0Size32 : audit (ShapeBank.check p044) 0 32 = true :=
  @audit_join _ 0 16 16 p044CheckedAt0 p044CheckedAt16

private theorem p044CheckedAt32Size32 : audit (ShapeBank.check p044) 32 32 = true :=
  @audit_join _ 32 16 16 p044CheckedAt32 p044CheckedAt48

private theorem p044CheckedAt64Size32 : audit (ShapeBank.check p044) 64 32 = true :=
  @audit_join _ 64 16 16 p044CheckedAt64 p044CheckedAt80

private theorem p044CheckedAt96Size32 : audit (ShapeBank.check p044) 96 32 = true :=
  @audit_join _ 96 16 16 p044CheckedAt96 p044CheckedAt112

private theorem p044CheckedAt128Size32 : audit (ShapeBank.check p044) 128 32 = true :=
  @audit_join _ 128 16 16 p044CheckedAt128 p044CheckedAt144

private theorem p044CheckedAt160Size32 : audit (ShapeBank.check p044) 160 32 = true :=
  @audit_join _ 160 16 16 p044CheckedAt160 p044CheckedAt176

private theorem p044CheckedAt192Size32 : audit (ShapeBank.check p044) 192 32 = true :=
  @audit_join _ 192 16 16 p044CheckedAt192 p044CheckedAt208

private theorem p044CheckedAt224Size32 : audit (ShapeBank.check p044) 224 32 = true :=
  @audit_join _ 224 16 16 p044CheckedAt224 p044CheckedAt240

private theorem p044CheckedAt0Size64 : audit (ShapeBank.check p044) 0 64 = true :=
  @audit_join _ 0 32 32 p044CheckedAt0Size32 p044CheckedAt32Size32

private theorem p044CheckedAt64Size64 : audit (ShapeBank.check p044) 64 64 = true :=
  @audit_join _ 64 32 32 p044CheckedAt64Size32 p044CheckedAt96Size32

private theorem p044CheckedAt128Size64 : audit (ShapeBank.check p044) 128 64 = true :=
  @audit_join _ 128 32 32 p044CheckedAt128Size32 p044CheckedAt160Size32

private theorem p044CheckedAt192Size64 : audit (ShapeBank.check p044) 192 64 = true :=
  @audit_join _ 192 32 32 p044CheckedAt192Size32 p044CheckedAt224Size32

private theorem p044CheckedAt0Size128 : audit (ShapeBank.check p044) 0 128 = true :=
  @audit_join _ 0 64 64 p044CheckedAt0Size64 p044CheckedAt64Size64

private theorem p044CheckedAt128Size128 : audit (ShapeBank.check p044) 128 128 = true :=
  @audit_join _ 128 64 64 p044CheckedAt128Size64 p044CheckedAt192Size64

private theorem p044CheckedAt0Size256 : audit (ShapeBank.check p044) 0 256 = true :=
  @audit_join _ 0 128 128 p044CheckedAt0Size128 p044CheckedAt128Size128

theorem p044Checked : ShapeBank.Valid p044 256 :=
  fun i hi => audit_at p044CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p045CheckedAt0 : audit (ShapeBank.check p045) 0 16 = true := by decide +kernel

private theorem p045CheckedAt16 : audit (ShapeBank.check p045) 16 16 = true := by decide +kernel

private theorem p045CheckedAt32 : audit (ShapeBank.check p045) 32 16 = true := by decide +kernel

private theorem p045CheckedAt48 : audit (ShapeBank.check p045) 48 16 = true := by decide +kernel

private theorem p045CheckedAt64 : audit (ShapeBank.check p045) 64 16 = true := by decide +kernel

private theorem p045CheckedAt80 : audit (ShapeBank.check p045) 80 16 = true := by decide +kernel

private theorem p045CheckedAt96 : audit (ShapeBank.check p045) 96 16 = true := by decide +kernel

private theorem p045CheckedAt112 : audit (ShapeBank.check p045) 112 16 = true := by decide +kernel

private theorem p045CheckedAt128 : audit (ShapeBank.check p045) 128 16 = true := by decide +kernel

private theorem p045CheckedAt144 : audit (ShapeBank.check p045) 144 16 = true := by decide +kernel

private theorem p045CheckedAt160 : audit (ShapeBank.check p045) 160 16 = true := by decide +kernel

private theorem p045CheckedAt176 : audit (ShapeBank.check p045) 176 16 = true := by decide +kernel

private theorem p045CheckedAt192 : audit (ShapeBank.check p045) 192 16 = true := by decide +kernel

private theorem p045CheckedAt208 : audit (ShapeBank.check p045) 208 16 = true := by decide +kernel

private theorem p045CheckedAt224 : audit (ShapeBank.check p045) 224 16 = true := by decide +kernel

private theorem p045CheckedAt240 : audit (ShapeBank.check p045) 240 16 = true := by decide +kernel

private theorem p045CheckedAt0Size32 : audit (ShapeBank.check p045) 0 32 = true :=
  @audit_join _ 0 16 16 p045CheckedAt0 p045CheckedAt16

private theorem p045CheckedAt32Size32 : audit (ShapeBank.check p045) 32 32 = true :=
  @audit_join _ 32 16 16 p045CheckedAt32 p045CheckedAt48

private theorem p045CheckedAt64Size32 : audit (ShapeBank.check p045) 64 32 = true :=
  @audit_join _ 64 16 16 p045CheckedAt64 p045CheckedAt80

private theorem p045CheckedAt96Size32 : audit (ShapeBank.check p045) 96 32 = true :=
  @audit_join _ 96 16 16 p045CheckedAt96 p045CheckedAt112

private theorem p045CheckedAt128Size32 : audit (ShapeBank.check p045) 128 32 = true :=
  @audit_join _ 128 16 16 p045CheckedAt128 p045CheckedAt144

private theorem p045CheckedAt160Size32 : audit (ShapeBank.check p045) 160 32 = true :=
  @audit_join _ 160 16 16 p045CheckedAt160 p045CheckedAt176

private theorem p045CheckedAt192Size32 : audit (ShapeBank.check p045) 192 32 = true :=
  @audit_join _ 192 16 16 p045CheckedAt192 p045CheckedAt208

private theorem p045CheckedAt224Size32 : audit (ShapeBank.check p045) 224 32 = true :=
  @audit_join _ 224 16 16 p045CheckedAt224 p045CheckedAt240

private theorem p045CheckedAt0Size64 : audit (ShapeBank.check p045) 0 64 = true :=
  @audit_join _ 0 32 32 p045CheckedAt0Size32 p045CheckedAt32Size32

private theorem p045CheckedAt64Size64 : audit (ShapeBank.check p045) 64 64 = true :=
  @audit_join _ 64 32 32 p045CheckedAt64Size32 p045CheckedAt96Size32

private theorem p045CheckedAt128Size64 : audit (ShapeBank.check p045) 128 64 = true :=
  @audit_join _ 128 32 32 p045CheckedAt128Size32 p045CheckedAt160Size32

private theorem p045CheckedAt192Size64 : audit (ShapeBank.check p045) 192 64 = true :=
  @audit_join _ 192 32 32 p045CheckedAt192Size32 p045CheckedAt224Size32

private theorem p045CheckedAt0Size128 : audit (ShapeBank.check p045) 0 128 = true :=
  @audit_join _ 0 64 64 p045CheckedAt0Size64 p045CheckedAt64Size64

private theorem p045CheckedAt128Size128 : audit (ShapeBank.check p045) 128 128 = true :=
  @audit_join _ 128 64 64 p045CheckedAt128Size64 p045CheckedAt192Size64

private theorem p045CheckedAt0Size256 : audit (ShapeBank.check p045) 0 256 = true :=
  @audit_join _ 0 128 128 p045CheckedAt0Size128 p045CheckedAt128Size128

theorem p045Checked : ShapeBank.Valid p045 256 :=
  fun i hi => audit_at p045CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p046CheckedAt0 : audit (ShapeBank.check p046) 0 16 = true := by decide +kernel

private theorem p046CheckedAt16 : audit (ShapeBank.check p046) 16 16 = true := by decide +kernel

private theorem p046CheckedAt32 : audit (ShapeBank.check p046) 32 16 = true := by decide +kernel

private theorem p046CheckedAt48 : audit (ShapeBank.check p046) 48 16 = true := by decide +kernel

private theorem p046CheckedAt64 : audit (ShapeBank.check p046) 64 16 = true := by decide +kernel

private theorem p046CheckedAt80 : audit (ShapeBank.check p046) 80 16 = true := by decide +kernel

private theorem p046CheckedAt96 : audit (ShapeBank.check p046) 96 16 = true := by decide +kernel

private theorem p046CheckedAt112 : audit (ShapeBank.check p046) 112 16 = true := by decide +kernel

private theorem p046CheckedAt128 : audit (ShapeBank.check p046) 128 16 = true := by decide +kernel

private theorem p046CheckedAt144 : audit (ShapeBank.check p046) 144 16 = true := by decide +kernel

private theorem p046CheckedAt160 : audit (ShapeBank.check p046) 160 16 = true := by decide +kernel

private theorem p046CheckedAt176 : audit (ShapeBank.check p046) 176 16 = true := by decide +kernel

private theorem p046CheckedAt192 : audit (ShapeBank.check p046) 192 16 = true := by decide +kernel

private theorem p046CheckedAt208 : audit (ShapeBank.check p046) 208 16 = true := by decide +kernel

private theorem p046CheckedAt224 : audit (ShapeBank.check p046) 224 16 = true := by decide +kernel

private theorem p046CheckedAt240 : audit (ShapeBank.check p046) 240 16 = true := by decide +kernel

private theorem p046CheckedAt0Size32 : audit (ShapeBank.check p046) 0 32 = true :=
  @audit_join _ 0 16 16 p046CheckedAt0 p046CheckedAt16

private theorem p046CheckedAt32Size32 : audit (ShapeBank.check p046) 32 32 = true :=
  @audit_join _ 32 16 16 p046CheckedAt32 p046CheckedAt48

private theorem p046CheckedAt64Size32 : audit (ShapeBank.check p046) 64 32 = true :=
  @audit_join _ 64 16 16 p046CheckedAt64 p046CheckedAt80

private theorem p046CheckedAt96Size32 : audit (ShapeBank.check p046) 96 32 = true :=
  @audit_join _ 96 16 16 p046CheckedAt96 p046CheckedAt112

private theorem p046CheckedAt128Size32 : audit (ShapeBank.check p046) 128 32 = true :=
  @audit_join _ 128 16 16 p046CheckedAt128 p046CheckedAt144

private theorem p046CheckedAt160Size32 : audit (ShapeBank.check p046) 160 32 = true :=
  @audit_join _ 160 16 16 p046CheckedAt160 p046CheckedAt176

private theorem p046CheckedAt192Size32 : audit (ShapeBank.check p046) 192 32 = true :=
  @audit_join _ 192 16 16 p046CheckedAt192 p046CheckedAt208

private theorem p046CheckedAt224Size32 : audit (ShapeBank.check p046) 224 32 = true :=
  @audit_join _ 224 16 16 p046CheckedAt224 p046CheckedAt240

private theorem p046CheckedAt0Size64 : audit (ShapeBank.check p046) 0 64 = true :=
  @audit_join _ 0 32 32 p046CheckedAt0Size32 p046CheckedAt32Size32

private theorem p046CheckedAt64Size64 : audit (ShapeBank.check p046) 64 64 = true :=
  @audit_join _ 64 32 32 p046CheckedAt64Size32 p046CheckedAt96Size32

private theorem p046CheckedAt128Size64 : audit (ShapeBank.check p046) 128 64 = true :=
  @audit_join _ 128 32 32 p046CheckedAt128Size32 p046CheckedAt160Size32

private theorem p046CheckedAt192Size64 : audit (ShapeBank.check p046) 192 64 = true :=
  @audit_join _ 192 32 32 p046CheckedAt192Size32 p046CheckedAt224Size32

private theorem p046CheckedAt0Size128 : audit (ShapeBank.check p046) 0 128 = true :=
  @audit_join _ 0 64 64 p046CheckedAt0Size64 p046CheckedAt64Size64

private theorem p046CheckedAt128Size128 : audit (ShapeBank.check p046) 128 128 = true :=
  @audit_join _ 128 64 64 p046CheckedAt128Size64 p046CheckedAt192Size64

private theorem p046CheckedAt0Size256 : audit (ShapeBank.check p046) 0 256 = true :=
  @audit_join _ 0 128 128 p046CheckedAt0Size128 p046CheckedAt128Size128

theorem p046Checked : ShapeBank.Valid p046 256 :=
  fun i hi => audit_at p046CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p047CheckedAt0 : audit (ShapeBank.check p047) 0 16 = true := by decide +kernel

private theorem p047CheckedAt16 : audit (ShapeBank.check p047) 16 16 = true := by decide +kernel

private theorem p047CheckedAt32 : audit (ShapeBank.check p047) 32 16 = true := by decide +kernel

private theorem p047CheckedAt48 : audit (ShapeBank.check p047) 48 16 = true := by decide +kernel

private theorem p047CheckedAt64 : audit (ShapeBank.check p047) 64 16 = true := by decide +kernel

private theorem p047CheckedAt80 : audit (ShapeBank.check p047) 80 16 = true := by decide +kernel

private theorem p047CheckedAt96 : audit (ShapeBank.check p047) 96 16 = true := by decide +kernel

private theorem p047CheckedAt112 : audit (ShapeBank.check p047) 112 16 = true := by decide +kernel

private theorem p047CheckedAt128 : audit (ShapeBank.check p047) 128 16 = true := by decide +kernel

private theorem p047CheckedAt144 : audit (ShapeBank.check p047) 144 16 = true := by decide +kernel

private theorem p047CheckedAt160 : audit (ShapeBank.check p047) 160 16 = true := by decide +kernel

private theorem p047CheckedAt176 : audit (ShapeBank.check p047) 176 16 = true := by decide +kernel

private theorem p047CheckedAt192 : audit (ShapeBank.check p047) 192 16 = true := by decide +kernel

private theorem p047CheckedAt208 : audit (ShapeBank.check p047) 208 16 = true := by decide +kernel

private theorem p047CheckedAt224 : audit (ShapeBank.check p047) 224 16 = true := by decide +kernel

private theorem p047CheckedAt240 : audit (ShapeBank.check p047) 240 16 = true := by decide +kernel

private theorem p047CheckedAt0Size32 : audit (ShapeBank.check p047) 0 32 = true :=
  @audit_join _ 0 16 16 p047CheckedAt0 p047CheckedAt16

private theorem p047CheckedAt32Size32 : audit (ShapeBank.check p047) 32 32 = true :=
  @audit_join _ 32 16 16 p047CheckedAt32 p047CheckedAt48

private theorem p047CheckedAt64Size32 : audit (ShapeBank.check p047) 64 32 = true :=
  @audit_join _ 64 16 16 p047CheckedAt64 p047CheckedAt80

private theorem p047CheckedAt96Size32 : audit (ShapeBank.check p047) 96 32 = true :=
  @audit_join _ 96 16 16 p047CheckedAt96 p047CheckedAt112

private theorem p047CheckedAt128Size32 : audit (ShapeBank.check p047) 128 32 = true :=
  @audit_join _ 128 16 16 p047CheckedAt128 p047CheckedAt144

private theorem p047CheckedAt160Size32 : audit (ShapeBank.check p047) 160 32 = true :=
  @audit_join _ 160 16 16 p047CheckedAt160 p047CheckedAt176

private theorem p047CheckedAt192Size32 : audit (ShapeBank.check p047) 192 32 = true :=
  @audit_join _ 192 16 16 p047CheckedAt192 p047CheckedAt208

private theorem p047CheckedAt224Size32 : audit (ShapeBank.check p047) 224 32 = true :=
  @audit_join _ 224 16 16 p047CheckedAt224 p047CheckedAt240

private theorem p047CheckedAt0Size64 : audit (ShapeBank.check p047) 0 64 = true :=
  @audit_join _ 0 32 32 p047CheckedAt0Size32 p047CheckedAt32Size32

private theorem p047CheckedAt64Size64 : audit (ShapeBank.check p047) 64 64 = true :=
  @audit_join _ 64 32 32 p047CheckedAt64Size32 p047CheckedAt96Size32

private theorem p047CheckedAt128Size64 : audit (ShapeBank.check p047) 128 64 = true :=
  @audit_join _ 128 32 32 p047CheckedAt128Size32 p047CheckedAt160Size32

private theorem p047CheckedAt192Size64 : audit (ShapeBank.check p047) 192 64 = true :=
  @audit_join _ 192 32 32 p047CheckedAt192Size32 p047CheckedAt224Size32

private theorem p047CheckedAt0Size128 : audit (ShapeBank.check p047) 0 128 = true :=
  @audit_join _ 0 64 64 p047CheckedAt0Size64 p047CheckedAt64Size64

private theorem p047CheckedAt128Size128 : audit (ShapeBank.check p047) 128 128 = true :=
  @audit_join _ 128 64 64 p047CheckedAt128Size64 p047CheckedAt192Size64

private theorem p047CheckedAt0Size256 : audit (ShapeBank.check p047) 0 256 = true :=
  @audit_join _ 0 128 128 p047CheckedAt0Size128 p047CheckedAt128Size128

theorem p047Checked : ShapeBank.Valid p047 256 :=
  fun i hi => audit_at p047CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
