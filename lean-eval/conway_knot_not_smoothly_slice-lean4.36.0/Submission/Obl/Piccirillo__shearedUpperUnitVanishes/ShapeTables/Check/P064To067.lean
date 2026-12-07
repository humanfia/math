-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P064To067.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P064To067

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p064CheckedAt0 : audit (ShapeBank.check p064) 0 16 = true := by decide +kernel

private theorem p064CheckedAt16 : audit (ShapeBank.check p064) 16 16 = true := by decide +kernel

private theorem p064CheckedAt32 : audit (ShapeBank.check p064) 32 16 = true := by decide +kernel

private theorem p064CheckedAt48 : audit (ShapeBank.check p064) 48 16 = true := by decide +kernel

private theorem p064CheckedAt64 : audit (ShapeBank.check p064) 64 16 = true := by decide +kernel

private theorem p064CheckedAt80 : audit (ShapeBank.check p064) 80 16 = true := by decide +kernel

private theorem p064CheckedAt96 : audit (ShapeBank.check p064) 96 16 = true := by decide +kernel

private theorem p064CheckedAt112 : audit (ShapeBank.check p064) 112 16 = true := by decide +kernel

private theorem p064CheckedAt128 : audit (ShapeBank.check p064) 128 16 = true := by decide +kernel

private theorem p064CheckedAt144 : audit (ShapeBank.check p064) 144 16 = true := by decide +kernel

private theorem p064CheckedAt160 : audit (ShapeBank.check p064) 160 16 = true := by decide +kernel

private theorem p064CheckedAt176 : audit (ShapeBank.check p064) 176 16 = true := by decide +kernel

private theorem p064CheckedAt192 : audit (ShapeBank.check p064) 192 16 = true := by decide +kernel

private theorem p064CheckedAt208 : audit (ShapeBank.check p064) 208 16 = true := by decide +kernel

private theorem p064CheckedAt224 : audit (ShapeBank.check p064) 224 16 = true := by decide +kernel

private theorem p064CheckedAt240 : audit (ShapeBank.check p064) 240 16 = true := by decide +kernel

private theorem p064CheckedAt0Size32 : audit (ShapeBank.check p064) 0 32 = true :=
  @audit_join _ 0 16 16 p064CheckedAt0 p064CheckedAt16

private theorem p064CheckedAt32Size32 : audit (ShapeBank.check p064) 32 32 = true :=
  @audit_join _ 32 16 16 p064CheckedAt32 p064CheckedAt48

private theorem p064CheckedAt64Size32 : audit (ShapeBank.check p064) 64 32 = true :=
  @audit_join _ 64 16 16 p064CheckedAt64 p064CheckedAt80

private theorem p064CheckedAt96Size32 : audit (ShapeBank.check p064) 96 32 = true :=
  @audit_join _ 96 16 16 p064CheckedAt96 p064CheckedAt112

private theorem p064CheckedAt128Size32 : audit (ShapeBank.check p064) 128 32 = true :=
  @audit_join _ 128 16 16 p064CheckedAt128 p064CheckedAt144

private theorem p064CheckedAt160Size32 : audit (ShapeBank.check p064) 160 32 = true :=
  @audit_join _ 160 16 16 p064CheckedAt160 p064CheckedAt176

private theorem p064CheckedAt192Size32 : audit (ShapeBank.check p064) 192 32 = true :=
  @audit_join _ 192 16 16 p064CheckedAt192 p064CheckedAt208

private theorem p064CheckedAt224Size32 : audit (ShapeBank.check p064) 224 32 = true :=
  @audit_join _ 224 16 16 p064CheckedAt224 p064CheckedAt240

private theorem p064CheckedAt0Size64 : audit (ShapeBank.check p064) 0 64 = true :=
  @audit_join _ 0 32 32 p064CheckedAt0Size32 p064CheckedAt32Size32

private theorem p064CheckedAt64Size64 : audit (ShapeBank.check p064) 64 64 = true :=
  @audit_join _ 64 32 32 p064CheckedAt64Size32 p064CheckedAt96Size32

private theorem p064CheckedAt128Size64 : audit (ShapeBank.check p064) 128 64 = true :=
  @audit_join _ 128 32 32 p064CheckedAt128Size32 p064CheckedAt160Size32

private theorem p064CheckedAt192Size64 : audit (ShapeBank.check p064) 192 64 = true :=
  @audit_join _ 192 32 32 p064CheckedAt192Size32 p064CheckedAt224Size32

private theorem p064CheckedAt0Size128 : audit (ShapeBank.check p064) 0 128 = true :=
  @audit_join _ 0 64 64 p064CheckedAt0Size64 p064CheckedAt64Size64

private theorem p064CheckedAt128Size128 : audit (ShapeBank.check p064) 128 128 = true :=
  @audit_join _ 128 64 64 p064CheckedAt128Size64 p064CheckedAt192Size64

private theorem p064CheckedAt0Size256 : audit (ShapeBank.check p064) 0 256 = true :=
  @audit_join _ 0 128 128 p064CheckedAt0Size128 p064CheckedAt128Size128

theorem p064Checked : ShapeBank.Valid p064 256 :=
  fun i hi => audit_at p064CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p065CheckedAt0 : audit (ShapeBank.check p065) 0 16 = true := by decide +kernel

private theorem p065CheckedAt16 : audit (ShapeBank.check p065) 16 16 = true := by decide +kernel

private theorem p065CheckedAt32 : audit (ShapeBank.check p065) 32 16 = true := by decide +kernel

private theorem p065CheckedAt48 : audit (ShapeBank.check p065) 48 16 = true := by decide +kernel

private theorem p065CheckedAt64 : audit (ShapeBank.check p065) 64 16 = true := by decide +kernel

private theorem p065CheckedAt80 : audit (ShapeBank.check p065) 80 16 = true := by decide +kernel

private theorem p065CheckedAt96 : audit (ShapeBank.check p065) 96 16 = true := by decide +kernel

private theorem p065CheckedAt112 : audit (ShapeBank.check p065) 112 16 = true := by decide +kernel

private theorem p065CheckedAt128 : audit (ShapeBank.check p065) 128 16 = true := by decide +kernel

private theorem p065CheckedAt144 : audit (ShapeBank.check p065) 144 16 = true := by decide +kernel

private theorem p065CheckedAt160 : audit (ShapeBank.check p065) 160 16 = true := by decide +kernel

private theorem p065CheckedAt176 : audit (ShapeBank.check p065) 176 16 = true := by decide +kernel

private theorem p065CheckedAt192 : audit (ShapeBank.check p065) 192 16 = true := by decide +kernel

private theorem p065CheckedAt208 : audit (ShapeBank.check p065) 208 16 = true := by decide +kernel

private theorem p065CheckedAt224 : audit (ShapeBank.check p065) 224 16 = true := by decide +kernel

private theorem p065CheckedAt240 : audit (ShapeBank.check p065) 240 16 = true := by decide +kernel

private theorem p065CheckedAt0Size32 : audit (ShapeBank.check p065) 0 32 = true :=
  @audit_join _ 0 16 16 p065CheckedAt0 p065CheckedAt16

private theorem p065CheckedAt32Size32 : audit (ShapeBank.check p065) 32 32 = true :=
  @audit_join _ 32 16 16 p065CheckedAt32 p065CheckedAt48

private theorem p065CheckedAt64Size32 : audit (ShapeBank.check p065) 64 32 = true :=
  @audit_join _ 64 16 16 p065CheckedAt64 p065CheckedAt80

private theorem p065CheckedAt96Size32 : audit (ShapeBank.check p065) 96 32 = true :=
  @audit_join _ 96 16 16 p065CheckedAt96 p065CheckedAt112

private theorem p065CheckedAt128Size32 : audit (ShapeBank.check p065) 128 32 = true :=
  @audit_join _ 128 16 16 p065CheckedAt128 p065CheckedAt144

private theorem p065CheckedAt160Size32 : audit (ShapeBank.check p065) 160 32 = true :=
  @audit_join _ 160 16 16 p065CheckedAt160 p065CheckedAt176

private theorem p065CheckedAt192Size32 : audit (ShapeBank.check p065) 192 32 = true :=
  @audit_join _ 192 16 16 p065CheckedAt192 p065CheckedAt208

private theorem p065CheckedAt224Size32 : audit (ShapeBank.check p065) 224 32 = true :=
  @audit_join _ 224 16 16 p065CheckedAt224 p065CheckedAt240

private theorem p065CheckedAt0Size64 : audit (ShapeBank.check p065) 0 64 = true :=
  @audit_join _ 0 32 32 p065CheckedAt0Size32 p065CheckedAt32Size32

private theorem p065CheckedAt64Size64 : audit (ShapeBank.check p065) 64 64 = true :=
  @audit_join _ 64 32 32 p065CheckedAt64Size32 p065CheckedAt96Size32

private theorem p065CheckedAt128Size64 : audit (ShapeBank.check p065) 128 64 = true :=
  @audit_join _ 128 32 32 p065CheckedAt128Size32 p065CheckedAt160Size32

private theorem p065CheckedAt192Size64 : audit (ShapeBank.check p065) 192 64 = true :=
  @audit_join _ 192 32 32 p065CheckedAt192Size32 p065CheckedAt224Size32

private theorem p065CheckedAt0Size128 : audit (ShapeBank.check p065) 0 128 = true :=
  @audit_join _ 0 64 64 p065CheckedAt0Size64 p065CheckedAt64Size64

private theorem p065CheckedAt128Size128 : audit (ShapeBank.check p065) 128 128 = true :=
  @audit_join _ 128 64 64 p065CheckedAt128Size64 p065CheckedAt192Size64

private theorem p065CheckedAt0Size256 : audit (ShapeBank.check p065) 0 256 = true :=
  @audit_join _ 0 128 128 p065CheckedAt0Size128 p065CheckedAt128Size128

theorem p065Checked : ShapeBank.Valid p065 256 :=
  fun i hi => audit_at p065CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p066CheckedAt0 : audit (ShapeBank.check p066) 0 16 = true := by decide +kernel

private theorem p066CheckedAt16 : audit (ShapeBank.check p066) 16 16 = true := by decide +kernel

private theorem p066CheckedAt32 : audit (ShapeBank.check p066) 32 16 = true := by decide +kernel

private theorem p066CheckedAt48 : audit (ShapeBank.check p066) 48 16 = true := by decide +kernel

private theorem p066CheckedAt64 : audit (ShapeBank.check p066) 64 16 = true := by decide +kernel

private theorem p066CheckedAt80 : audit (ShapeBank.check p066) 80 16 = true := by decide +kernel

private theorem p066CheckedAt96 : audit (ShapeBank.check p066) 96 16 = true := by decide +kernel

private theorem p066CheckedAt112 : audit (ShapeBank.check p066) 112 16 = true := by decide +kernel

private theorem p066CheckedAt128 : audit (ShapeBank.check p066) 128 16 = true := by decide +kernel

private theorem p066CheckedAt144 : audit (ShapeBank.check p066) 144 16 = true := by decide +kernel

private theorem p066CheckedAt160 : audit (ShapeBank.check p066) 160 16 = true := by decide +kernel

private theorem p066CheckedAt176 : audit (ShapeBank.check p066) 176 16 = true := by decide +kernel

private theorem p066CheckedAt192 : audit (ShapeBank.check p066) 192 16 = true := by decide +kernel

private theorem p066CheckedAt208 : audit (ShapeBank.check p066) 208 16 = true := by decide +kernel

private theorem p066CheckedAt224 : audit (ShapeBank.check p066) 224 16 = true := by decide +kernel

private theorem p066CheckedAt240 : audit (ShapeBank.check p066) 240 16 = true := by decide +kernel

private theorem p066CheckedAt0Size32 : audit (ShapeBank.check p066) 0 32 = true :=
  @audit_join _ 0 16 16 p066CheckedAt0 p066CheckedAt16

private theorem p066CheckedAt32Size32 : audit (ShapeBank.check p066) 32 32 = true :=
  @audit_join _ 32 16 16 p066CheckedAt32 p066CheckedAt48

private theorem p066CheckedAt64Size32 : audit (ShapeBank.check p066) 64 32 = true :=
  @audit_join _ 64 16 16 p066CheckedAt64 p066CheckedAt80

private theorem p066CheckedAt96Size32 : audit (ShapeBank.check p066) 96 32 = true :=
  @audit_join _ 96 16 16 p066CheckedAt96 p066CheckedAt112

private theorem p066CheckedAt128Size32 : audit (ShapeBank.check p066) 128 32 = true :=
  @audit_join _ 128 16 16 p066CheckedAt128 p066CheckedAt144

private theorem p066CheckedAt160Size32 : audit (ShapeBank.check p066) 160 32 = true :=
  @audit_join _ 160 16 16 p066CheckedAt160 p066CheckedAt176

private theorem p066CheckedAt192Size32 : audit (ShapeBank.check p066) 192 32 = true :=
  @audit_join _ 192 16 16 p066CheckedAt192 p066CheckedAt208

private theorem p066CheckedAt224Size32 : audit (ShapeBank.check p066) 224 32 = true :=
  @audit_join _ 224 16 16 p066CheckedAt224 p066CheckedAt240

private theorem p066CheckedAt0Size64 : audit (ShapeBank.check p066) 0 64 = true :=
  @audit_join _ 0 32 32 p066CheckedAt0Size32 p066CheckedAt32Size32

private theorem p066CheckedAt64Size64 : audit (ShapeBank.check p066) 64 64 = true :=
  @audit_join _ 64 32 32 p066CheckedAt64Size32 p066CheckedAt96Size32

private theorem p066CheckedAt128Size64 : audit (ShapeBank.check p066) 128 64 = true :=
  @audit_join _ 128 32 32 p066CheckedAt128Size32 p066CheckedAt160Size32

private theorem p066CheckedAt192Size64 : audit (ShapeBank.check p066) 192 64 = true :=
  @audit_join _ 192 32 32 p066CheckedAt192Size32 p066CheckedAt224Size32

private theorem p066CheckedAt0Size128 : audit (ShapeBank.check p066) 0 128 = true :=
  @audit_join _ 0 64 64 p066CheckedAt0Size64 p066CheckedAt64Size64

private theorem p066CheckedAt128Size128 : audit (ShapeBank.check p066) 128 128 = true :=
  @audit_join _ 128 64 64 p066CheckedAt128Size64 p066CheckedAt192Size64

private theorem p066CheckedAt0Size256 : audit (ShapeBank.check p066) 0 256 = true :=
  @audit_join _ 0 128 128 p066CheckedAt0Size128 p066CheckedAt128Size128

theorem p066Checked : ShapeBank.Valid p066 256 :=
  fun i hi => audit_at p066CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p067CheckedAt0 : audit (ShapeBank.check p067) 0 16 = true := by decide +kernel

private theorem p067CheckedAt16 : audit (ShapeBank.check p067) 16 16 = true := by decide +kernel

private theorem p067CheckedAt32 : audit (ShapeBank.check p067) 32 16 = true := by decide +kernel

private theorem p067CheckedAt48 : audit (ShapeBank.check p067) 48 16 = true := by decide +kernel

private theorem p067CheckedAt64 : audit (ShapeBank.check p067) 64 16 = true := by decide +kernel

private theorem p067CheckedAt80 : audit (ShapeBank.check p067) 80 16 = true := by decide +kernel

private theorem p067CheckedAt96 : audit (ShapeBank.check p067) 96 16 = true := by decide +kernel

private theorem p067CheckedAt112 : audit (ShapeBank.check p067) 112 16 = true := by decide +kernel

private theorem p067CheckedAt128 : audit (ShapeBank.check p067) 128 16 = true := by decide +kernel

private theorem p067CheckedAt144 : audit (ShapeBank.check p067) 144 16 = true := by decide +kernel

private theorem p067CheckedAt160 : audit (ShapeBank.check p067) 160 16 = true := by decide +kernel

private theorem p067CheckedAt176 : audit (ShapeBank.check p067) 176 16 = true := by decide +kernel

private theorem p067CheckedAt192 : audit (ShapeBank.check p067) 192 16 = true := by decide +kernel

private theorem p067CheckedAt208 : audit (ShapeBank.check p067) 208 16 = true := by decide +kernel

private theorem p067CheckedAt224 : audit (ShapeBank.check p067) 224 16 = true := by decide +kernel

private theorem p067CheckedAt240 : audit (ShapeBank.check p067) 240 16 = true := by decide +kernel

private theorem p067CheckedAt0Size32 : audit (ShapeBank.check p067) 0 32 = true :=
  @audit_join _ 0 16 16 p067CheckedAt0 p067CheckedAt16

private theorem p067CheckedAt32Size32 : audit (ShapeBank.check p067) 32 32 = true :=
  @audit_join _ 32 16 16 p067CheckedAt32 p067CheckedAt48

private theorem p067CheckedAt64Size32 : audit (ShapeBank.check p067) 64 32 = true :=
  @audit_join _ 64 16 16 p067CheckedAt64 p067CheckedAt80

private theorem p067CheckedAt96Size32 : audit (ShapeBank.check p067) 96 32 = true :=
  @audit_join _ 96 16 16 p067CheckedAt96 p067CheckedAt112

private theorem p067CheckedAt128Size32 : audit (ShapeBank.check p067) 128 32 = true :=
  @audit_join _ 128 16 16 p067CheckedAt128 p067CheckedAt144

private theorem p067CheckedAt160Size32 : audit (ShapeBank.check p067) 160 32 = true :=
  @audit_join _ 160 16 16 p067CheckedAt160 p067CheckedAt176

private theorem p067CheckedAt192Size32 : audit (ShapeBank.check p067) 192 32 = true :=
  @audit_join _ 192 16 16 p067CheckedAt192 p067CheckedAt208

private theorem p067CheckedAt224Size32 : audit (ShapeBank.check p067) 224 32 = true :=
  @audit_join _ 224 16 16 p067CheckedAt224 p067CheckedAt240

private theorem p067CheckedAt0Size64 : audit (ShapeBank.check p067) 0 64 = true :=
  @audit_join _ 0 32 32 p067CheckedAt0Size32 p067CheckedAt32Size32

private theorem p067CheckedAt64Size64 : audit (ShapeBank.check p067) 64 64 = true :=
  @audit_join _ 64 32 32 p067CheckedAt64Size32 p067CheckedAt96Size32

private theorem p067CheckedAt128Size64 : audit (ShapeBank.check p067) 128 64 = true :=
  @audit_join _ 128 32 32 p067CheckedAt128Size32 p067CheckedAt160Size32

private theorem p067CheckedAt192Size64 : audit (ShapeBank.check p067) 192 64 = true :=
  @audit_join _ 192 32 32 p067CheckedAt192Size32 p067CheckedAt224Size32

private theorem p067CheckedAt0Size128 : audit (ShapeBank.check p067) 0 128 = true :=
  @audit_join _ 0 64 64 p067CheckedAt0Size64 p067CheckedAt64Size64

private theorem p067CheckedAt128Size128 : audit (ShapeBank.check p067) 128 128 = true :=
  @audit_join _ 128 64 64 p067CheckedAt128Size64 p067CheckedAt192Size64

private theorem p067CheckedAt0Size256 : audit (ShapeBank.check p067) 0 256 = true :=
  @audit_join _ 0 128 128 p067CheckedAt0Size128 p067CheckedAt128Size128

theorem p067Checked : ShapeBank.Valid p067 256 :=
  fun i hi => audit_at p067CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
