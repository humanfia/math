-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P128To131.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P128To131

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p128CheckedAt0 : audit (ShapeBank.check p128) 0 16 = true := by decide +kernel

private theorem p128CheckedAt16 : audit (ShapeBank.check p128) 16 16 = true := by decide +kernel

private theorem p128CheckedAt32 : audit (ShapeBank.check p128) 32 16 = true := by decide +kernel

private theorem p128CheckedAt48 : audit (ShapeBank.check p128) 48 16 = true := by decide +kernel

private theorem p128CheckedAt64 : audit (ShapeBank.check p128) 64 16 = true := by decide +kernel

private theorem p128CheckedAt80 : audit (ShapeBank.check p128) 80 16 = true := by decide +kernel

private theorem p128CheckedAt96 : audit (ShapeBank.check p128) 96 16 = true := by decide +kernel

private theorem p128CheckedAt112 : audit (ShapeBank.check p128) 112 16 = true := by decide +kernel

private theorem p128CheckedAt128 : audit (ShapeBank.check p128) 128 16 = true := by decide +kernel

private theorem p128CheckedAt144 : audit (ShapeBank.check p128) 144 16 = true := by decide +kernel

private theorem p128CheckedAt160 : audit (ShapeBank.check p128) 160 16 = true := by decide +kernel

private theorem p128CheckedAt176 : audit (ShapeBank.check p128) 176 16 = true := by decide +kernel

private theorem p128CheckedAt192 : audit (ShapeBank.check p128) 192 16 = true := by decide +kernel

private theorem p128CheckedAt208 : audit (ShapeBank.check p128) 208 16 = true := by decide +kernel

private theorem p128CheckedAt224 : audit (ShapeBank.check p128) 224 16 = true := by decide +kernel

private theorem p128CheckedAt240 : audit (ShapeBank.check p128) 240 16 = true := by decide +kernel

private theorem p128CheckedAt0Size32 : audit (ShapeBank.check p128) 0 32 = true :=
  @audit_join _ 0 16 16 p128CheckedAt0 p128CheckedAt16

private theorem p128CheckedAt32Size32 : audit (ShapeBank.check p128) 32 32 = true :=
  @audit_join _ 32 16 16 p128CheckedAt32 p128CheckedAt48

private theorem p128CheckedAt64Size32 : audit (ShapeBank.check p128) 64 32 = true :=
  @audit_join _ 64 16 16 p128CheckedAt64 p128CheckedAt80

private theorem p128CheckedAt96Size32 : audit (ShapeBank.check p128) 96 32 = true :=
  @audit_join _ 96 16 16 p128CheckedAt96 p128CheckedAt112

private theorem p128CheckedAt128Size32 : audit (ShapeBank.check p128) 128 32 = true :=
  @audit_join _ 128 16 16 p128CheckedAt128 p128CheckedAt144

private theorem p128CheckedAt160Size32 : audit (ShapeBank.check p128) 160 32 = true :=
  @audit_join _ 160 16 16 p128CheckedAt160 p128CheckedAt176

private theorem p128CheckedAt192Size32 : audit (ShapeBank.check p128) 192 32 = true :=
  @audit_join _ 192 16 16 p128CheckedAt192 p128CheckedAt208

private theorem p128CheckedAt224Size32 : audit (ShapeBank.check p128) 224 32 = true :=
  @audit_join _ 224 16 16 p128CheckedAt224 p128CheckedAt240

private theorem p128CheckedAt0Size64 : audit (ShapeBank.check p128) 0 64 = true :=
  @audit_join _ 0 32 32 p128CheckedAt0Size32 p128CheckedAt32Size32

private theorem p128CheckedAt64Size64 : audit (ShapeBank.check p128) 64 64 = true :=
  @audit_join _ 64 32 32 p128CheckedAt64Size32 p128CheckedAt96Size32

private theorem p128CheckedAt128Size64 : audit (ShapeBank.check p128) 128 64 = true :=
  @audit_join _ 128 32 32 p128CheckedAt128Size32 p128CheckedAt160Size32

private theorem p128CheckedAt192Size64 : audit (ShapeBank.check p128) 192 64 = true :=
  @audit_join _ 192 32 32 p128CheckedAt192Size32 p128CheckedAt224Size32

private theorem p128CheckedAt0Size128 : audit (ShapeBank.check p128) 0 128 = true :=
  @audit_join _ 0 64 64 p128CheckedAt0Size64 p128CheckedAt64Size64

private theorem p128CheckedAt128Size128 : audit (ShapeBank.check p128) 128 128 = true :=
  @audit_join _ 128 64 64 p128CheckedAt128Size64 p128CheckedAt192Size64

private theorem p128CheckedAt0Size256 : audit (ShapeBank.check p128) 0 256 = true :=
  @audit_join _ 0 128 128 p128CheckedAt0Size128 p128CheckedAt128Size128

theorem p128Checked : ShapeBank.Valid p128 256 :=
  fun i hi => audit_at p128CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p129CheckedAt0 : audit (ShapeBank.check p129) 0 16 = true := by decide +kernel

private theorem p129CheckedAt16 : audit (ShapeBank.check p129) 16 16 = true := by decide +kernel

private theorem p129CheckedAt32 : audit (ShapeBank.check p129) 32 16 = true := by decide +kernel

private theorem p129CheckedAt48 : audit (ShapeBank.check p129) 48 16 = true := by decide +kernel

private theorem p129CheckedAt64 : audit (ShapeBank.check p129) 64 16 = true := by decide +kernel

private theorem p129CheckedAt80 : audit (ShapeBank.check p129) 80 16 = true := by decide +kernel

private theorem p129CheckedAt96 : audit (ShapeBank.check p129) 96 16 = true := by decide +kernel

private theorem p129CheckedAt112 : audit (ShapeBank.check p129) 112 16 = true := by decide +kernel

private theorem p129CheckedAt128 : audit (ShapeBank.check p129) 128 16 = true := by decide +kernel

private theorem p129CheckedAt144 : audit (ShapeBank.check p129) 144 16 = true := by decide +kernel

private theorem p129CheckedAt160 : audit (ShapeBank.check p129) 160 16 = true := by decide +kernel

private theorem p129CheckedAt176 : audit (ShapeBank.check p129) 176 16 = true := by decide +kernel

private theorem p129CheckedAt192 : audit (ShapeBank.check p129) 192 16 = true := by decide +kernel

private theorem p129CheckedAt208 : audit (ShapeBank.check p129) 208 16 = true := by decide +kernel

private theorem p129CheckedAt224 : audit (ShapeBank.check p129) 224 16 = true := by decide +kernel

private theorem p129CheckedAt240 : audit (ShapeBank.check p129) 240 16 = true := by decide +kernel

private theorem p129CheckedAt0Size32 : audit (ShapeBank.check p129) 0 32 = true :=
  @audit_join _ 0 16 16 p129CheckedAt0 p129CheckedAt16

private theorem p129CheckedAt32Size32 : audit (ShapeBank.check p129) 32 32 = true :=
  @audit_join _ 32 16 16 p129CheckedAt32 p129CheckedAt48

private theorem p129CheckedAt64Size32 : audit (ShapeBank.check p129) 64 32 = true :=
  @audit_join _ 64 16 16 p129CheckedAt64 p129CheckedAt80

private theorem p129CheckedAt96Size32 : audit (ShapeBank.check p129) 96 32 = true :=
  @audit_join _ 96 16 16 p129CheckedAt96 p129CheckedAt112

private theorem p129CheckedAt128Size32 : audit (ShapeBank.check p129) 128 32 = true :=
  @audit_join _ 128 16 16 p129CheckedAt128 p129CheckedAt144

private theorem p129CheckedAt160Size32 : audit (ShapeBank.check p129) 160 32 = true :=
  @audit_join _ 160 16 16 p129CheckedAt160 p129CheckedAt176

private theorem p129CheckedAt192Size32 : audit (ShapeBank.check p129) 192 32 = true :=
  @audit_join _ 192 16 16 p129CheckedAt192 p129CheckedAt208

private theorem p129CheckedAt224Size32 : audit (ShapeBank.check p129) 224 32 = true :=
  @audit_join _ 224 16 16 p129CheckedAt224 p129CheckedAt240

private theorem p129CheckedAt0Size64 : audit (ShapeBank.check p129) 0 64 = true :=
  @audit_join _ 0 32 32 p129CheckedAt0Size32 p129CheckedAt32Size32

private theorem p129CheckedAt64Size64 : audit (ShapeBank.check p129) 64 64 = true :=
  @audit_join _ 64 32 32 p129CheckedAt64Size32 p129CheckedAt96Size32

private theorem p129CheckedAt128Size64 : audit (ShapeBank.check p129) 128 64 = true :=
  @audit_join _ 128 32 32 p129CheckedAt128Size32 p129CheckedAt160Size32

private theorem p129CheckedAt192Size64 : audit (ShapeBank.check p129) 192 64 = true :=
  @audit_join _ 192 32 32 p129CheckedAt192Size32 p129CheckedAt224Size32

private theorem p129CheckedAt0Size128 : audit (ShapeBank.check p129) 0 128 = true :=
  @audit_join _ 0 64 64 p129CheckedAt0Size64 p129CheckedAt64Size64

private theorem p129CheckedAt128Size128 : audit (ShapeBank.check p129) 128 128 = true :=
  @audit_join _ 128 64 64 p129CheckedAt128Size64 p129CheckedAt192Size64

private theorem p129CheckedAt0Size256 : audit (ShapeBank.check p129) 0 256 = true :=
  @audit_join _ 0 128 128 p129CheckedAt0Size128 p129CheckedAt128Size128

theorem p129Checked : ShapeBank.Valid p129 256 :=
  fun i hi => audit_at p129CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p130CheckedAt0 : audit (ShapeBank.check p130) 0 16 = true := by decide +kernel

private theorem p130CheckedAt16 : audit (ShapeBank.check p130) 16 16 = true := by decide +kernel

private theorem p130CheckedAt32 : audit (ShapeBank.check p130) 32 16 = true := by decide +kernel

private theorem p130CheckedAt48 : audit (ShapeBank.check p130) 48 16 = true := by decide +kernel

private theorem p130CheckedAt64 : audit (ShapeBank.check p130) 64 16 = true := by decide +kernel

private theorem p130CheckedAt80 : audit (ShapeBank.check p130) 80 16 = true := by decide +kernel

private theorem p130CheckedAt96 : audit (ShapeBank.check p130) 96 16 = true := by decide +kernel

private theorem p130CheckedAt112 : audit (ShapeBank.check p130) 112 16 = true := by decide +kernel

private theorem p130CheckedAt128 : audit (ShapeBank.check p130) 128 16 = true := by decide +kernel

private theorem p130CheckedAt144 : audit (ShapeBank.check p130) 144 16 = true := by decide +kernel

private theorem p130CheckedAt160 : audit (ShapeBank.check p130) 160 16 = true := by decide +kernel

private theorem p130CheckedAt176 : audit (ShapeBank.check p130) 176 16 = true := by decide +kernel

private theorem p130CheckedAt192 : audit (ShapeBank.check p130) 192 16 = true := by decide +kernel

private theorem p130CheckedAt208 : audit (ShapeBank.check p130) 208 16 = true := by decide +kernel

private theorem p130CheckedAt224 : audit (ShapeBank.check p130) 224 16 = true := by decide +kernel

private theorem p130CheckedAt240 : audit (ShapeBank.check p130) 240 16 = true := by decide +kernel

private theorem p130CheckedAt0Size32 : audit (ShapeBank.check p130) 0 32 = true :=
  @audit_join _ 0 16 16 p130CheckedAt0 p130CheckedAt16

private theorem p130CheckedAt32Size32 : audit (ShapeBank.check p130) 32 32 = true :=
  @audit_join _ 32 16 16 p130CheckedAt32 p130CheckedAt48

private theorem p130CheckedAt64Size32 : audit (ShapeBank.check p130) 64 32 = true :=
  @audit_join _ 64 16 16 p130CheckedAt64 p130CheckedAt80

private theorem p130CheckedAt96Size32 : audit (ShapeBank.check p130) 96 32 = true :=
  @audit_join _ 96 16 16 p130CheckedAt96 p130CheckedAt112

private theorem p130CheckedAt128Size32 : audit (ShapeBank.check p130) 128 32 = true :=
  @audit_join _ 128 16 16 p130CheckedAt128 p130CheckedAt144

private theorem p130CheckedAt160Size32 : audit (ShapeBank.check p130) 160 32 = true :=
  @audit_join _ 160 16 16 p130CheckedAt160 p130CheckedAt176

private theorem p130CheckedAt192Size32 : audit (ShapeBank.check p130) 192 32 = true :=
  @audit_join _ 192 16 16 p130CheckedAt192 p130CheckedAt208

private theorem p130CheckedAt224Size32 : audit (ShapeBank.check p130) 224 32 = true :=
  @audit_join _ 224 16 16 p130CheckedAt224 p130CheckedAt240

private theorem p130CheckedAt0Size64 : audit (ShapeBank.check p130) 0 64 = true :=
  @audit_join _ 0 32 32 p130CheckedAt0Size32 p130CheckedAt32Size32

private theorem p130CheckedAt64Size64 : audit (ShapeBank.check p130) 64 64 = true :=
  @audit_join _ 64 32 32 p130CheckedAt64Size32 p130CheckedAt96Size32

private theorem p130CheckedAt128Size64 : audit (ShapeBank.check p130) 128 64 = true :=
  @audit_join _ 128 32 32 p130CheckedAt128Size32 p130CheckedAt160Size32

private theorem p130CheckedAt192Size64 : audit (ShapeBank.check p130) 192 64 = true :=
  @audit_join _ 192 32 32 p130CheckedAt192Size32 p130CheckedAt224Size32

private theorem p130CheckedAt0Size128 : audit (ShapeBank.check p130) 0 128 = true :=
  @audit_join _ 0 64 64 p130CheckedAt0Size64 p130CheckedAt64Size64

private theorem p130CheckedAt128Size128 : audit (ShapeBank.check p130) 128 128 = true :=
  @audit_join _ 128 64 64 p130CheckedAt128Size64 p130CheckedAt192Size64

private theorem p130CheckedAt0Size256 : audit (ShapeBank.check p130) 0 256 = true :=
  @audit_join _ 0 128 128 p130CheckedAt0Size128 p130CheckedAt128Size128

theorem p130Checked : ShapeBank.Valid p130 256 :=
  fun i hi => audit_at p130CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p131CheckedAt0 : audit (ShapeBank.check p131) 0 16 = true := by decide +kernel

private theorem p131CheckedAt16 : audit (ShapeBank.check p131) 16 16 = true := by decide +kernel

private theorem p131CheckedAt32 : audit (ShapeBank.check p131) 32 16 = true := by decide +kernel

private theorem p131CheckedAt48 : audit (ShapeBank.check p131) 48 16 = true := by decide +kernel

private theorem p131CheckedAt64 : audit (ShapeBank.check p131) 64 16 = true := by decide +kernel

private theorem p131CheckedAt80 : audit (ShapeBank.check p131) 80 16 = true := by decide +kernel

private theorem p131CheckedAt96 : audit (ShapeBank.check p131) 96 16 = true := by decide +kernel

private theorem p131CheckedAt112 : audit (ShapeBank.check p131) 112 16 = true := by decide +kernel

private theorem p131CheckedAt128 : audit (ShapeBank.check p131) 128 16 = true := by decide +kernel

private theorem p131CheckedAt144 : audit (ShapeBank.check p131) 144 16 = true := by decide +kernel

private theorem p131CheckedAt160 : audit (ShapeBank.check p131) 160 16 = true := by decide +kernel

private theorem p131CheckedAt176 : audit (ShapeBank.check p131) 176 16 = true := by decide +kernel

private theorem p131CheckedAt192 : audit (ShapeBank.check p131) 192 16 = true := by decide +kernel

private theorem p131CheckedAt208 : audit (ShapeBank.check p131) 208 16 = true := by decide +kernel

private theorem p131CheckedAt224 : audit (ShapeBank.check p131) 224 16 = true := by decide +kernel

private theorem p131CheckedAt240 : audit (ShapeBank.check p131) 240 16 = true := by decide +kernel

private theorem p131CheckedAt0Size32 : audit (ShapeBank.check p131) 0 32 = true :=
  @audit_join _ 0 16 16 p131CheckedAt0 p131CheckedAt16

private theorem p131CheckedAt32Size32 : audit (ShapeBank.check p131) 32 32 = true :=
  @audit_join _ 32 16 16 p131CheckedAt32 p131CheckedAt48

private theorem p131CheckedAt64Size32 : audit (ShapeBank.check p131) 64 32 = true :=
  @audit_join _ 64 16 16 p131CheckedAt64 p131CheckedAt80

private theorem p131CheckedAt96Size32 : audit (ShapeBank.check p131) 96 32 = true :=
  @audit_join _ 96 16 16 p131CheckedAt96 p131CheckedAt112

private theorem p131CheckedAt128Size32 : audit (ShapeBank.check p131) 128 32 = true :=
  @audit_join _ 128 16 16 p131CheckedAt128 p131CheckedAt144

private theorem p131CheckedAt160Size32 : audit (ShapeBank.check p131) 160 32 = true :=
  @audit_join _ 160 16 16 p131CheckedAt160 p131CheckedAt176

private theorem p131CheckedAt192Size32 : audit (ShapeBank.check p131) 192 32 = true :=
  @audit_join _ 192 16 16 p131CheckedAt192 p131CheckedAt208

private theorem p131CheckedAt224Size32 : audit (ShapeBank.check p131) 224 32 = true :=
  @audit_join _ 224 16 16 p131CheckedAt224 p131CheckedAt240

private theorem p131CheckedAt0Size64 : audit (ShapeBank.check p131) 0 64 = true :=
  @audit_join _ 0 32 32 p131CheckedAt0Size32 p131CheckedAt32Size32

private theorem p131CheckedAt64Size64 : audit (ShapeBank.check p131) 64 64 = true :=
  @audit_join _ 64 32 32 p131CheckedAt64Size32 p131CheckedAt96Size32

private theorem p131CheckedAt128Size64 : audit (ShapeBank.check p131) 128 64 = true :=
  @audit_join _ 128 32 32 p131CheckedAt128Size32 p131CheckedAt160Size32

private theorem p131CheckedAt192Size64 : audit (ShapeBank.check p131) 192 64 = true :=
  @audit_join _ 192 32 32 p131CheckedAt192Size32 p131CheckedAt224Size32

private theorem p131CheckedAt0Size128 : audit (ShapeBank.check p131) 0 128 = true :=
  @audit_join _ 0 64 64 p131CheckedAt0Size64 p131CheckedAt64Size64

private theorem p131CheckedAt128Size128 : audit (ShapeBank.check p131) 128 128 = true :=
  @audit_join _ 128 64 64 p131CheckedAt128Size64 p131CheckedAt192Size64

private theorem p131CheckedAt0Size256 : audit (ShapeBank.check p131) 0 256 = true :=
  @audit_join _ 0 128 128 p131CheckedAt0Size128 p131CheckedAt128Size128

theorem p131Checked : ShapeBank.Valid p131 256 :=
  fun i hi => audit_at p131CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
