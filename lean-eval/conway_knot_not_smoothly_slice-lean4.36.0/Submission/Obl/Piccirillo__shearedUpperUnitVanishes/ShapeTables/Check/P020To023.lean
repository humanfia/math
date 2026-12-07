-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P020To023.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P020To023

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p020CheckedAt0 : audit (ShapeBank.check p020) 0 16 = true := by decide +kernel

private theorem p020CheckedAt16 : audit (ShapeBank.check p020) 16 16 = true := by decide +kernel

private theorem p020CheckedAt32 : audit (ShapeBank.check p020) 32 16 = true := by decide +kernel

private theorem p020CheckedAt48 : audit (ShapeBank.check p020) 48 16 = true := by decide +kernel

private theorem p020CheckedAt64 : audit (ShapeBank.check p020) 64 16 = true := by decide +kernel

private theorem p020CheckedAt80 : audit (ShapeBank.check p020) 80 16 = true := by decide +kernel

private theorem p020CheckedAt96 : audit (ShapeBank.check p020) 96 16 = true := by decide +kernel

private theorem p020CheckedAt112 : audit (ShapeBank.check p020) 112 16 = true := by decide +kernel

private theorem p020CheckedAt128 : audit (ShapeBank.check p020) 128 16 = true := by decide +kernel

private theorem p020CheckedAt144 : audit (ShapeBank.check p020) 144 16 = true := by decide +kernel

private theorem p020CheckedAt160 : audit (ShapeBank.check p020) 160 16 = true := by decide +kernel

private theorem p020CheckedAt176 : audit (ShapeBank.check p020) 176 16 = true := by decide +kernel

private theorem p020CheckedAt192 : audit (ShapeBank.check p020) 192 16 = true := by decide +kernel

private theorem p020CheckedAt208 : audit (ShapeBank.check p020) 208 16 = true := by decide +kernel

private theorem p020CheckedAt224 : audit (ShapeBank.check p020) 224 16 = true := by decide +kernel

private theorem p020CheckedAt240 : audit (ShapeBank.check p020) 240 16 = true := by decide +kernel

private theorem p020CheckedAt0Size32 : audit (ShapeBank.check p020) 0 32 = true :=
  @audit_join _ 0 16 16 p020CheckedAt0 p020CheckedAt16

private theorem p020CheckedAt32Size32 : audit (ShapeBank.check p020) 32 32 = true :=
  @audit_join _ 32 16 16 p020CheckedAt32 p020CheckedAt48

private theorem p020CheckedAt64Size32 : audit (ShapeBank.check p020) 64 32 = true :=
  @audit_join _ 64 16 16 p020CheckedAt64 p020CheckedAt80

private theorem p020CheckedAt96Size32 : audit (ShapeBank.check p020) 96 32 = true :=
  @audit_join _ 96 16 16 p020CheckedAt96 p020CheckedAt112

private theorem p020CheckedAt128Size32 : audit (ShapeBank.check p020) 128 32 = true :=
  @audit_join _ 128 16 16 p020CheckedAt128 p020CheckedAt144

private theorem p020CheckedAt160Size32 : audit (ShapeBank.check p020) 160 32 = true :=
  @audit_join _ 160 16 16 p020CheckedAt160 p020CheckedAt176

private theorem p020CheckedAt192Size32 : audit (ShapeBank.check p020) 192 32 = true :=
  @audit_join _ 192 16 16 p020CheckedAt192 p020CheckedAt208

private theorem p020CheckedAt224Size32 : audit (ShapeBank.check p020) 224 32 = true :=
  @audit_join _ 224 16 16 p020CheckedAt224 p020CheckedAt240

private theorem p020CheckedAt0Size64 : audit (ShapeBank.check p020) 0 64 = true :=
  @audit_join _ 0 32 32 p020CheckedAt0Size32 p020CheckedAt32Size32

private theorem p020CheckedAt64Size64 : audit (ShapeBank.check p020) 64 64 = true :=
  @audit_join _ 64 32 32 p020CheckedAt64Size32 p020CheckedAt96Size32

private theorem p020CheckedAt128Size64 : audit (ShapeBank.check p020) 128 64 = true :=
  @audit_join _ 128 32 32 p020CheckedAt128Size32 p020CheckedAt160Size32

private theorem p020CheckedAt192Size64 : audit (ShapeBank.check p020) 192 64 = true :=
  @audit_join _ 192 32 32 p020CheckedAt192Size32 p020CheckedAt224Size32

private theorem p020CheckedAt0Size128 : audit (ShapeBank.check p020) 0 128 = true :=
  @audit_join _ 0 64 64 p020CheckedAt0Size64 p020CheckedAt64Size64

private theorem p020CheckedAt128Size128 : audit (ShapeBank.check p020) 128 128 = true :=
  @audit_join _ 128 64 64 p020CheckedAt128Size64 p020CheckedAt192Size64

private theorem p020CheckedAt0Size256 : audit (ShapeBank.check p020) 0 256 = true :=
  @audit_join _ 0 128 128 p020CheckedAt0Size128 p020CheckedAt128Size128

theorem p020Checked : ShapeBank.Valid p020 256 :=
  fun i hi => audit_at p020CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p021CheckedAt0 : audit (ShapeBank.check p021) 0 16 = true := by decide +kernel

private theorem p021CheckedAt16 : audit (ShapeBank.check p021) 16 16 = true := by decide +kernel

private theorem p021CheckedAt32 : audit (ShapeBank.check p021) 32 16 = true := by decide +kernel

private theorem p021CheckedAt48 : audit (ShapeBank.check p021) 48 16 = true := by decide +kernel

private theorem p021CheckedAt64 : audit (ShapeBank.check p021) 64 16 = true := by decide +kernel

private theorem p021CheckedAt80 : audit (ShapeBank.check p021) 80 16 = true := by decide +kernel

private theorem p021CheckedAt96 : audit (ShapeBank.check p021) 96 16 = true := by decide +kernel

private theorem p021CheckedAt112 : audit (ShapeBank.check p021) 112 16 = true := by decide +kernel

private theorem p021CheckedAt128 : audit (ShapeBank.check p021) 128 16 = true := by decide +kernel

private theorem p021CheckedAt144 : audit (ShapeBank.check p021) 144 16 = true := by decide +kernel

private theorem p021CheckedAt160 : audit (ShapeBank.check p021) 160 16 = true := by decide +kernel

private theorem p021CheckedAt176 : audit (ShapeBank.check p021) 176 16 = true := by decide +kernel

private theorem p021CheckedAt192 : audit (ShapeBank.check p021) 192 16 = true := by decide +kernel

private theorem p021CheckedAt208 : audit (ShapeBank.check p021) 208 16 = true := by decide +kernel

private theorem p021CheckedAt224 : audit (ShapeBank.check p021) 224 16 = true := by decide +kernel

private theorem p021CheckedAt240 : audit (ShapeBank.check p021) 240 16 = true := by decide +kernel

private theorem p021CheckedAt0Size32 : audit (ShapeBank.check p021) 0 32 = true :=
  @audit_join _ 0 16 16 p021CheckedAt0 p021CheckedAt16

private theorem p021CheckedAt32Size32 : audit (ShapeBank.check p021) 32 32 = true :=
  @audit_join _ 32 16 16 p021CheckedAt32 p021CheckedAt48

private theorem p021CheckedAt64Size32 : audit (ShapeBank.check p021) 64 32 = true :=
  @audit_join _ 64 16 16 p021CheckedAt64 p021CheckedAt80

private theorem p021CheckedAt96Size32 : audit (ShapeBank.check p021) 96 32 = true :=
  @audit_join _ 96 16 16 p021CheckedAt96 p021CheckedAt112

private theorem p021CheckedAt128Size32 : audit (ShapeBank.check p021) 128 32 = true :=
  @audit_join _ 128 16 16 p021CheckedAt128 p021CheckedAt144

private theorem p021CheckedAt160Size32 : audit (ShapeBank.check p021) 160 32 = true :=
  @audit_join _ 160 16 16 p021CheckedAt160 p021CheckedAt176

private theorem p021CheckedAt192Size32 : audit (ShapeBank.check p021) 192 32 = true :=
  @audit_join _ 192 16 16 p021CheckedAt192 p021CheckedAt208

private theorem p021CheckedAt224Size32 : audit (ShapeBank.check p021) 224 32 = true :=
  @audit_join _ 224 16 16 p021CheckedAt224 p021CheckedAt240

private theorem p021CheckedAt0Size64 : audit (ShapeBank.check p021) 0 64 = true :=
  @audit_join _ 0 32 32 p021CheckedAt0Size32 p021CheckedAt32Size32

private theorem p021CheckedAt64Size64 : audit (ShapeBank.check p021) 64 64 = true :=
  @audit_join _ 64 32 32 p021CheckedAt64Size32 p021CheckedAt96Size32

private theorem p021CheckedAt128Size64 : audit (ShapeBank.check p021) 128 64 = true :=
  @audit_join _ 128 32 32 p021CheckedAt128Size32 p021CheckedAt160Size32

private theorem p021CheckedAt192Size64 : audit (ShapeBank.check p021) 192 64 = true :=
  @audit_join _ 192 32 32 p021CheckedAt192Size32 p021CheckedAt224Size32

private theorem p021CheckedAt0Size128 : audit (ShapeBank.check p021) 0 128 = true :=
  @audit_join _ 0 64 64 p021CheckedAt0Size64 p021CheckedAt64Size64

private theorem p021CheckedAt128Size128 : audit (ShapeBank.check p021) 128 128 = true :=
  @audit_join _ 128 64 64 p021CheckedAt128Size64 p021CheckedAt192Size64

private theorem p021CheckedAt0Size256 : audit (ShapeBank.check p021) 0 256 = true :=
  @audit_join _ 0 128 128 p021CheckedAt0Size128 p021CheckedAt128Size128

theorem p021Checked : ShapeBank.Valid p021 256 :=
  fun i hi => audit_at p021CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p022CheckedAt0 : audit (ShapeBank.check p022) 0 16 = true := by decide +kernel

private theorem p022CheckedAt16 : audit (ShapeBank.check p022) 16 16 = true := by decide +kernel

private theorem p022CheckedAt32 : audit (ShapeBank.check p022) 32 16 = true := by decide +kernel

private theorem p022CheckedAt48 : audit (ShapeBank.check p022) 48 16 = true := by decide +kernel

private theorem p022CheckedAt64 : audit (ShapeBank.check p022) 64 16 = true := by decide +kernel

private theorem p022CheckedAt80 : audit (ShapeBank.check p022) 80 16 = true := by decide +kernel

private theorem p022CheckedAt96 : audit (ShapeBank.check p022) 96 16 = true := by decide +kernel

private theorem p022CheckedAt112 : audit (ShapeBank.check p022) 112 16 = true := by decide +kernel

private theorem p022CheckedAt128 : audit (ShapeBank.check p022) 128 16 = true := by decide +kernel

private theorem p022CheckedAt144 : audit (ShapeBank.check p022) 144 16 = true := by decide +kernel

private theorem p022CheckedAt160 : audit (ShapeBank.check p022) 160 16 = true := by decide +kernel

private theorem p022CheckedAt176 : audit (ShapeBank.check p022) 176 16 = true := by decide +kernel

private theorem p022CheckedAt192 : audit (ShapeBank.check p022) 192 16 = true := by decide +kernel

private theorem p022CheckedAt208 : audit (ShapeBank.check p022) 208 16 = true := by decide +kernel

private theorem p022CheckedAt224 : audit (ShapeBank.check p022) 224 16 = true := by decide +kernel

private theorem p022CheckedAt240 : audit (ShapeBank.check p022) 240 16 = true := by decide +kernel

private theorem p022CheckedAt0Size32 : audit (ShapeBank.check p022) 0 32 = true :=
  @audit_join _ 0 16 16 p022CheckedAt0 p022CheckedAt16

private theorem p022CheckedAt32Size32 : audit (ShapeBank.check p022) 32 32 = true :=
  @audit_join _ 32 16 16 p022CheckedAt32 p022CheckedAt48

private theorem p022CheckedAt64Size32 : audit (ShapeBank.check p022) 64 32 = true :=
  @audit_join _ 64 16 16 p022CheckedAt64 p022CheckedAt80

private theorem p022CheckedAt96Size32 : audit (ShapeBank.check p022) 96 32 = true :=
  @audit_join _ 96 16 16 p022CheckedAt96 p022CheckedAt112

private theorem p022CheckedAt128Size32 : audit (ShapeBank.check p022) 128 32 = true :=
  @audit_join _ 128 16 16 p022CheckedAt128 p022CheckedAt144

private theorem p022CheckedAt160Size32 : audit (ShapeBank.check p022) 160 32 = true :=
  @audit_join _ 160 16 16 p022CheckedAt160 p022CheckedAt176

private theorem p022CheckedAt192Size32 : audit (ShapeBank.check p022) 192 32 = true :=
  @audit_join _ 192 16 16 p022CheckedAt192 p022CheckedAt208

private theorem p022CheckedAt224Size32 : audit (ShapeBank.check p022) 224 32 = true :=
  @audit_join _ 224 16 16 p022CheckedAt224 p022CheckedAt240

private theorem p022CheckedAt0Size64 : audit (ShapeBank.check p022) 0 64 = true :=
  @audit_join _ 0 32 32 p022CheckedAt0Size32 p022CheckedAt32Size32

private theorem p022CheckedAt64Size64 : audit (ShapeBank.check p022) 64 64 = true :=
  @audit_join _ 64 32 32 p022CheckedAt64Size32 p022CheckedAt96Size32

private theorem p022CheckedAt128Size64 : audit (ShapeBank.check p022) 128 64 = true :=
  @audit_join _ 128 32 32 p022CheckedAt128Size32 p022CheckedAt160Size32

private theorem p022CheckedAt192Size64 : audit (ShapeBank.check p022) 192 64 = true :=
  @audit_join _ 192 32 32 p022CheckedAt192Size32 p022CheckedAt224Size32

private theorem p022CheckedAt0Size128 : audit (ShapeBank.check p022) 0 128 = true :=
  @audit_join _ 0 64 64 p022CheckedAt0Size64 p022CheckedAt64Size64

private theorem p022CheckedAt128Size128 : audit (ShapeBank.check p022) 128 128 = true :=
  @audit_join _ 128 64 64 p022CheckedAt128Size64 p022CheckedAt192Size64

private theorem p022CheckedAt0Size256 : audit (ShapeBank.check p022) 0 256 = true :=
  @audit_join _ 0 128 128 p022CheckedAt0Size128 p022CheckedAt128Size128

theorem p022Checked : ShapeBank.Valid p022 256 :=
  fun i hi => audit_at p022CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p023CheckedAt0 : audit (ShapeBank.check p023) 0 16 = true := by decide +kernel

private theorem p023CheckedAt16 : audit (ShapeBank.check p023) 16 16 = true := by decide +kernel

private theorem p023CheckedAt32 : audit (ShapeBank.check p023) 32 16 = true := by decide +kernel

private theorem p023CheckedAt48 : audit (ShapeBank.check p023) 48 16 = true := by decide +kernel

private theorem p023CheckedAt64 : audit (ShapeBank.check p023) 64 16 = true := by decide +kernel

private theorem p023CheckedAt80 : audit (ShapeBank.check p023) 80 16 = true := by decide +kernel

private theorem p023CheckedAt96 : audit (ShapeBank.check p023) 96 16 = true := by decide +kernel

private theorem p023CheckedAt112 : audit (ShapeBank.check p023) 112 16 = true := by decide +kernel

private theorem p023CheckedAt128 : audit (ShapeBank.check p023) 128 16 = true := by decide +kernel

private theorem p023CheckedAt144 : audit (ShapeBank.check p023) 144 16 = true := by decide +kernel

private theorem p023CheckedAt160 : audit (ShapeBank.check p023) 160 16 = true := by decide +kernel

private theorem p023CheckedAt176 : audit (ShapeBank.check p023) 176 16 = true := by decide +kernel

private theorem p023CheckedAt192 : audit (ShapeBank.check p023) 192 16 = true := by decide +kernel

private theorem p023CheckedAt208 : audit (ShapeBank.check p023) 208 16 = true := by decide +kernel

private theorem p023CheckedAt224 : audit (ShapeBank.check p023) 224 16 = true := by decide +kernel

private theorem p023CheckedAt240 : audit (ShapeBank.check p023) 240 16 = true := by decide +kernel

private theorem p023CheckedAt0Size32 : audit (ShapeBank.check p023) 0 32 = true :=
  @audit_join _ 0 16 16 p023CheckedAt0 p023CheckedAt16

private theorem p023CheckedAt32Size32 : audit (ShapeBank.check p023) 32 32 = true :=
  @audit_join _ 32 16 16 p023CheckedAt32 p023CheckedAt48

private theorem p023CheckedAt64Size32 : audit (ShapeBank.check p023) 64 32 = true :=
  @audit_join _ 64 16 16 p023CheckedAt64 p023CheckedAt80

private theorem p023CheckedAt96Size32 : audit (ShapeBank.check p023) 96 32 = true :=
  @audit_join _ 96 16 16 p023CheckedAt96 p023CheckedAt112

private theorem p023CheckedAt128Size32 : audit (ShapeBank.check p023) 128 32 = true :=
  @audit_join _ 128 16 16 p023CheckedAt128 p023CheckedAt144

private theorem p023CheckedAt160Size32 : audit (ShapeBank.check p023) 160 32 = true :=
  @audit_join _ 160 16 16 p023CheckedAt160 p023CheckedAt176

private theorem p023CheckedAt192Size32 : audit (ShapeBank.check p023) 192 32 = true :=
  @audit_join _ 192 16 16 p023CheckedAt192 p023CheckedAt208

private theorem p023CheckedAt224Size32 : audit (ShapeBank.check p023) 224 32 = true :=
  @audit_join _ 224 16 16 p023CheckedAt224 p023CheckedAt240

private theorem p023CheckedAt0Size64 : audit (ShapeBank.check p023) 0 64 = true :=
  @audit_join _ 0 32 32 p023CheckedAt0Size32 p023CheckedAt32Size32

private theorem p023CheckedAt64Size64 : audit (ShapeBank.check p023) 64 64 = true :=
  @audit_join _ 64 32 32 p023CheckedAt64Size32 p023CheckedAt96Size32

private theorem p023CheckedAt128Size64 : audit (ShapeBank.check p023) 128 64 = true :=
  @audit_join _ 128 32 32 p023CheckedAt128Size32 p023CheckedAt160Size32

private theorem p023CheckedAt192Size64 : audit (ShapeBank.check p023) 192 64 = true :=
  @audit_join _ 192 32 32 p023CheckedAt192Size32 p023CheckedAt224Size32

private theorem p023CheckedAt0Size128 : audit (ShapeBank.check p023) 0 128 = true :=
  @audit_join _ 0 64 64 p023CheckedAt0Size64 p023CheckedAt64Size64

private theorem p023CheckedAt128Size128 : audit (ShapeBank.check p023) 128 128 = true :=
  @audit_join _ 128 64 64 p023CheckedAt128Size64 p023CheckedAt192Size64

private theorem p023CheckedAt0Size256 : audit (ShapeBank.check p023) 0 256 = true :=
  @audit_join _ 0 128 128 p023CheckedAt0Size128 p023CheckedAt128Size128

theorem p023Checked : ShapeBank.Valid p023 256 :=
  fun i hi => audit_at p023CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
