-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Left17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left20

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left17SideCheckedAt0 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 0 16 = true := by decide +kernel

private theorem left17SideCheckedAt16 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 16 16 = true := by decide +kernel

private theorem left17SideCheckedAt32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 32 16 = true := by decide +kernel

private theorem left17SideCheckedAt48 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 48 16 = true := by decide +kernel

private theorem left17SideCheckedAt64 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 64 16 = true := by decide +kernel

private theorem left17SideCheckedAt80 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 80 16 = true := by decide +kernel

private theorem left17SideCheckedAt96 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 96 16 = true := by decide +kernel

private theorem left17SideCheckedAt112 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 112 16 = true := by decide +kernel

private theorem left17SideCheckedAt128 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 128 16 = true := by decide +kernel

private theorem left17SideCheckedAt144 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 144 16 = true := by decide +kernel

private theorem left17SideCheckedAt160 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 160 16 = true := by decide +kernel

private theorem left17SideCheckedAt176 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 176 16 = true := by decide +kernel

private theorem left17SideCheckedAt192 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 192 16 = true := by decide +kernel

private theorem left17SideCheckedAt208 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 208 16 = true := by decide +kernel

private theorem left17SideCheckedAt224 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 224 16 = true := by decide +kernel

private theorem left17SideCheckedAt240 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 240 12 = true := by decide +kernel

private theorem left17SideCheckedAt0Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left17SideCheckedAt0 left17SideCheckedAt16

private theorem left17SideCheckedAt32Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left17SideCheckedAt32 left17SideCheckedAt48

private theorem left17SideCheckedAt64Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left17SideCheckedAt64 left17SideCheckedAt80

private theorem left17SideCheckedAt96Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left17SideCheckedAt96 left17SideCheckedAt112

private theorem left17SideCheckedAt128Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left17SideCheckedAt128 left17SideCheckedAt144

private theorem left17SideCheckedAt160Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left17SideCheckedAt160 left17SideCheckedAt176

private theorem left17SideCheckedAt192Size32 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left17SideCheckedAt192 left17SideCheckedAt208

private theorem left17SideCheckedAt224Size28 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 224 28 = true :=
  @audit_join _ 224 16 12 left17SideCheckedAt224 left17SideCheckedAt240

private theorem left17SideCheckedAt0Size64 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left17SideCheckedAt0Size32 left17SideCheckedAt32Size32

private theorem left17SideCheckedAt64Size64 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left17SideCheckedAt64Size32 left17SideCheckedAt96Size32

private theorem left17SideCheckedAt128Size64 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left17SideCheckedAt128Size32 left17SideCheckedAt160Size32

private theorem left17SideCheckedAt192Size60 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 192 60 = true :=
  @audit_join _ 192 32 28 left17SideCheckedAt192Size32 left17SideCheckedAt224Size28

private theorem left17SideCheckedAt0Size128 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left17SideCheckedAt0Size64 left17SideCheckedAt64Size64

private theorem left17SideCheckedAt128Size124 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 128 124 = true :=
  @audit_join _ 128 64 60 left17SideCheckedAt128Size64 left17SideCheckedAt192Size60

private theorem left17SideCheckedAt0Size252 : audit (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) 0 252 = true :=
  @audit_join _ 0 128 124 left17SideCheckedAt0Size128 left17SideCheckedAt128Size124

theorem left17SideChecked : ∀ i < left17Cache.portBook.size, (SideCache.validAt left17Sides left17Crossing left17Layout left17Cache) i = true :=
  fun i hi => audit_at left17SideCheckedAt0Size252 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left18SideCheckedAt0 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 0 16 = true := by decide +kernel

private theorem left18SideCheckedAt16 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 16 16 = true := by decide +kernel

private theorem left18SideCheckedAt32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 32 16 = true := by decide +kernel

private theorem left18SideCheckedAt48 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 48 16 = true := by decide +kernel

private theorem left18SideCheckedAt64 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 64 16 = true := by decide +kernel

private theorem left18SideCheckedAt80 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 80 16 = true := by decide +kernel

private theorem left18SideCheckedAt96 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 96 16 = true := by decide +kernel

private theorem left18SideCheckedAt112 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 112 16 = true := by decide +kernel

private theorem left18SideCheckedAt128 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 128 16 = true := by decide +kernel

private theorem left18SideCheckedAt144 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 144 16 = true := by decide +kernel

private theorem left18SideCheckedAt160 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 160 16 = true := by decide +kernel

private theorem left18SideCheckedAt176 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 176 16 = true := by decide +kernel

private theorem left18SideCheckedAt192 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 192 16 = true := by decide +kernel

private theorem left18SideCheckedAt208 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 208 16 = true := by decide +kernel

private theorem left18SideCheckedAt224 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 224 16 = true := by decide +kernel

private theorem left18SideCheckedAt240 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 240 12 = true := by decide +kernel

private theorem left18SideCheckedAt0Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left18SideCheckedAt0 left18SideCheckedAt16

private theorem left18SideCheckedAt32Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left18SideCheckedAt32 left18SideCheckedAt48

private theorem left18SideCheckedAt64Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left18SideCheckedAt64 left18SideCheckedAt80

private theorem left18SideCheckedAt96Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left18SideCheckedAt96 left18SideCheckedAt112

private theorem left18SideCheckedAt128Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left18SideCheckedAt128 left18SideCheckedAt144

private theorem left18SideCheckedAt160Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left18SideCheckedAt160 left18SideCheckedAt176

private theorem left18SideCheckedAt192Size32 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left18SideCheckedAt192 left18SideCheckedAt208

private theorem left18SideCheckedAt224Size28 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 224 28 = true :=
  @audit_join _ 224 16 12 left18SideCheckedAt224 left18SideCheckedAt240

private theorem left18SideCheckedAt0Size64 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left18SideCheckedAt0Size32 left18SideCheckedAt32Size32

private theorem left18SideCheckedAt64Size64 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left18SideCheckedAt64Size32 left18SideCheckedAt96Size32

private theorem left18SideCheckedAt128Size64 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left18SideCheckedAt128Size32 left18SideCheckedAt160Size32

private theorem left18SideCheckedAt192Size60 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 192 60 = true :=
  @audit_join _ 192 32 28 left18SideCheckedAt192Size32 left18SideCheckedAt224Size28

private theorem left18SideCheckedAt0Size128 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left18SideCheckedAt0Size64 left18SideCheckedAt64Size64

private theorem left18SideCheckedAt128Size124 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 128 124 = true :=
  @audit_join _ 128 64 60 left18SideCheckedAt128Size64 left18SideCheckedAt192Size60

private theorem left18SideCheckedAt0Size252 : audit (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) 0 252 = true :=
  @audit_join _ 0 128 124 left18SideCheckedAt0Size128 left18SideCheckedAt128Size124

theorem left18SideChecked : ∀ i < left18Cache.portBook.size, (SideCache.validAt left18Sides left18Crossing left18Layout left18Cache) i = true :=
  fun i hi => audit_at left18SideCheckedAt0Size252 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left19SideCheckedAt0 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 0 16 = true := by decide +kernel

private theorem left19SideCheckedAt16 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 16 16 = true := by decide +kernel

private theorem left19SideCheckedAt32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 32 16 = true := by decide +kernel

private theorem left19SideCheckedAt48 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 48 16 = true := by decide +kernel

private theorem left19SideCheckedAt64 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 64 16 = true := by decide +kernel

private theorem left19SideCheckedAt80 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 80 16 = true := by decide +kernel

private theorem left19SideCheckedAt96 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 96 16 = true := by decide +kernel

private theorem left19SideCheckedAt112 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 112 16 = true := by decide +kernel

private theorem left19SideCheckedAt128 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 128 16 = true := by decide +kernel

private theorem left19SideCheckedAt144 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 144 16 = true := by decide +kernel

private theorem left19SideCheckedAt160 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 160 16 = true := by decide +kernel

private theorem left19SideCheckedAt176 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 176 16 = true := by decide +kernel

private theorem left19SideCheckedAt192 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 192 16 = true := by decide +kernel

private theorem left19SideCheckedAt208 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 208 16 = true := by decide +kernel

private theorem left19SideCheckedAt224 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 224 16 = true := by decide +kernel

private theorem left19SideCheckedAt240 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 240 12 = true := by decide +kernel

private theorem left19SideCheckedAt0Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left19SideCheckedAt0 left19SideCheckedAt16

private theorem left19SideCheckedAt32Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left19SideCheckedAt32 left19SideCheckedAt48

private theorem left19SideCheckedAt64Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left19SideCheckedAt64 left19SideCheckedAt80

private theorem left19SideCheckedAt96Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left19SideCheckedAt96 left19SideCheckedAt112

private theorem left19SideCheckedAt128Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left19SideCheckedAt128 left19SideCheckedAt144

private theorem left19SideCheckedAt160Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left19SideCheckedAt160 left19SideCheckedAt176

private theorem left19SideCheckedAt192Size32 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left19SideCheckedAt192 left19SideCheckedAt208

private theorem left19SideCheckedAt224Size28 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 224 28 = true :=
  @audit_join _ 224 16 12 left19SideCheckedAt224 left19SideCheckedAt240

private theorem left19SideCheckedAt0Size64 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left19SideCheckedAt0Size32 left19SideCheckedAt32Size32

private theorem left19SideCheckedAt64Size64 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left19SideCheckedAt64Size32 left19SideCheckedAt96Size32

private theorem left19SideCheckedAt128Size64 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left19SideCheckedAt128Size32 left19SideCheckedAt160Size32

private theorem left19SideCheckedAt192Size60 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 192 60 = true :=
  @audit_join _ 192 32 28 left19SideCheckedAt192Size32 left19SideCheckedAt224Size28

private theorem left19SideCheckedAt0Size128 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left19SideCheckedAt0Size64 left19SideCheckedAt64Size64

private theorem left19SideCheckedAt128Size124 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 128 124 = true :=
  @audit_join _ 128 64 60 left19SideCheckedAt128Size64 left19SideCheckedAt192Size60

private theorem left19SideCheckedAt0Size252 : audit (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) 0 252 = true :=
  @audit_join _ 0 128 124 left19SideCheckedAt0Size128 left19SideCheckedAt128Size124

theorem left19SideChecked : ∀ i < left19Cache.portBook.size, (SideCache.validAt left19Sides left19Crossing left19Layout left19Cache) i = true :=
  fun i hi => audit_at left19SideCheckedAt0Size252 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left20SideCheckedAt0 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 0 16 = true := by decide +kernel

private theorem left20SideCheckedAt16 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 16 16 = true := by decide +kernel

private theorem left20SideCheckedAt32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 32 16 = true := by decide +kernel

private theorem left20SideCheckedAt48 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 48 16 = true := by decide +kernel

private theorem left20SideCheckedAt64 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 64 16 = true := by decide +kernel

private theorem left20SideCheckedAt80 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 80 16 = true := by decide +kernel

private theorem left20SideCheckedAt96 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 96 16 = true := by decide +kernel

private theorem left20SideCheckedAt112 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 112 16 = true := by decide +kernel

private theorem left20SideCheckedAt128 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 128 16 = true := by decide +kernel

private theorem left20SideCheckedAt144 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 144 16 = true := by decide +kernel

private theorem left20SideCheckedAt160 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 160 16 = true := by decide +kernel

private theorem left20SideCheckedAt176 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 176 16 = true := by decide +kernel

private theorem left20SideCheckedAt192 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 192 16 = true := by decide +kernel

private theorem left20SideCheckedAt208 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 208 16 = true := by decide +kernel

private theorem left20SideCheckedAt224 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 224 16 = true := by decide +kernel

private theorem left20SideCheckedAt240 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 240 16 = true := by decide +kernel

private theorem left20SideCheckedAt256 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 256 6 = true := by decide +kernel

private theorem left20SideCheckedAt0Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left20SideCheckedAt0 left20SideCheckedAt16

private theorem left20SideCheckedAt32Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left20SideCheckedAt32 left20SideCheckedAt48

private theorem left20SideCheckedAt64Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left20SideCheckedAt64 left20SideCheckedAt80

private theorem left20SideCheckedAt96Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left20SideCheckedAt96 left20SideCheckedAt112

private theorem left20SideCheckedAt128Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left20SideCheckedAt128 left20SideCheckedAt144

private theorem left20SideCheckedAt160Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left20SideCheckedAt160 left20SideCheckedAt176

private theorem left20SideCheckedAt192Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left20SideCheckedAt192 left20SideCheckedAt208

private theorem left20SideCheckedAt224Size32 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left20SideCheckedAt224 left20SideCheckedAt240

private theorem left20SideCheckedAt0Size64 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left20SideCheckedAt0Size32 left20SideCheckedAt32Size32

private theorem left20SideCheckedAt64Size64 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left20SideCheckedAt64Size32 left20SideCheckedAt96Size32

private theorem left20SideCheckedAt128Size64 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left20SideCheckedAt128Size32 left20SideCheckedAt160Size32

private theorem left20SideCheckedAt192Size64 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left20SideCheckedAt192Size32 left20SideCheckedAt224Size32

private theorem left20SideCheckedAt0Size128 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left20SideCheckedAt0Size64 left20SideCheckedAt64Size64

private theorem left20SideCheckedAt128Size128 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left20SideCheckedAt128Size64 left20SideCheckedAt192Size64

private theorem left20SideCheckedAt0Size256 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left20SideCheckedAt0Size128 left20SideCheckedAt128Size128

private theorem left20SideCheckedAt0Size262 : audit (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) 0 262 = true :=
  @audit_join _ 0 256 6 left20SideCheckedAt0Size256 left20SideCheckedAt256

theorem left20SideChecked : ∀ i < left20Cache.portBook.size, (SideCache.validAt left20Sides left20Crossing left20Layout left20Cache) i = true :=
  fun i hi => audit_at left20SideCheckedAt0Size262 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
