-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Left13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left16

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left13SideCheckedAt0 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 0 16 = true := by decide +kernel

private theorem left13SideCheckedAt16 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 16 16 = true := by decide +kernel

private theorem left13SideCheckedAt32 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 32 16 = true := by decide +kernel

private theorem left13SideCheckedAt48 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 48 16 = true := by decide +kernel

private theorem left13SideCheckedAt64 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 64 16 = true := by decide +kernel

private theorem left13SideCheckedAt80 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 80 16 = true := by decide +kernel

private theorem left13SideCheckedAt96 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 96 16 = true := by decide +kernel

private theorem left13SideCheckedAt112 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 112 16 = true := by decide +kernel

private theorem left13SideCheckedAt128 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 128 16 = true := by decide +kernel

private theorem left13SideCheckedAt144 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 144 16 = true := by decide +kernel

private theorem left13SideCheckedAt160 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 160 4 = true := by decide +kernel

private theorem left13SideCheckedAt0Size32 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left13SideCheckedAt0 left13SideCheckedAt16

private theorem left13SideCheckedAt32Size32 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left13SideCheckedAt32 left13SideCheckedAt48

private theorem left13SideCheckedAt64Size32 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left13SideCheckedAt64 left13SideCheckedAt80

private theorem left13SideCheckedAt96Size32 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left13SideCheckedAt96 left13SideCheckedAt112

private theorem left13SideCheckedAt128Size32 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left13SideCheckedAt128 left13SideCheckedAt144

private theorem left13SideCheckedAt0Size64 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left13SideCheckedAt0Size32 left13SideCheckedAt32Size32

private theorem left13SideCheckedAt64Size64 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left13SideCheckedAt64Size32 left13SideCheckedAt96Size32

private theorem left13SideCheckedAt128Size36 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 128 36 = true :=
  @audit_join _ 128 32 4 left13SideCheckedAt128Size32 left13SideCheckedAt160

private theorem left13SideCheckedAt0Size128 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left13SideCheckedAt0Size64 left13SideCheckedAt64Size64

private theorem left13SideCheckedAt0Size164 : audit (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) 0 164 = true :=
  @audit_join _ 0 128 36 left13SideCheckedAt0Size128 left13SideCheckedAt128Size36

theorem left13SideChecked : ∀ i < left13Cache.portBook.size, (SideCache.validAt left13Sides left13Crossing left13Layout left13Cache) i = true :=
  fun i hi => audit_at left13SideCheckedAt0Size164 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left14SideCheckedAt0 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 0 16 = true := by decide +kernel

private theorem left14SideCheckedAt16 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 16 16 = true := by decide +kernel

private theorem left14SideCheckedAt32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 32 16 = true := by decide +kernel

private theorem left14SideCheckedAt48 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 48 16 = true := by decide +kernel

private theorem left14SideCheckedAt64 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 64 16 = true := by decide +kernel

private theorem left14SideCheckedAt80 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 80 16 = true := by decide +kernel

private theorem left14SideCheckedAt96 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 96 16 = true := by decide +kernel

private theorem left14SideCheckedAt112 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 112 16 = true := by decide +kernel

private theorem left14SideCheckedAt128 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 128 16 = true := by decide +kernel

private theorem left14SideCheckedAt144 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 144 16 = true := by decide +kernel

private theorem left14SideCheckedAt160 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 160 16 = true := by decide +kernel

private theorem left14SideCheckedAt176 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 176 16 = true := by decide +kernel

private theorem left14SideCheckedAt192 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 192 16 = true := by decide +kernel

private theorem left14SideCheckedAt208 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 208 14 = true := by decide +kernel

private theorem left14SideCheckedAt0Size32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left14SideCheckedAt0 left14SideCheckedAt16

private theorem left14SideCheckedAt32Size32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left14SideCheckedAt32 left14SideCheckedAt48

private theorem left14SideCheckedAt64Size32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left14SideCheckedAt64 left14SideCheckedAt80

private theorem left14SideCheckedAt96Size32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left14SideCheckedAt96 left14SideCheckedAt112

private theorem left14SideCheckedAt128Size32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left14SideCheckedAt128 left14SideCheckedAt144

private theorem left14SideCheckedAt160Size32 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left14SideCheckedAt160 left14SideCheckedAt176

private theorem left14SideCheckedAt192Size30 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 192 30 = true :=
  @audit_join _ 192 16 14 left14SideCheckedAt192 left14SideCheckedAt208

private theorem left14SideCheckedAt0Size64 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left14SideCheckedAt0Size32 left14SideCheckedAt32Size32

private theorem left14SideCheckedAt64Size64 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left14SideCheckedAt64Size32 left14SideCheckedAt96Size32

private theorem left14SideCheckedAt128Size64 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left14SideCheckedAt128Size32 left14SideCheckedAt160Size32

private theorem left14SideCheckedAt0Size128 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left14SideCheckedAt0Size64 left14SideCheckedAt64Size64

private theorem left14SideCheckedAt128Size94 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 128 94 = true :=
  @audit_join _ 128 64 30 left14SideCheckedAt128Size64 left14SideCheckedAt192Size30

private theorem left14SideCheckedAt0Size222 : audit (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) 0 222 = true :=
  @audit_join _ 0 128 94 left14SideCheckedAt0Size128 left14SideCheckedAt128Size94

theorem left14SideChecked : ∀ i < left14Cache.portBook.size, (SideCache.validAt left14Sides left14Crossing left14Layout left14Cache) i = true :=
  fun i hi => audit_at left14SideCheckedAt0Size222 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left15SideCheckedAt0 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 0 16 = true := by decide +kernel

private theorem left15SideCheckedAt16 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 16 16 = true := by decide +kernel

private theorem left15SideCheckedAt32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 32 16 = true := by decide +kernel

private theorem left15SideCheckedAt48 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 48 16 = true := by decide +kernel

private theorem left15SideCheckedAt64 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 64 16 = true := by decide +kernel

private theorem left15SideCheckedAt80 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 80 16 = true := by decide +kernel

private theorem left15SideCheckedAt96 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 96 16 = true := by decide +kernel

private theorem left15SideCheckedAt112 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 112 16 = true := by decide +kernel

private theorem left15SideCheckedAt128 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 128 16 = true := by decide +kernel

private theorem left15SideCheckedAt144 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 144 16 = true := by decide +kernel

private theorem left15SideCheckedAt160 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 160 16 = true := by decide +kernel

private theorem left15SideCheckedAt176 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 176 16 = true := by decide +kernel

private theorem left15SideCheckedAt192 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 192 16 = true := by decide +kernel

private theorem left15SideCheckedAt208 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 208 16 = true := by decide +kernel

private theorem left15SideCheckedAt0Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left15SideCheckedAt0 left15SideCheckedAt16

private theorem left15SideCheckedAt32Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left15SideCheckedAt32 left15SideCheckedAt48

private theorem left15SideCheckedAt64Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left15SideCheckedAt64 left15SideCheckedAt80

private theorem left15SideCheckedAt96Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left15SideCheckedAt96 left15SideCheckedAt112

private theorem left15SideCheckedAt128Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left15SideCheckedAt128 left15SideCheckedAt144

private theorem left15SideCheckedAt160Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left15SideCheckedAt160 left15SideCheckedAt176

private theorem left15SideCheckedAt192Size32 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left15SideCheckedAt192 left15SideCheckedAt208

private theorem left15SideCheckedAt0Size64 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left15SideCheckedAt0Size32 left15SideCheckedAt32Size32

private theorem left15SideCheckedAt64Size64 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left15SideCheckedAt64Size32 left15SideCheckedAt96Size32

private theorem left15SideCheckedAt128Size64 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left15SideCheckedAt128Size32 left15SideCheckedAt160Size32

private theorem left15SideCheckedAt0Size128 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left15SideCheckedAt0Size64 left15SideCheckedAt64Size64

private theorem left15SideCheckedAt128Size96 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 128 96 = true :=
  @audit_join _ 128 64 32 left15SideCheckedAt128Size64 left15SideCheckedAt192Size32

private theorem left15SideCheckedAt0Size224 : audit (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) 0 224 = true :=
  @audit_join _ 0 128 96 left15SideCheckedAt0Size128 left15SideCheckedAt128Size96

theorem left15SideChecked : ∀ i < left15Cache.portBook.size, (SideCache.validAt left15Sides left15Crossing left15Layout left15Cache) i = true :=
  fun i hi => audit_at left15SideCheckedAt0Size224 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left16SideCheckedAt0 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 0 16 = true := by decide +kernel

private theorem left16SideCheckedAt16 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 16 16 = true := by decide +kernel

private theorem left16SideCheckedAt32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 32 16 = true := by decide +kernel

private theorem left16SideCheckedAt48 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 48 16 = true := by decide +kernel

private theorem left16SideCheckedAt64 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 64 16 = true := by decide +kernel

private theorem left16SideCheckedAt80 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 80 16 = true := by decide +kernel

private theorem left16SideCheckedAt96 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 96 16 = true := by decide +kernel

private theorem left16SideCheckedAt112 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 112 16 = true := by decide +kernel

private theorem left16SideCheckedAt128 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 128 16 = true := by decide +kernel

private theorem left16SideCheckedAt144 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 144 16 = true := by decide +kernel

private theorem left16SideCheckedAt160 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 160 16 = true := by decide +kernel

private theorem left16SideCheckedAt176 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 176 16 = true := by decide +kernel

private theorem left16SideCheckedAt192 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 192 16 = true := by decide +kernel

private theorem left16SideCheckedAt208 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 208 16 = true := by decide +kernel

private theorem left16SideCheckedAt224 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 224 16 = true := by decide +kernel

private theorem left16SideCheckedAt240 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 240 12 = true := by decide +kernel

private theorem left16SideCheckedAt0Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left16SideCheckedAt0 left16SideCheckedAt16

private theorem left16SideCheckedAt32Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left16SideCheckedAt32 left16SideCheckedAt48

private theorem left16SideCheckedAt64Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left16SideCheckedAt64 left16SideCheckedAt80

private theorem left16SideCheckedAt96Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left16SideCheckedAt96 left16SideCheckedAt112

private theorem left16SideCheckedAt128Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left16SideCheckedAt128 left16SideCheckedAt144

private theorem left16SideCheckedAt160Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left16SideCheckedAt160 left16SideCheckedAt176

private theorem left16SideCheckedAt192Size32 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left16SideCheckedAt192 left16SideCheckedAt208

private theorem left16SideCheckedAt224Size28 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 224 28 = true :=
  @audit_join _ 224 16 12 left16SideCheckedAt224 left16SideCheckedAt240

private theorem left16SideCheckedAt0Size64 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left16SideCheckedAt0Size32 left16SideCheckedAt32Size32

private theorem left16SideCheckedAt64Size64 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left16SideCheckedAt64Size32 left16SideCheckedAt96Size32

private theorem left16SideCheckedAt128Size64 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left16SideCheckedAt128Size32 left16SideCheckedAt160Size32

private theorem left16SideCheckedAt192Size60 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 192 60 = true :=
  @audit_join _ 192 32 28 left16SideCheckedAt192Size32 left16SideCheckedAt224Size28

private theorem left16SideCheckedAt0Size128 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left16SideCheckedAt0Size64 left16SideCheckedAt64Size64

private theorem left16SideCheckedAt128Size124 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 128 124 = true :=
  @audit_join _ 128 64 60 left16SideCheckedAt128Size64 left16SideCheckedAt192Size60

private theorem left16SideCheckedAt0Size252 : audit (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) 0 252 = true :=
  @audit_join _ 0 128 124 left16SideCheckedAt0Size128 left16SideCheckedAt128Size124

theorem left16SideChecked : ∀ i < left16Cache.portBook.size, (SideCache.validAt left16Sides left16Crossing left16Layout left16Cache) i = true :=
  fun i hi => audit_at left16SideCheckedAt0Size252 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
