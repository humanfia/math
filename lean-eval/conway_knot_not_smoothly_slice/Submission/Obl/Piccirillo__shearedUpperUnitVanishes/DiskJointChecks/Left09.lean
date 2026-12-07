-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left09To12

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left09Joint0 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 0 24 = true := by decide +kernel

private theorem left09Joint24 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 24 24 = true := by decide +kernel

private theorem left09Joint48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 48 24 = true := by decide +kernel

private theorem left09Joint72 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 72 24 = true := by decide +kernel

private theorem left09Joint96 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 96 24 = true := by decide +kernel

private theorem left09Joint120 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 120 24 = true := by decide +kernel

private theorem left09Joint144 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 144 24 = true := by decide +kernel

private theorem left09Joint168 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 168 24 = true := by decide +kernel

private theorem left09Joint192 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 192 24 = true := by decide +kernel

private theorem left09Joint216 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 216 24 = true := by decide +kernel

private theorem left09Joint240 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 240 24 = true := by decide +kernel

private theorem left09Joint264 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 264 24 = true := by decide +kernel

private theorem left09Joint288 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 288 24 = true := by decide +kernel

private theorem left09Joint312 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 312 11 = true := by decide +kernel

private theorem left09Joint0N48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 0 48 = true :=
  @audit_join _ 0 24 24 left09Joint0 left09Joint24

private theorem left09Joint48N48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 48 48 = true :=
  @audit_join _ 48 24 24 left09Joint48 left09Joint72

private theorem left09Joint96N48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 96 48 = true :=
  @audit_join _ 96 24 24 left09Joint96 left09Joint120

private theorem left09Joint144N48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 144 48 = true :=
  @audit_join _ 144 24 24 left09Joint144 left09Joint168

private theorem left09Joint192N48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 192 48 = true :=
  @audit_join _ 192 24 24 left09Joint192 left09Joint216

private theorem left09Joint240N48 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 240 48 = true :=
  @audit_join _ 240 24 24 left09Joint240 left09Joint264

private theorem left09Joint288N35 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 288 35 = true :=
  @audit_join _ 288 24 11 left09Joint288 left09Joint312

private theorem left09Joint0N96 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 0 96 = true :=
  @audit_join _ 0 48 48 left09Joint0N48 left09Joint48N48

private theorem left09Joint96N96 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 96 96 = true :=
  @audit_join _ 96 48 48 left09Joint96N48 left09Joint144N48

private theorem left09Joint192N96 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 192 96 = true :=
  @audit_join _ 192 48 48 left09Joint192N48 left09Joint240N48

private theorem left09Joint0N192 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left09Joint0N96 left09Joint96N96

private theorem left09Joint192N131 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 192 131 = true :=
  @audit_join _ 192 96 35 left09Joint192N96 left09Joint288N35

private theorem left09Joint0N323 : audit (CachedLift.check ShapeTables.pairs 42029 left09Sides left09Pairs left09Crossing left09Layout left09Cache) 0 323 = true :=
  @audit_join _ 0 192 131 left09Joint0N192 left09Joint192N131

theorem left09JointEntries : ∀ i < left09Cache.liftBook.size, (Joint.entryCheck left09Crossing left09Layout left09Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left09SideChecked (audit_at left09Joint0N323 (Nat.zero_le i) hi)

theorem left09JointLabels : ∀ i < left09Cache.liftBook.size, labelCheck left09Crossing left09Layout left09Cache i = true :=
  fun i hi => CachedLift.labels left09SideChecked (audit_at left09Joint0N323 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
