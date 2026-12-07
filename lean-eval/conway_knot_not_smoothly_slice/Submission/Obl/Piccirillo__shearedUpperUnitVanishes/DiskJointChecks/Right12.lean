-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right12

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskJointChecks/Right12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right12Joint0 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 0 24 = true := by decide +kernel

private theorem right12Joint24 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 24 24 = true := by decide +kernel

private theorem right12Joint48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 48 24 = true := by decide +kernel

private theorem right12Joint72 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 72 24 = true := by decide +kernel

private theorem right12Joint96 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 96 24 = true := by decide +kernel

private theorem right12Joint120 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 120 24 = true := by decide +kernel

private theorem right12Joint144 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 144 24 = true := by decide +kernel

private theorem right12Joint168 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 168 24 = true := by decide +kernel

private theorem right12Joint192 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 192 24 = true := by decide +kernel

private theorem right12Joint216 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 216 24 = true := by decide +kernel

private theorem right12Joint240 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 240 24 = true := by decide +kernel

private theorem right12Joint264 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 264 24 = true := by decide +kernel

private theorem right12Joint288 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 288 24 = true := by decide +kernel

private theorem right12Joint312 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 312 24 = true := by decide +kernel

private theorem right12Joint336 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 336 24 = true := by decide +kernel

private theorem right12Joint360 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 360 24 = true := by decide +kernel

private theorem right12Joint384 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 384 24 = true := by decide +kernel

private theorem right12Joint408 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 408 6 = true := by decide +kernel

private theorem right12Joint0N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 0 48 = true :=
  @audit_join _ 0 24 24 right12Joint0 right12Joint24

private theorem right12Joint48N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 48 48 = true :=
  @audit_join _ 48 24 24 right12Joint48 right12Joint72

private theorem right12Joint96N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 96 48 = true :=
  @audit_join _ 96 24 24 right12Joint96 right12Joint120

private theorem right12Joint144N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 144 48 = true :=
  @audit_join _ 144 24 24 right12Joint144 right12Joint168

private theorem right12Joint192N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 192 48 = true :=
  @audit_join _ 192 24 24 right12Joint192 right12Joint216

private theorem right12Joint240N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 240 48 = true :=
  @audit_join _ 240 24 24 right12Joint240 right12Joint264

private theorem right12Joint288N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 288 48 = true :=
  @audit_join _ 288 24 24 right12Joint288 right12Joint312

private theorem right12Joint336N48 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 336 48 = true :=
  @audit_join _ 336 24 24 right12Joint336 right12Joint360

private theorem right12Joint384N30 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 384 30 = true :=
  @audit_join _ 384 24 6 right12Joint384 right12Joint408

private theorem right12Joint0N96 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 0 96 = true :=
  @audit_join _ 0 48 48 right12Joint0N48 right12Joint48N48

private theorem right12Joint96N96 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 96 96 = true :=
  @audit_join _ 96 48 48 right12Joint96N48 right12Joint144N48

private theorem right12Joint192N96 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 192 96 = true :=
  @audit_join _ 192 48 48 right12Joint192N48 right12Joint240N48

private theorem right12Joint288N96 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 288 96 = true :=
  @audit_join _ 288 48 48 right12Joint288N48 right12Joint336N48

private theorem right12Joint0N192 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right12Joint0N96 right12Joint96N96

private theorem right12Joint192N192 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 192 192 = true :=
  @audit_join _ 192 96 96 right12Joint192N96 right12Joint288N96

private theorem right12Joint0N384 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 0 384 = true :=
  @audit_join _ 0 192 192 right12Joint0N192 right12Joint192N192

private theorem right12Joint0N414 : audit (CachedLift.check ShapeTables.pairs 42029 right12Sides right12Pairs right12Crossing right12Layout right12Cache) 0 414 = true :=
  @audit_join _ 0 384 30 right12Joint0N384 right12Joint384N30

theorem right12JointEntries : ∀ i < right12Cache.liftBook.size, (Joint.entryCheck right12Crossing right12Layout right12Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right12SideChecked (audit_at right12Joint0N414 (Nat.zero_le i) hi)

theorem right12JointLabels : ∀ i < right12Cache.liftBook.size, labelCheck right12Crossing right12Layout right12Cache i = true :=
  fun i hi => CachedLift.labels right12SideChecked (audit_at right12Joint0N414 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
