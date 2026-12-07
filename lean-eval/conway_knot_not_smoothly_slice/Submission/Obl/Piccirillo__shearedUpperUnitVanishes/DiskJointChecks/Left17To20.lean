-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left17JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left17JointPart4To6
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left18JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left18JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left19JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left19JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left19JointPart8
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left20JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left20JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left20JointPart8To11

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left17JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left17Sides left17Pairs left17Crossing left17Layout left17Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left17JointPart0 Parts.left17JointPart1

private theorem left17JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left17Sides left17Pairs left17Crossing left17Layout left17Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left17JointPart2 Parts.left17JointPart3

private theorem left17JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left17Sides left17Pairs left17Crossing left17Layout left17Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left17JointPart4 Parts.left17JointPart5

private theorem left17JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left17Sides left17Pairs left17Crossing left17Layout left17Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left17JointChunkAt0Count1008 left17JointChunkAt1008Count1008

private theorem left17JointChunkAt2016Count1069 : audit (CachedLift.check ShapeTables.pairs 42029 left17Sides left17Pairs left17Crossing left17Layout left17Cache) 2016 1069 = true :=
  @audit_join _ 2016 1008 61 left17JointChunkAt2016Count1008 Parts.left17JointPart6

private theorem left17Joint0N3085 : audit (CachedLift.check ShapeTables.pairs 42029 left17Sides left17Pairs left17Crossing left17Layout left17Cache) 0 3085 = true :=
  @audit_join _ 0 2016 1069 left17JointChunkAt0Count2016 left17JointChunkAt2016Count1069

theorem left17JointEntries : ∀ i < left17Cache.liftBook.size, (Joint.entryCheck left17Crossing left17Layout left17Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left17SideChecked (audit_at left17Joint0N3085 (Nat.zero_le i) hi)

theorem left17JointLabels : ∀ i < left17Cache.liftBook.size, labelCheck left17Crossing left17Layout left17Cache i = true :=
  fun i hi => CachedLift.labels left17SideChecked (audit_at left17Joint0N3085 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left18JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left18JointPart0 Parts.left18JointPart1

private theorem left18JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left18JointPart2 Parts.left18JointPart3

private theorem left18JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left18JointPart4 Parts.left18JointPart5

private theorem left18JointChunkAt3024Count616 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 3024 616 = true :=
  @audit_join _ 3024 504 112 Parts.left18JointPart6 Parts.left18JointPart7

private theorem left18JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left18JointChunkAt0Count1008 left18JointChunkAt1008Count1008

private theorem left18JointChunkAt2016Count1624 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 2016 1624 = true :=
  @audit_join _ 2016 1008 616 left18JointChunkAt2016Count1008 left18JointChunkAt3024Count616

private theorem left18Joint0N3640 : audit (CachedLift.check ShapeTables.pairs 42029 left18Sides left18Pairs left18Crossing left18Layout left18Cache) 0 3640 = true :=
  @audit_join _ 0 2016 1624 left18JointChunkAt0Count2016 left18JointChunkAt2016Count1624

theorem left18JointEntries : ∀ i < left18Cache.liftBook.size, (Joint.entryCheck left18Crossing left18Layout left18Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left18SideChecked (audit_at left18Joint0N3640 (Nat.zero_le i) hi)

theorem left18JointLabels : ∀ i < left18Cache.liftBook.size, labelCheck left18Crossing left18Layout left18Cache i = true :=
  fun i hi => CachedLift.labels left18SideChecked (audit_at left18Joint0N3640 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left19JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left19JointPart0 Parts.left19JointPart1

private theorem left19JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left19JointPart2 Parts.left19JointPart3

private theorem left19JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left19JointPart4 Parts.left19JointPart5

private theorem left19JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left19JointPart6 Parts.left19JointPart7

private theorem left19JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left19JointChunkAt0Count1008 left19JointChunkAt1008Count1008

private theorem left19JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left19JointChunkAt2016Count1008 left19JointChunkAt3024Count1008

private theorem left19JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left19JointChunkAt0Count2016 left19JointChunkAt2016Count2016

private theorem left19Joint0N4406 : audit (CachedLift.check ShapeTables.pairs 42029 left19Sides left19Pairs left19Crossing left19Layout left19Cache) 0 4406 = true :=
  @audit_join _ 0 4032 374 left19JointChunkAt0Count4032 Parts.left19JointPart8

theorem left19JointEntries : ∀ i < left19Cache.liftBook.size, (Joint.entryCheck left19Crossing left19Layout left19Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left19SideChecked (audit_at left19Joint0N4406 (Nat.zero_le i) hi)

theorem left19JointLabels : ∀ i < left19Cache.liftBook.size, labelCheck left19Crossing left19Layout left19Cache i = true :=
  fun i hi => CachedLift.labels left19SideChecked (audit_at left19Joint0N4406 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left20JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left20JointPart0 Parts.left20JointPart1

private theorem left20JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left20JointPart2 Parts.left20JointPart3

private theorem left20JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left20JointPart4 Parts.left20JointPart5

private theorem left20JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left20JointPart6 Parts.left20JointPart7

private theorem left20JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left20JointPart8 Parts.left20JointPart9

private theorem left20JointChunkAt5040Count778 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 5040 778 = true :=
  @audit_join _ 5040 504 274 Parts.left20JointPart10 Parts.left20JointPart11

private theorem left20JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left20JointChunkAt0Count1008 left20JointChunkAt1008Count1008

private theorem left20JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left20JointChunkAt2016Count1008 left20JointChunkAt3024Count1008

private theorem left20JointChunkAt4032Count1786 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 4032 1786 = true :=
  @audit_join _ 4032 1008 778 left20JointChunkAt4032Count1008 left20JointChunkAt5040Count778

private theorem left20JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left20JointChunkAt0Count2016 left20JointChunkAt2016Count2016

private theorem left20Joint0N5818 : audit (CachedLift.check ShapeTables.pairs 42029 left20Sides left20Pairs left20Crossing left20Layout left20Cache) 0 5818 = true :=
  @audit_join _ 0 4032 1786 left20JointChunkAt0Count4032 left20JointChunkAt4032Count1786

theorem left20JointEntries : ∀ i < left20Cache.liftBook.size, (Joint.entryCheck left20Crossing left20Layout left20Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left20SideChecked (audit_at left20Joint0N5818 (Nat.zero_le i) hi)

theorem left20JointLabels : ∀ i < left20Cache.liftBook.size, labelCheck left20Crossing left20Layout left20Cache i = true :=
  fun i hi => CachedLift.labels left20SideChecked (audit_at left20Joint0N5818 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
