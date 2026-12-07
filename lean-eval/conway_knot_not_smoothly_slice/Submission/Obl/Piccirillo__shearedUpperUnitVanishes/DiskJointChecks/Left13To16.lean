-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left13JointPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left14JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left14JointPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left15JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left15JointPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left16JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left16JointPart4To6

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left13JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left13JointPart0 Parts.left13JointPart1

private theorem left13Joint0N1396 : audit (CachedLift.check ShapeTables.pairs 42029 left13Sides left13Pairs left13Crossing left13Layout left13Cache) 0 1396 = true :=
  @audit_join _ 0 1008 388 left13JointChunkAt0Count1008 Parts.left13JointPart2

theorem left13JointEntries : ∀ i < left13Cache.liftBook.size, (Joint.entryCheck left13Crossing left13Layout left13Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left13SideChecked (audit_at left13Joint0N1396 (Nat.zero_le i) hi)

theorem left13JointLabels : ∀ i < left13Cache.liftBook.size, labelCheck left13Crossing left13Layout left13Cache i = true :=
  fun i hi => CachedLift.labels left13SideChecked (audit_at left13Joint0N1396 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left14JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left14JointPart0 Parts.left14JointPart1

private theorem left14JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left14JointPart2 Parts.left14JointPart3

private theorem left14JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left14JointChunkAt0Count1008 left14JointChunkAt1008Count1008

private theorem left14Joint0N2408 : audit (CachedLift.check ShapeTables.pairs 42029 left14Sides left14Pairs left14Crossing left14Layout left14Cache) 0 2408 = true :=
  @audit_join _ 0 2016 392 left14JointChunkAt0Count2016 Parts.left14JointPart4

theorem left14JointEntries : ∀ i < left14Cache.liftBook.size, (Joint.entryCheck left14Crossing left14Layout left14Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left14SideChecked (audit_at left14Joint0N2408 (Nat.zero_le i) hi)

theorem left14JointLabels : ∀ i < left14Cache.liftBook.size, labelCheck left14Crossing left14Layout left14Cache i = true :=
  fun i hi => CachedLift.labels left14SideChecked (audit_at left14Joint0N2408 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left15JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left15Sides left15Pairs left15Crossing left15Layout left15Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left15JointPart0 Parts.left15JointPart1

private theorem left15JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left15Sides left15Pairs left15Crossing left15Layout left15Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left15JointPart2 Parts.left15JointPart3

private theorem left15JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left15Sides left15Pairs left15Crossing left15Layout left15Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left15JointChunkAt0Count1008 left15JointChunkAt1008Count1008

private theorem left15Joint0N2414 : audit (CachedLift.check ShapeTables.pairs 42029 left15Sides left15Pairs left15Crossing left15Layout left15Cache) 0 2414 = true :=
  @audit_join _ 0 2016 398 left15JointChunkAt0Count2016 Parts.left15JointPart4

theorem left15JointEntries : ∀ i < left15Cache.liftBook.size, (Joint.entryCheck left15Crossing left15Layout left15Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left15SideChecked (audit_at left15Joint0N2414 (Nat.zero_le i) hi)

theorem left15JointLabels : ∀ i < left15Cache.liftBook.size, labelCheck left15Crossing left15Layout left15Cache i = true :=
  fun i hi => CachedLift.labels left15SideChecked (audit_at left15Joint0N2414 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left16JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left16Sides left16Pairs left16Crossing left16Layout left16Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left16JointPart0 Parts.left16JointPart1

private theorem left16JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left16Sides left16Pairs left16Crossing left16Layout left16Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left16JointPart2 Parts.left16JointPart3

private theorem left16JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left16Sides left16Pairs left16Crossing left16Layout left16Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left16JointPart4 Parts.left16JointPart5

private theorem left16JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left16Sides left16Pairs left16Crossing left16Layout left16Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left16JointChunkAt0Count1008 left16JointChunkAt1008Count1008

private theorem left16JointChunkAt2016Count1096 : audit (CachedLift.check ShapeTables.pairs 42029 left16Sides left16Pairs left16Crossing left16Layout left16Cache) 2016 1096 = true :=
  @audit_join _ 2016 1008 88 left16JointChunkAt2016Count1008 Parts.left16JointPart6

private theorem left16Joint0N3112 : audit (CachedLift.check ShapeTables.pairs 42029 left16Sides left16Pairs left16Crossing left16Layout left16Cache) 0 3112 = true :=
  @audit_join _ 0 2016 1096 left16JointChunkAt0Count2016 left16JointChunkAt2016Count1096

theorem left16JointEntries : ∀ i < left16Cache.liftBook.size, (Joint.entryCheck left16Crossing left16Layout left16Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left16SideChecked (audit_at left16Joint0N3112 (Nat.zero_le i) hi)

theorem left16JointLabels : ∀ i < left16Cache.liftBook.size, labelCheck left16Crossing left16Layout left16Cache i = true :=
  fun i hi => CachedLift.labels left16SideChecked (audit_at left16Joint0N3112 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
