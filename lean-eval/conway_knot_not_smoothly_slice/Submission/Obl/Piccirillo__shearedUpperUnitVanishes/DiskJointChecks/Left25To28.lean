-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left25JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left25JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left25JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left25JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left25JointPart16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left26JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left26JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left26JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left26JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left26JointPart16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left27JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left27JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left27JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left27JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left27JointPart16To18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left28JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left28JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left28JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left28JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left28JointPart16To19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left28JointPart20

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left25JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left25JointPart0 Parts.left25JointPart1

private theorem left25JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left25JointPart2 Parts.left25JointPart3

private theorem left25JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left25JointPart4 Parts.left25JointPart5

private theorem left25JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left25JointPart6 Parts.left25JointPart7

private theorem left25JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left25JointPart8 Parts.left25JointPart9

private theorem left25JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left25JointPart10 Parts.left25JointPart11

private theorem left25JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left25JointPart12 Parts.left25JointPart13

private theorem left25JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left25JointPart14 Parts.left25JointPart15

private theorem left25JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left25JointChunkAt0Count1008 left25JointChunkAt1008Count1008

private theorem left25JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left25JointChunkAt2016Count1008 left25JointChunkAt3024Count1008

private theorem left25JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left25JointChunkAt4032Count1008 left25JointChunkAt5040Count1008

private theorem left25JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left25JointChunkAt6048Count1008 left25JointChunkAt7056Count1008

private theorem left25JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left25JointChunkAt0Count2016 left25JointChunkAt2016Count2016

private theorem left25JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left25JointChunkAt4032Count2016 left25JointChunkAt6048Count2016

private theorem left25JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left25JointChunkAt0Count4032 left25JointChunkAt4032Count4032

private theorem left25Joint0N8491 : audit (CachedLift.check ShapeTables.pairs 42029 left25Sides left25Pairs left25Crossing left25Layout left25Cache) 0 8491 = true :=
  @audit_join _ 0 8064 427 left25JointChunkAt0Count8064 Parts.left25JointPart16

theorem left25JointEntries : ∀ i < left25Cache.liftBook.size, (Joint.entryCheck left25Crossing left25Layout left25Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left25SideChecked (audit_at left25Joint0N8491 (Nat.zero_le i) hi)

theorem left25JointLabels : ∀ i < left25Cache.liftBook.size, labelCheck left25Crossing left25Layout left25Cache i = true :=
  fun i hi => CachedLift.labels left25SideChecked (audit_at left25Joint0N8491 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left26JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left26JointPart0 Parts.left26JointPart1

private theorem left26JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left26JointPart2 Parts.left26JointPart3

private theorem left26JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left26JointPart4 Parts.left26JointPart5

private theorem left26JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left26JointPart6 Parts.left26JointPart7

private theorem left26JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left26JointPart8 Parts.left26JointPart9

private theorem left26JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left26JointPart10 Parts.left26JointPart11

private theorem left26JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left26JointPart12 Parts.left26JointPart13

private theorem left26JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left26JointPart14 Parts.left26JointPart15

private theorem left26JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left26JointChunkAt0Count1008 left26JointChunkAt1008Count1008

private theorem left26JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left26JointChunkAt2016Count1008 left26JointChunkAt3024Count1008

private theorem left26JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left26JointChunkAt4032Count1008 left26JointChunkAt5040Count1008

private theorem left26JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left26JointChunkAt6048Count1008 left26JointChunkAt7056Count1008

private theorem left26JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left26JointChunkAt0Count2016 left26JointChunkAt2016Count2016

private theorem left26JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left26JointChunkAt4032Count2016 left26JointChunkAt6048Count2016

private theorem left26JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left26JointChunkAt0Count4032 left26JointChunkAt4032Count4032

private theorem left26Joint0N8473 : audit (CachedLift.check ShapeTables.pairs 42029 left26Sides left26Pairs left26Crossing left26Layout left26Cache) 0 8473 = true :=
  @audit_join _ 0 8064 409 left26JointChunkAt0Count8064 Parts.left26JointPart16

theorem left26JointEntries : ∀ i < left26Cache.liftBook.size, (Joint.entryCheck left26Crossing left26Layout left26Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left26SideChecked (audit_at left26Joint0N8473 (Nat.zero_le i) hi)

theorem left26JointLabels : ∀ i < left26Cache.liftBook.size, labelCheck left26Crossing left26Layout left26Cache i = true :=
  fun i hi => CachedLift.labels left26SideChecked (audit_at left26Joint0N8473 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left27JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left27JointPart0 Parts.left27JointPart1

private theorem left27JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left27JointPart2 Parts.left27JointPart3

private theorem left27JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left27JointPart4 Parts.left27JointPart5

private theorem left27JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left27JointPart6 Parts.left27JointPart7

private theorem left27JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left27JointPart8 Parts.left27JointPart9

private theorem left27JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left27JointPart10 Parts.left27JointPart11

private theorem left27JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left27JointPart12 Parts.left27JointPart13

private theorem left27JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left27JointPart14 Parts.left27JointPart15

private theorem left27JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.left27JointPart16 Parts.left27JointPart17

private theorem left27JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left27JointChunkAt0Count1008 left27JointChunkAt1008Count1008

private theorem left27JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left27JointChunkAt2016Count1008 left27JointChunkAt3024Count1008

private theorem left27JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left27JointChunkAt4032Count1008 left27JointChunkAt5040Count1008

private theorem left27JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left27JointChunkAt6048Count1008 left27JointChunkAt7056Count1008

private theorem left27JointChunkAt8064Count1402 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 8064 1402 = true :=
  @audit_join _ 8064 1008 394 left27JointChunkAt8064Count1008 Parts.left27JointPart18

private theorem left27JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left27JointChunkAt0Count2016 left27JointChunkAt2016Count2016

private theorem left27JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left27JointChunkAt4032Count2016 left27JointChunkAt6048Count2016

private theorem left27JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left27JointChunkAt0Count4032 left27JointChunkAt4032Count4032

private theorem left27Joint0N9466 : audit (CachedLift.check ShapeTables.pairs 42029 left27Sides left27Pairs left27Crossing left27Layout left27Cache) 0 9466 = true :=
  @audit_join _ 0 8064 1402 left27JointChunkAt0Count8064 left27JointChunkAt8064Count1402

theorem left27JointEntries : ∀ i < left27Cache.liftBook.size, (Joint.entryCheck left27Crossing left27Layout left27Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left27SideChecked (audit_at left27Joint0N9466 (Nat.zero_le i) hi)

theorem left27JointLabels : ∀ i < left27Cache.liftBook.size, labelCheck left27Crossing left27Layout left27Cache i = true :=
  fun i hi => CachedLift.labels left27SideChecked (audit_at left27Joint0N9466 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left28JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left28JointPart0 Parts.left28JointPart1

private theorem left28JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left28JointPart2 Parts.left28JointPart3

private theorem left28JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left28JointPart4 Parts.left28JointPart5

private theorem left28JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left28JointPart6 Parts.left28JointPart7

private theorem left28JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left28JointPart8 Parts.left28JointPart9

private theorem left28JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left28JointPart10 Parts.left28JointPart11

private theorem left28JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left28JointPart12 Parts.left28JointPart13

private theorem left28JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left28JointPart14 Parts.left28JointPart15

private theorem left28JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.left28JointPart16 Parts.left28JointPart17

private theorem left28JointChunkAt9072Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 9072 1008 = true :=
  @audit_join _ 9072 504 504 Parts.left28JointPart18 Parts.left28JointPart19

private theorem left28JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left28JointChunkAt0Count1008 left28JointChunkAt1008Count1008

private theorem left28JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left28JointChunkAt2016Count1008 left28JointChunkAt3024Count1008

private theorem left28JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left28JointChunkAt4032Count1008 left28JointChunkAt5040Count1008

private theorem left28JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left28JointChunkAt6048Count1008 left28JointChunkAt7056Count1008

private theorem left28JointChunkAt8064Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 8064 2016 = true :=
  @audit_join _ 8064 1008 1008 left28JointChunkAt8064Count1008 left28JointChunkAt9072Count1008

private theorem left28JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left28JointChunkAt0Count2016 left28JointChunkAt2016Count2016

private theorem left28JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left28JointChunkAt4032Count2016 left28JointChunkAt6048Count2016

private theorem left28JointChunkAt8064Count2091 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 8064 2091 = true :=
  @audit_join _ 8064 2016 75 left28JointChunkAt8064Count2016 Parts.left28JointPart20

private theorem left28JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left28JointChunkAt0Count4032 left28JointChunkAt4032Count4032

private theorem left28Joint0N10155 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 0 10155 = true :=
  @audit_join _ 0 8064 2091 left28JointChunkAt0Count8064 left28JointChunkAt8064Count2091

theorem left28JointEntries : ∀ i < left28Cache.liftBook.size, (Joint.entryCheck left28Crossing left28Layout left28Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left28SideChecked (audit_at left28Joint0N10155 (Nat.zero_le i) hi)

theorem left28JointLabels : ∀ i < left28Cache.liftBook.size, labelCheck left28Crossing left28Layout left28Cache i = true :=
  fun i hi => CachedLift.labels left28SideChecked (audit_at left28Joint0N10155 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
