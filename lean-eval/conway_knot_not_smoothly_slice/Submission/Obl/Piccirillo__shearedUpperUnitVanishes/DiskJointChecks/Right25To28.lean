-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right25JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right25JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right25JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right25JointPart12To13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right26JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right26JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right26JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right26JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right27JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right27JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right27JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right27JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right27JointPart16To17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right28JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right28JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right28JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right28JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right28JointPart16To19

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right25JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right25JointPart0 Parts.right25JointPart1

private theorem right25JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right25JointPart2 Parts.right25JointPart3

private theorem right25JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right25JointPart4 Parts.right25JointPart5

private theorem right25JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right25JointPart6 Parts.right25JointPart7

private theorem right25JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right25JointPart8 Parts.right25JointPart9

private theorem right25JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right25JointPart10 Parts.right25JointPart11

private theorem right25JointChunkAt6048Count877 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 6048 877 = true :=
  @audit_join _ 6048 504 373 Parts.right25JointPart12 Parts.right25JointPart13

private theorem right25JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right25JointChunkAt0Count1008 right25JointChunkAt1008Count1008

private theorem right25JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right25JointChunkAt2016Count1008 right25JointChunkAt3024Count1008

private theorem right25JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right25JointChunkAt4032Count1008 right25JointChunkAt5040Count1008

private theorem right25JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right25JointChunkAt0Count2016 right25JointChunkAt2016Count2016

private theorem right25JointChunkAt4032Count2893 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 4032 2893 = true :=
  @audit_join _ 4032 2016 877 right25JointChunkAt4032Count2016 right25JointChunkAt6048Count877

private theorem right25Joint0N6925 : audit (CachedLift.check ShapeTables.pairs 42029 right25Sides right25Pairs right25Crossing right25Layout right25Cache) 0 6925 = true :=
  @audit_join _ 0 4032 2893 right25JointChunkAt0Count4032 right25JointChunkAt4032Count2893

theorem right25JointEntries : ∀ i < right25Cache.liftBook.size, (Joint.entryCheck right25Crossing right25Layout right25Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right25SideChecked (audit_at right25Joint0N6925 (Nat.zero_le i) hi)

theorem right25JointLabels : ∀ i < right25Cache.liftBook.size, labelCheck right25Crossing right25Layout right25Cache i = true :=
  fun i hi => CachedLift.labels right25SideChecked (audit_at right25Joint0N6925 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right26JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right26JointPart0 Parts.right26JointPart1

private theorem right26JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right26JointPart2 Parts.right26JointPart3

private theorem right26JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right26JointPart4 Parts.right26JointPart5

private theorem right26JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right26JointPart6 Parts.right26JointPart7

private theorem right26JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right26JointPart8 Parts.right26JointPart9

private theorem right26JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right26JointPart10 Parts.right26JointPart11

private theorem right26JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.right26JointPart12 Parts.right26JointPart13

private theorem right26JointChunkAt7056Count661 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 7056 661 = true :=
  @audit_join _ 7056 504 157 Parts.right26JointPart14 Parts.right26JointPart15

private theorem right26JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right26JointChunkAt0Count1008 right26JointChunkAt1008Count1008

private theorem right26JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right26JointChunkAt2016Count1008 right26JointChunkAt3024Count1008

private theorem right26JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right26JointChunkAt4032Count1008 right26JointChunkAt5040Count1008

private theorem right26JointChunkAt6048Count1669 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 6048 1669 = true :=
  @audit_join _ 6048 1008 661 right26JointChunkAt6048Count1008 right26JointChunkAt7056Count661

private theorem right26JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right26JointChunkAt0Count2016 right26JointChunkAt2016Count2016

private theorem right26JointChunkAt4032Count3685 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 4032 3685 = true :=
  @audit_join _ 4032 2016 1669 right26JointChunkAt4032Count2016 right26JointChunkAt6048Count1669

private theorem right26Joint0N7717 : audit (CachedLift.check ShapeTables.pairs 42029 right26Sides right26Pairs right26Crossing right26Layout right26Cache) 0 7717 = true :=
  @audit_join _ 0 4032 3685 right26JointChunkAt0Count4032 right26JointChunkAt4032Count3685

theorem right26JointEntries : ∀ i < right26Cache.liftBook.size, (Joint.entryCheck right26Crossing right26Layout right26Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right26SideChecked (audit_at right26Joint0N7717 (Nat.zero_le i) hi)

theorem right26JointLabels : ∀ i < right26Cache.liftBook.size, labelCheck right26Crossing right26Layout right26Cache i = true :=
  fun i hi => CachedLift.labels right26SideChecked (audit_at right26Joint0N7717 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right27JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right27JointPart0 Parts.right27JointPart1

private theorem right27JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right27JointPart2 Parts.right27JointPart3

private theorem right27JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right27JointPart4 Parts.right27JointPart5

private theorem right27JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right27JointPart6 Parts.right27JointPart7

private theorem right27JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right27JointPart8 Parts.right27JointPart9

private theorem right27JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right27JointPart10 Parts.right27JointPart11

private theorem right27JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.right27JointPart12 Parts.right27JointPart13

private theorem right27JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.right27JointPart14 Parts.right27JointPart15

private theorem right27JointChunkAt8064Count786 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 8064 786 = true :=
  @audit_join _ 8064 504 282 Parts.right27JointPart16 Parts.right27JointPart17

private theorem right27JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right27JointChunkAt0Count1008 right27JointChunkAt1008Count1008

private theorem right27JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right27JointChunkAt2016Count1008 right27JointChunkAt3024Count1008

private theorem right27JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right27JointChunkAt4032Count1008 right27JointChunkAt5040Count1008

private theorem right27JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 right27JointChunkAt6048Count1008 right27JointChunkAt7056Count1008

private theorem right27JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right27JointChunkAt0Count2016 right27JointChunkAt2016Count2016

private theorem right27JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 right27JointChunkAt4032Count2016 right27JointChunkAt6048Count2016

private theorem right27JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 right27JointChunkAt0Count4032 right27JointChunkAt4032Count4032

private theorem right27Joint0N8850 : audit (CachedLift.check ShapeTables.pairs 42029 right27Sides right27Pairs right27Crossing right27Layout right27Cache) 0 8850 = true :=
  @audit_join _ 0 8064 786 right27JointChunkAt0Count8064 right27JointChunkAt8064Count786

theorem right27JointEntries : ∀ i < right27Cache.liftBook.size, (Joint.entryCheck right27Crossing right27Layout right27Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right27SideChecked (audit_at right27Joint0N8850 (Nat.zero_le i) hi)

theorem right27JointLabels : ∀ i < right27Cache.liftBook.size, labelCheck right27Crossing right27Layout right27Cache i = true :=
  fun i hi => CachedLift.labels right27SideChecked (audit_at right27Joint0N8850 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right28JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right28JointPart0 Parts.right28JointPart1

private theorem right28JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right28JointPart2 Parts.right28JointPart3

private theorem right28JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right28JointPart4 Parts.right28JointPart5

private theorem right28JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right28JointPart6 Parts.right28JointPart7

private theorem right28JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right28JointPart8 Parts.right28JointPart9

private theorem right28JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right28JointPart10 Parts.right28JointPart11

private theorem right28JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.right28JointPart12 Parts.right28JointPart13

private theorem right28JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.right28JointPart14 Parts.right28JointPart15

private theorem right28JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.right28JointPart16 Parts.right28JointPart17

private theorem right28JointChunkAt9072Count722 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 9072 722 = true :=
  @audit_join _ 9072 504 218 Parts.right28JointPart18 Parts.right28JointPart19

private theorem right28JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right28JointChunkAt0Count1008 right28JointChunkAt1008Count1008

private theorem right28JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right28JointChunkAt2016Count1008 right28JointChunkAt3024Count1008

private theorem right28JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right28JointChunkAt4032Count1008 right28JointChunkAt5040Count1008

private theorem right28JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 right28JointChunkAt6048Count1008 right28JointChunkAt7056Count1008

private theorem right28JointChunkAt8064Count1730 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 8064 1730 = true :=
  @audit_join _ 8064 1008 722 right28JointChunkAt8064Count1008 right28JointChunkAt9072Count722

private theorem right28JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right28JointChunkAt0Count2016 right28JointChunkAt2016Count2016

private theorem right28JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 right28JointChunkAt4032Count2016 right28JointChunkAt6048Count2016

private theorem right28JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 right28JointChunkAt0Count4032 right28JointChunkAt4032Count4032

private theorem right28Joint0N9794 : audit (CachedLift.check ShapeTables.pairs 42029 right28Sides right28Pairs right28Crossing right28Layout right28Cache) 0 9794 = true :=
  @audit_join _ 0 8064 1730 right28JointChunkAt0Count8064 right28JointChunkAt8064Count1730

theorem right28JointEntries : ∀ i < right28Cache.liftBook.size, (Joint.entryCheck right28Crossing right28Layout right28Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right28SideChecked (audit_at right28Joint0N9794 (Nat.zero_le i) hi)

theorem right28JointLabels : ∀ i < right28Cache.liftBook.size, labelCheck right28Crossing right28Layout right28Cache i = true :=
  fun i hi => CachedLift.labels right28SideChecked (audit_at right28Joint0N9794 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
