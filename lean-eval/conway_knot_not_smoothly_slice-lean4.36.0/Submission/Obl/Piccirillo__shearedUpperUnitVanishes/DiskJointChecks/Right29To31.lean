-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right29JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right29JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right29JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right29JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right29JointPart16To19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right29JointPart20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right30JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right30JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right30JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right30JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right30JointPart16To19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right30JointPart20To21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right31JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right31JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right31JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right31JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right31JointPart16To19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right31JointPart20To23

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right29JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right29JointPart0 Parts.right29JointPart1

private theorem right29JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right29JointPart2 Parts.right29JointPart3

private theorem right29JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right29JointPart4 Parts.right29JointPart5

private theorem right29JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right29JointPart6 Parts.right29JointPart7

private theorem right29JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right29JointPart8 Parts.right29JointPart9

private theorem right29JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right29JointPart10 Parts.right29JointPart11

private theorem right29JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.right29JointPart12 Parts.right29JointPart13

private theorem right29JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.right29JointPart14 Parts.right29JointPart15

private theorem right29JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.right29JointPart16 Parts.right29JointPart17

private theorem right29JointChunkAt9072Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 9072 1008 = true :=
  @audit_join _ 9072 504 504 Parts.right29JointPart18 Parts.right29JointPart19

private theorem right29JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right29JointChunkAt0Count1008 right29JointChunkAt1008Count1008

private theorem right29JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right29JointChunkAt2016Count1008 right29JointChunkAt3024Count1008

private theorem right29JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right29JointChunkAt4032Count1008 right29JointChunkAt5040Count1008

private theorem right29JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 right29JointChunkAt6048Count1008 right29JointChunkAt7056Count1008

private theorem right29JointChunkAt8064Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 8064 2016 = true :=
  @audit_join _ 8064 1008 1008 right29JointChunkAt8064Count1008 right29JointChunkAt9072Count1008

private theorem right29JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right29JointChunkAt0Count2016 right29JointChunkAt2016Count2016

private theorem right29JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 right29JointChunkAt4032Count2016 right29JointChunkAt6048Count2016

private theorem right29JointChunkAt8064Count2215 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 8064 2215 = true :=
  @audit_join _ 8064 2016 199 right29JointChunkAt8064Count2016 Parts.right29JointPart20

private theorem right29JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 right29JointChunkAt0Count4032 right29JointChunkAt4032Count4032

private theorem right29Joint0N10279 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 0 10279 = true :=
  @audit_join _ 0 8064 2215 right29JointChunkAt0Count8064 right29JointChunkAt8064Count2215

theorem right29JointEntries : ∀ i < right29Cache.liftBook.size, (Joint.entryCheck right29Crossing right29Layout right29Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right29SideChecked (audit_at right29Joint0N10279 (Nat.zero_le i) hi)

theorem right29JointLabels : ∀ i < right29Cache.liftBook.size, labelCheck right29Crossing right29Layout right29Cache i = true :=
  fun i hi => CachedLift.labels right29SideChecked (audit_at right29Joint0N10279 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right30JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right30JointPart0 Parts.right30JointPart1

private theorem right30JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right30JointPart2 Parts.right30JointPart3

private theorem right30JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right30JointPart4 Parts.right30JointPart5

private theorem right30JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right30JointPart6 Parts.right30JointPart7

private theorem right30JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right30JointPart8 Parts.right30JointPart9

private theorem right30JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right30JointPart10 Parts.right30JointPart11

private theorem right30JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.right30JointPart12 Parts.right30JointPart13

private theorem right30JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.right30JointPart14 Parts.right30JointPart15

private theorem right30JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.right30JointPart16 Parts.right30JointPart17

private theorem right30JointChunkAt9072Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 9072 1008 = true :=
  @audit_join _ 9072 504 504 Parts.right30JointPart18 Parts.right30JointPart19

private theorem right30JointChunkAt10080Count744 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 10080 744 = true :=
  @audit_join _ 10080 504 240 Parts.right30JointPart20 Parts.right30JointPart21

private theorem right30JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right30JointChunkAt0Count1008 right30JointChunkAt1008Count1008

private theorem right30JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right30JointChunkAt2016Count1008 right30JointChunkAt3024Count1008

private theorem right30JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right30JointChunkAt4032Count1008 right30JointChunkAt5040Count1008

private theorem right30JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 right30JointChunkAt6048Count1008 right30JointChunkAt7056Count1008

private theorem right30JointChunkAt8064Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 8064 2016 = true :=
  @audit_join _ 8064 1008 1008 right30JointChunkAt8064Count1008 right30JointChunkAt9072Count1008

private theorem right30JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right30JointChunkAt0Count2016 right30JointChunkAt2016Count2016

private theorem right30JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 right30JointChunkAt4032Count2016 right30JointChunkAt6048Count2016

private theorem right30JointChunkAt8064Count2760 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 8064 2760 = true :=
  @audit_join _ 8064 2016 744 right30JointChunkAt8064Count2016 right30JointChunkAt10080Count744

private theorem right30JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 right30JointChunkAt0Count4032 right30JointChunkAt4032Count4032

private theorem right30Joint0N10824 : audit (CachedLift.check ShapeTables.pairs 42029 right30Sides right30Pairs right30Crossing right30Layout right30Cache) 0 10824 = true :=
  @audit_join _ 0 8064 2760 right30JointChunkAt0Count8064 right30JointChunkAt8064Count2760

theorem right30JointEntries : ∀ i < right30Cache.liftBook.size, (Joint.entryCheck right30Crossing right30Layout right30Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right30SideChecked (audit_at right30Joint0N10824 (Nat.zero_le i) hi)

theorem right30JointLabels : ∀ i < right30Cache.liftBook.size, labelCheck right30Crossing right30Layout right30Cache i = true :=
  fun i hi => CachedLift.labels right30SideChecked (audit_at right30Joint0N10824 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right31JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right31JointPart0 Parts.right31JointPart1

private theorem right31JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right31JointPart2 Parts.right31JointPart3

private theorem right31JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right31JointPart4 Parts.right31JointPart5

private theorem right31JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right31JointPart6 Parts.right31JointPart7

private theorem right31JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right31JointPart8 Parts.right31JointPart9

private theorem right31JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.right31JointPart10 Parts.right31JointPart11

private theorem right31JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.right31JointPart12 Parts.right31JointPart13

private theorem right31JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.right31JointPart14 Parts.right31JointPart15

private theorem right31JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.right31JointPart16 Parts.right31JointPart17

private theorem right31JointChunkAt9072Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 9072 1008 = true :=
  @audit_join _ 9072 504 504 Parts.right31JointPart18 Parts.right31JointPart19

private theorem right31JointChunkAt10080Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 10080 1008 = true :=
  @audit_join _ 10080 504 504 Parts.right31JointPart20 Parts.right31JointPart21

private theorem right31JointChunkAt11088Count718 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 11088 718 = true :=
  @audit_join _ 11088 504 214 Parts.right31JointPart22 Parts.right31JointPart23

private theorem right31JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right31JointChunkAt0Count1008 right31JointChunkAt1008Count1008

private theorem right31JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right31JointChunkAt2016Count1008 right31JointChunkAt3024Count1008

private theorem right31JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 right31JointChunkAt4032Count1008 right31JointChunkAt5040Count1008

private theorem right31JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 right31JointChunkAt6048Count1008 right31JointChunkAt7056Count1008

private theorem right31JointChunkAt8064Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 8064 2016 = true :=
  @audit_join _ 8064 1008 1008 right31JointChunkAt8064Count1008 right31JointChunkAt9072Count1008

private theorem right31JointChunkAt10080Count1726 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 10080 1726 = true :=
  @audit_join _ 10080 1008 718 right31JointChunkAt10080Count1008 right31JointChunkAt11088Count718

private theorem right31JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right31JointChunkAt0Count2016 right31JointChunkAt2016Count2016

private theorem right31JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 right31JointChunkAt4032Count2016 right31JointChunkAt6048Count2016

private theorem right31JointChunkAt8064Count3742 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 8064 3742 = true :=
  @audit_join _ 8064 2016 1726 right31JointChunkAt8064Count2016 right31JointChunkAt10080Count1726

private theorem right31JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 right31JointChunkAt0Count4032 right31JointChunkAt4032Count4032

private theorem right31Joint0N11806 : audit (CachedLift.check ShapeTables.pairs 42029 right31Sides right31Pairs right31Crossing right31Layout right31Cache) 0 11806 = true :=
  @audit_join _ 0 8064 3742 right31JointChunkAt0Count8064 right31JointChunkAt8064Count3742

theorem right31JointEntries : ∀ i < right31Cache.liftBook.size, (Joint.entryCheck right31Crossing right31Layout right31Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right31SideChecked (audit_at right31Joint0N11806 (Nat.zero_le i) hi)

theorem right31JointLabels : ∀ i < right31Cache.liftBook.size, labelCheck right31Crossing right31Layout right31Cache i = true :=
  fun i hi => CachedLift.labels right31SideChecked (audit_at right31Joint0N11806 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
