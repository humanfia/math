-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left29JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left29JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left29JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left29JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left29JointPart16To18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left30JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left30JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left30JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left30JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left30JointPart16To19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left30JointPart20To21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart16To19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart20To23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left31JointPart24To25

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left29JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left29JointPart0 Parts.left29JointPart1

private theorem left29JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left29JointPart2 Parts.left29JointPart3

private theorem left29JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left29JointPart4 Parts.left29JointPart5

private theorem left29JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left29JointPart6 Parts.left29JointPart7

private theorem left29JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left29JointPart8 Parts.left29JointPart9

private theorem left29JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left29JointPart10 Parts.left29JointPart11

private theorem left29JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left29JointPart12 Parts.left29JointPart13

private theorem left29JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left29JointPart14 Parts.left29JointPart15

private theorem left29JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.left29JointPart16 Parts.left29JointPart17

private theorem left29JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left29JointChunkAt0Count1008 left29JointChunkAt1008Count1008

private theorem left29JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left29JointChunkAt2016Count1008 left29JointChunkAt3024Count1008

private theorem left29JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left29JointChunkAt4032Count1008 left29JointChunkAt5040Count1008

private theorem left29JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left29JointChunkAt6048Count1008 left29JointChunkAt7056Count1008

private theorem left29JointChunkAt8064Count1404 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 8064 1404 = true :=
  @audit_join _ 8064 1008 396 left29JointChunkAt8064Count1008 Parts.left29JointPart18

private theorem left29JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left29JointChunkAt0Count2016 left29JointChunkAt2016Count2016

private theorem left29JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left29JointChunkAt4032Count2016 left29JointChunkAt6048Count2016

private theorem left29JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left29JointChunkAt0Count4032 left29JointChunkAt4032Count4032

private theorem left29Joint0N9468 : audit (CachedLift.check ShapeTables.pairs 42029 left29Sides left29Pairs left29Crossing left29Layout left29Cache) 0 9468 = true :=
  @audit_join _ 0 8064 1404 left29JointChunkAt0Count8064 left29JointChunkAt8064Count1404

theorem left29JointEntries : ∀ i < left29Cache.liftBook.size, (Joint.entryCheck left29Crossing left29Layout left29Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left29SideChecked (audit_at left29Joint0N9468 (Nat.zero_le i) hi)

theorem left29JointLabels : ∀ i < left29Cache.liftBook.size, labelCheck left29Crossing left29Layout left29Cache i = true :=
  fun i hi => CachedLift.labels left29SideChecked (audit_at left29Joint0N9468 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left30JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left30JointPart0 Parts.left30JointPart1

private theorem left30JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left30JointPart2 Parts.left30JointPart3

private theorem left30JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left30JointPart4 Parts.left30JointPart5

private theorem left30JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left30JointPart6 Parts.left30JointPart7

private theorem left30JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left30JointPart8 Parts.left30JointPart9

private theorem left30JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left30JointPart10 Parts.left30JointPart11

private theorem left30JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left30JointPart12 Parts.left30JointPart13

private theorem left30JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left30JointPart14 Parts.left30JointPart15

private theorem left30JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.left30JointPart16 Parts.left30JointPart17

private theorem left30JointChunkAt9072Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 9072 1008 = true :=
  @audit_join _ 9072 504 504 Parts.left30JointPart18 Parts.left30JointPart19

private theorem left30JointChunkAt10080Count643 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 10080 643 = true :=
  @audit_join _ 10080 504 139 Parts.left30JointPart20 Parts.left30JointPart21

private theorem left30JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left30JointChunkAt0Count1008 left30JointChunkAt1008Count1008

private theorem left30JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left30JointChunkAt2016Count1008 left30JointChunkAt3024Count1008

private theorem left30JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left30JointChunkAt4032Count1008 left30JointChunkAt5040Count1008

private theorem left30JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left30JointChunkAt6048Count1008 left30JointChunkAt7056Count1008

private theorem left30JointChunkAt8064Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 8064 2016 = true :=
  @audit_join _ 8064 1008 1008 left30JointChunkAt8064Count1008 left30JointChunkAt9072Count1008

private theorem left30JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left30JointChunkAt0Count2016 left30JointChunkAt2016Count2016

private theorem left30JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left30JointChunkAt4032Count2016 left30JointChunkAt6048Count2016

private theorem left30JointChunkAt8064Count2659 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 8064 2659 = true :=
  @audit_join _ 8064 2016 643 left30JointChunkAt8064Count2016 left30JointChunkAt10080Count643

private theorem left30JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left30JointChunkAt0Count4032 left30JointChunkAt4032Count4032

private theorem left30Joint0N10723 : audit (CachedLift.check ShapeTables.pairs 42029 left30Sides left30Pairs left30Crossing left30Layout left30Cache) 0 10723 = true :=
  @audit_join _ 0 8064 2659 left30JointChunkAt0Count8064 left30JointChunkAt8064Count2659

theorem left30JointEntries : ∀ i < left30Cache.liftBook.size, (Joint.entryCheck left30Crossing left30Layout left30Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left30SideChecked (audit_at left30Joint0N10723 (Nat.zero_le i) hi)

theorem left30JointLabels : ∀ i < left30Cache.liftBook.size, labelCheck left30Crossing left30Layout left30Cache i = true :=
  fun i hi => CachedLift.labels left30SideChecked (audit_at left30Joint0N10723 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left31JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left31JointPart0 Parts.left31JointPart1

private theorem left31JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left31JointPart2 Parts.left31JointPart3

private theorem left31JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left31JointPart4 Parts.left31JointPart5

private theorem left31JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left31JointPart6 Parts.left31JointPart7

private theorem left31JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left31JointPart8 Parts.left31JointPart9

private theorem left31JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left31JointPart10 Parts.left31JointPart11

private theorem left31JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left31JointPart12 Parts.left31JointPart13

private theorem left31JointChunkAt7056Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 7056 1008 = true :=
  @audit_join _ 7056 504 504 Parts.left31JointPart14 Parts.left31JointPart15

private theorem left31JointChunkAt8064Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 8064 1008 = true :=
  @audit_join _ 8064 504 504 Parts.left31JointPart16 Parts.left31JointPart17

private theorem left31JointChunkAt9072Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 9072 1008 = true :=
  @audit_join _ 9072 504 504 Parts.left31JointPart18 Parts.left31JointPart19

private theorem left31JointChunkAt10080Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 10080 1008 = true :=
  @audit_join _ 10080 504 504 Parts.left31JointPart20 Parts.left31JointPart21

private theorem left31JointChunkAt11088Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 11088 1008 = true :=
  @audit_join _ 11088 504 504 Parts.left31JointPart22 Parts.left31JointPart23

private theorem left31JointChunkAt12096Count736 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 12096 736 = true :=
  @audit_join _ 12096 504 232 Parts.left31JointPart24 Parts.left31JointPart25

private theorem left31JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left31JointChunkAt0Count1008 left31JointChunkAt1008Count1008

private theorem left31JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left31JointChunkAt2016Count1008 left31JointChunkAt3024Count1008

private theorem left31JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left31JointChunkAt4032Count1008 left31JointChunkAt5040Count1008

private theorem left31JointChunkAt6048Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 6048 2016 = true :=
  @audit_join _ 6048 1008 1008 left31JointChunkAt6048Count1008 left31JointChunkAt7056Count1008

private theorem left31JointChunkAt8064Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 8064 2016 = true :=
  @audit_join _ 8064 1008 1008 left31JointChunkAt8064Count1008 left31JointChunkAt9072Count1008

private theorem left31JointChunkAt10080Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 10080 2016 = true :=
  @audit_join _ 10080 1008 1008 left31JointChunkAt10080Count1008 left31JointChunkAt11088Count1008

private theorem left31JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left31JointChunkAt0Count2016 left31JointChunkAt2016Count2016

private theorem left31JointChunkAt4032Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 4032 4032 = true :=
  @audit_join _ 4032 2016 2016 left31JointChunkAt4032Count2016 left31JointChunkAt6048Count2016

private theorem left31JointChunkAt8064Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 8064 4032 = true :=
  @audit_join _ 8064 2016 2016 left31JointChunkAt8064Count2016 left31JointChunkAt10080Count2016

private theorem left31JointChunkAt0Count8064 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 0 8064 = true :=
  @audit_join _ 0 4032 4032 left31JointChunkAt0Count4032 left31JointChunkAt4032Count4032

private theorem left31JointChunkAt8064Count4768 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 8064 4768 = true :=
  @audit_join _ 8064 4032 736 left31JointChunkAt8064Count4032 left31JointChunkAt12096Count736

private theorem left31Joint0N12832 : audit (CachedLift.check ShapeTables.pairs 42029 left31Sides left31Pairs left31Crossing left31Layout left31Cache) 0 12832 = true :=
  @audit_join _ 0 8064 4768 left31JointChunkAt0Count8064 left31JointChunkAt8064Count4768

theorem left31JointEntries : ∀ i < left31Cache.liftBook.size, (Joint.entryCheck left31Crossing left31Layout left31Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left31SideChecked (audit_at left31Joint0N12832 (Nat.zero_le i) hi)

theorem left31JointLabels : ∀ i < left31Cache.liftBook.size, labelCheck left31Crossing left31Layout left31Cache i = true :=
  fun i hi => CachedLift.labels left31SideChecked (audit_at left31Joint0N12832 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
