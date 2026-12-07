-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left21JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left21JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left21JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left22JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left22JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left22JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left22JointPart12To14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left23JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left23JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left23JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left23JointPart12To14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left24JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left24JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left24JointPart8To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left24JointPart12To15

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left21JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left21JointPart0 Parts.left21JointPart1

private theorem left21JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left21JointPart2 Parts.left21JointPart3

private theorem left21JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left21JointPart4 Parts.left21JointPart5

private theorem left21JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left21JointPart6 Parts.left21JointPart7

private theorem left21JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left21JointPart8 Parts.left21JointPart9

private theorem left21JointChunkAt5040Count611 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 5040 611 = true :=
  @audit_join _ 5040 504 107 Parts.left21JointPart10 Parts.left21JointPart11

private theorem left21JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left21JointChunkAt0Count1008 left21JointChunkAt1008Count1008

private theorem left21JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left21JointChunkAt2016Count1008 left21JointChunkAt3024Count1008

private theorem left21JointChunkAt4032Count1619 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 4032 1619 = true :=
  @audit_join _ 4032 1008 611 left21JointChunkAt4032Count1008 left21JointChunkAt5040Count611

private theorem left21JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left21JointChunkAt0Count2016 left21JointChunkAt2016Count2016

private theorem left21Joint0N5651 : audit (CachedLift.check ShapeTables.pairs 42029 left21Sides left21Pairs left21Crossing left21Layout left21Cache) 0 5651 = true :=
  @audit_join _ 0 4032 1619 left21JointChunkAt0Count4032 left21JointChunkAt4032Count1619

theorem left21JointEntries : ∀ i < left21Cache.liftBook.size, (Joint.entryCheck left21Crossing left21Layout left21Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left21SideChecked (audit_at left21Joint0N5651 (Nat.zero_le i) hi)

theorem left21JointLabels : ∀ i < left21Cache.liftBook.size, labelCheck left21Crossing left21Layout left21Cache i = true :=
  fun i hi => CachedLift.labels left21SideChecked (audit_at left21Joint0N5651 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left22JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left22JointPart0 Parts.left22JointPart1

private theorem left22JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left22JointPart2 Parts.left22JointPart3

private theorem left22JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left22JointPart4 Parts.left22JointPart5

private theorem left22JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left22JointPart6 Parts.left22JointPart7

private theorem left22JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left22JointPart8 Parts.left22JointPart9

private theorem left22JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left22JointPart10 Parts.left22JointPart11

private theorem left22JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left22JointPart12 Parts.left22JointPart13

private theorem left22JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left22JointChunkAt0Count1008 left22JointChunkAt1008Count1008

private theorem left22JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left22JointChunkAt2016Count1008 left22JointChunkAt3024Count1008

private theorem left22JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left22JointChunkAt4032Count1008 left22JointChunkAt5040Count1008

private theorem left22JointChunkAt6048Count1258 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 6048 1258 = true :=
  @audit_join _ 6048 1008 250 left22JointChunkAt6048Count1008 Parts.left22JointPart14

private theorem left22JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left22JointChunkAt0Count2016 left22JointChunkAt2016Count2016

private theorem left22JointChunkAt4032Count3274 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 4032 3274 = true :=
  @audit_join _ 4032 2016 1258 left22JointChunkAt4032Count2016 left22JointChunkAt6048Count1258

private theorem left22Joint0N7306 : audit (CachedLift.check ShapeTables.pairs 42029 left22Sides left22Pairs left22Crossing left22Layout left22Cache) 0 7306 = true :=
  @audit_join _ 0 4032 3274 left22JointChunkAt0Count4032 left22JointChunkAt4032Count3274

theorem left22JointEntries : ∀ i < left22Cache.liftBook.size, (Joint.entryCheck left22Crossing left22Layout left22Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left22SideChecked (audit_at left22Joint0N7306 (Nat.zero_le i) hi)

theorem left22JointLabels : ∀ i < left22Cache.liftBook.size, labelCheck left22Crossing left22Layout left22Cache i = true :=
  fun i hi => CachedLift.labels left22SideChecked (audit_at left22Joint0N7306 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left23JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left23JointPart0 Parts.left23JointPart1

private theorem left23JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left23JointPart2 Parts.left23JointPart3

private theorem left23JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left23JointPart4 Parts.left23JointPart5

private theorem left23JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left23JointPart6 Parts.left23JointPart7

private theorem left23JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left23JointPart8 Parts.left23JointPart9

private theorem left23JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left23JointPart10 Parts.left23JointPart11

private theorem left23JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left23JointPart12 Parts.left23JointPart13

private theorem left23JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left23JointChunkAt0Count1008 left23JointChunkAt1008Count1008

private theorem left23JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left23JointChunkAt2016Count1008 left23JointChunkAt3024Count1008

private theorem left23JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left23JointChunkAt4032Count1008 left23JointChunkAt5040Count1008

private theorem left23JointChunkAt6048Count1315 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 6048 1315 = true :=
  @audit_join _ 6048 1008 307 left23JointChunkAt6048Count1008 Parts.left23JointPart14

private theorem left23JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left23JointChunkAt0Count2016 left23JointChunkAt2016Count2016

private theorem left23JointChunkAt4032Count3331 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 4032 3331 = true :=
  @audit_join _ 4032 2016 1315 left23JointChunkAt4032Count2016 left23JointChunkAt6048Count1315

private theorem left23Joint0N7363 : audit (CachedLift.check ShapeTables.pairs 42029 left23Sides left23Pairs left23Crossing left23Layout left23Cache) 0 7363 = true :=
  @audit_join _ 0 4032 3331 left23JointChunkAt0Count4032 left23JointChunkAt4032Count3331

theorem left23JointEntries : ∀ i < left23Cache.liftBook.size, (Joint.entryCheck left23Crossing left23Layout left23Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left23SideChecked (audit_at left23Joint0N7363 (Nat.zero_le i) hi)

theorem left23JointLabels : ∀ i < left23Cache.liftBook.size, labelCheck left23Crossing left23Layout left23Cache i = true :=
  fun i hi => CachedLift.labels left23SideChecked (audit_at left23Joint0N7363 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left24JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.left24JointPart0 Parts.left24JointPart1

private theorem left24JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.left24JointPart2 Parts.left24JointPart3

private theorem left24JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.left24JointPart4 Parts.left24JointPart5

private theorem left24JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.left24JointPart6 Parts.left24JointPart7

private theorem left24JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.left24JointPart8 Parts.left24JointPart9

private theorem left24JointChunkAt5040Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 5040 1008 = true :=
  @audit_join _ 5040 504 504 Parts.left24JointPart10 Parts.left24JointPart11

private theorem left24JointChunkAt6048Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 6048 1008 = true :=
  @audit_join _ 6048 504 504 Parts.left24JointPart12 Parts.left24JointPart13

private theorem left24JointChunkAt7056Count687 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 7056 687 = true :=
  @audit_join _ 7056 504 183 Parts.left24JointPart14 Parts.left24JointPart15

private theorem left24JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 left24JointChunkAt0Count1008 left24JointChunkAt1008Count1008

private theorem left24JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 left24JointChunkAt2016Count1008 left24JointChunkAt3024Count1008

private theorem left24JointChunkAt4032Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 4032 2016 = true :=
  @audit_join _ 4032 1008 1008 left24JointChunkAt4032Count1008 left24JointChunkAt5040Count1008

private theorem left24JointChunkAt6048Count1695 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 6048 1695 = true :=
  @audit_join _ 6048 1008 687 left24JointChunkAt6048Count1008 left24JointChunkAt7056Count687

private theorem left24JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 left24JointChunkAt0Count2016 left24JointChunkAt2016Count2016

private theorem left24JointChunkAt4032Count3711 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 4032 3711 = true :=
  @audit_join _ 4032 2016 1695 left24JointChunkAt4032Count2016 left24JointChunkAt6048Count1695

private theorem left24Joint0N7743 : audit (CachedLift.check ShapeTables.pairs 42029 left24Sides left24Pairs left24Crossing left24Layout left24Cache) 0 7743 = true :=
  @audit_join _ 0 4032 3711 left24JointChunkAt0Count4032 left24JointChunkAt4032Count3711

theorem left24JointEntries : ∀ i < left24Cache.liftBook.size, (Joint.entryCheck left24Crossing left24Layout left24Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left24SideChecked (audit_at left24Joint0N7743 (Nat.zero_le i) hi)

theorem left24JointLabels : ∀ i < left24Cache.liftBook.size, labelCheck left24Crossing left24Layout left24Cache i = true :=
  fun i hi => CachedLift.labels left24SideChecked (audit_at left24Joint0N7743 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
