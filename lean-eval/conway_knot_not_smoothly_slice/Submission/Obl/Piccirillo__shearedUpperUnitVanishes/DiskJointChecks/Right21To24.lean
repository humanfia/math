-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right21JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right21JointPart4
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right22JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right22JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right23JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right23JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right23JointPart8To9
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right24JointPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right24JointPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right24JointPart8To11

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right21JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right21Sides right21Pairs right21Crossing right21Layout right21Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right21JointPart0 Parts.right21JointPart1

private theorem right21JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right21Sides right21Pairs right21Crossing right21Layout right21Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right21JointPart2 Parts.right21JointPart3

private theorem right21JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right21Sides right21Pairs right21Crossing right21Layout right21Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right21JointChunkAt0Count1008 right21JointChunkAt1008Count1008

private theorem right21Joint0N2512 : audit (CachedLift.check ShapeTables.pairs 42029 right21Sides right21Pairs right21Crossing right21Layout right21Cache) 0 2512 = true :=
  @audit_join _ 0 2016 496 right21JointChunkAt0Count2016 Parts.right21JointPart4

theorem right21JointEntries : ∀ i < right21Cache.liftBook.size, (Joint.entryCheck right21Crossing right21Layout right21Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right21SideChecked (audit_at right21Joint0N2512 (Nat.zero_le i) hi)

theorem right21JointLabels : ∀ i < right21Cache.liftBook.size, labelCheck right21Crossing right21Layout right21Cache i = true :=
  fun i hi => CachedLift.labels right21SideChecked (audit_at right21Joint0N2512 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right22JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right22JointPart0 Parts.right22JointPart1

private theorem right22JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right22JointPart2 Parts.right22JointPart3

private theorem right22JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right22JointPart4 Parts.right22JointPart5

private theorem right22JointChunkAt3024Count939 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 3024 939 = true :=
  @audit_join _ 3024 504 435 Parts.right22JointPart6 Parts.right22JointPart7

private theorem right22JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right22JointChunkAt0Count1008 right22JointChunkAt1008Count1008

private theorem right22JointChunkAt2016Count1947 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 2016 1947 = true :=
  @audit_join _ 2016 1008 939 right22JointChunkAt2016Count1008 right22JointChunkAt3024Count939

private theorem right22Joint0N3963 : audit (CachedLift.check ShapeTables.pairs 42029 right22Sides right22Pairs right22Crossing right22Layout right22Cache) 0 3963 = true :=
  @audit_join _ 0 2016 1947 right22JointChunkAt0Count2016 right22JointChunkAt2016Count1947

theorem right22JointEntries : ∀ i < right22Cache.liftBook.size, (Joint.entryCheck right22Crossing right22Layout right22Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right22SideChecked (audit_at right22Joint0N3963 (Nat.zero_le i) hi)

theorem right22JointLabels : ∀ i < right22Cache.liftBook.size, labelCheck right22Crossing right22Layout right22Cache i = true :=
  fun i hi => CachedLift.labels right22SideChecked (audit_at right22Joint0N3963 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right23JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right23JointPart0 Parts.right23JointPart1

private theorem right23JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right23JointPart2 Parts.right23JointPart3

private theorem right23JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right23JointPart4 Parts.right23JointPart5

private theorem right23JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right23JointPart6 Parts.right23JointPart7

private theorem right23JointChunkAt4032Count937 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 4032 937 = true :=
  @audit_join _ 4032 504 433 Parts.right23JointPart8 Parts.right23JointPart9

private theorem right23JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right23JointChunkAt0Count1008 right23JointChunkAt1008Count1008

private theorem right23JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right23JointChunkAt2016Count1008 right23JointChunkAt3024Count1008

private theorem right23JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right23JointChunkAt0Count2016 right23JointChunkAt2016Count2016

private theorem right23Joint0N4969 : audit (CachedLift.check ShapeTables.pairs 42029 right23Sides right23Pairs right23Crossing right23Layout right23Cache) 0 4969 = true :=
  @audit_join _ 0 4032 937 right23JointChunkAt0Count4032 right23JointChunkAt4032Count937

theorem right23JointEntries : ∀ i < right23Cache.liftBook.size, (Joint.entryCheck right23Crossing right23Layout right23Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right23SideChecked (audit_at right23Joint0N4969 (Nat.zero_le i) hi)

theorem right23JointLabels : ∀ i < right23Cache.liftBook.size, labelCheck right23Crossing right23Layout right23Cache i = true :=
  fun i hi => CachedLift.labels right23SideChecked (audit_at right23Joint0N4969 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right24JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right24JointPart0 Parts.right24JointPart1

private theorem right24JointChunkAt1008Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 1008 1008 = true :=
  @audit_join _ 1008 504 504 Parts.right24JointPart2 Parts.right24JointPart3

private theorem right24JointChunkAt2016Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 2016 1008 = true :=
  @audit_join _ 2016 504 504 Parts.right24JointPart4 Parts.right24JointPart5

private theorem right24JointChunkAt3024Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 3024 1008 = true :=
  @audit_join _ 3024 504 504 Parts.right24JointPart6 Parts.right24JointPart7

private theorem right24JointChunkAt4032Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 4032 1008 = true :=
  @audit_join _ 4032 504 504 Parts.right24JointPart8 Parts.right24JointPart9

private theorem right24JointChunkAt5040Count566 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 5040 566 = true :=
  @audit_join _ 5040 504 62 Parts.right24JointPart10 Parts.right24JointPart11

private theorem right24JointChunkAt0Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 0 2016 = true :=
  @audit_join _ 0 1008 1008 right24JointChunkAt0Count1008 right24JointChunkAt1008Count1008

private theorem right24JointChunkAt2016Count2016 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 2016 2016 = true :=
  @audit_join _ 2016 1008 1008 right24JointChunkAt2016Count1008 right24JointChunkAt3024Count1008

private theorem right24JointChunkAt4032Count1574 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 4032 1574 = true :=
  @audit_join _ 4032 1008 566 right24JointChunkAt4032Count1008 right24JointChunkAt5040Count566

private theorem right24JointChunkAt0Count4032 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 0 4032 = true :=
  @audit_join _ 0 2016 2016 right24JointChunkAt0Count2016 right24JointChunkAt2016Count2016

private theorem right24Joint0N5606 : audit (CachedLift.check ShapeTables.pairs 42029 right24Sides right24Pairs right24Crossing right24Layout right24Cache) 0 5606 = true :=
  @audit_join _ 0 4032 1574 right24JointChunkAt0Count4032 right24JointChunkAt4032Count1574

theorem right24JointEntries : ∀ i < right24Cache.liftBook.size, (Joint.entryCheck right24Crossing right24Layout right24Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right24SideChecked (audit_at right24Joint0N5606 (Nat.zero_le i) hi)

theorem right24JointLabels : ∀ i < right24Cache.liftBook.size, labelCheck right24Crossing right24Layout right24Cache i = true :=
  fun i hi => CachedLift.labels right24SideChecked (audit_at right24Joint0N5606 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
