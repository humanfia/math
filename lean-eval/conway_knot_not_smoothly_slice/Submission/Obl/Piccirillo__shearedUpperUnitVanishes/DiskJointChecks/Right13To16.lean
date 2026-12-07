-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right13JointPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right14JointPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right15JointPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right16JointPart0To2

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right13Joint0N680 : audit (CachedLift.check ShapeTables.pairs 42029 right13Sides right13Pairs right13Crossing right13Layout right13Cache) 0 680 = true :=
  @audit_join _ 0 504 176 Parts.right13JointPart0 Parts.right13JointPart1

theorem right13JointEntries : ∀ i < right13Cache.liftBook.size, (Joint.entryCheck right13Crossing right13Layout right13Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right13SideChecked (audit_at right13Joint0N680 (Nat.zero_le i) hi)

theorem right13JointLabels : ∀ i < right13Cache.liftBook.size, labelCheck right13Crossing right13Layout right13Cache i = true :=
  fun i hi => CachedLift.labels right13SideChecked (audit_at right13Joint0N680 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right14Joint0N968 : audit (CachedLift.check ShapeTables.pairs 42029 right14Sides right14Pairs right14Crossing right14Layout right14Cache) 0 968 = true :=
  @audit_join _ 0 504 464 Parts.right14JointPart0 Parts.right14JointPart1

theorem right14JointEntries : ∀ i < right14Cache.liftBook.size, (Joint.entryCheck right14Crossing right14Layout right14Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right14SideChecked (audit_at right14Joint0N968 (Nat.zero_le i) hi)

theorem right14JointLabels : ∀ i < right14Cache.liftBook.size, labelCheck right14Crossing right14Layout right14Cache i = true :=
  fun i hi => CachedLift.labels right14SideChecked (audit_at right14Joint0N968 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right15JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right15Sides right15Pairs right15Crossing right15Layout right15Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right15JointPart0 Parts.right15JointPart1

private theorem right15Joint0N1044 : audit (CachedLift.check ShapeTables.pairs 42029 right15Sides right15Pairs right15Crossing right15Layout right15Cache) 0 1044 = true :=
  @audit_join _ 0 1008 36 right15JointChunkAt0Count1008 Parts.right15JointPart2

theorem right15JointEntries : ∀ i < right15Cache.liftBook.size, (Joint.entryCheck right15Crossing right15Layout right15Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right15SideChecked (audit_at right15Joint0N1044 (Nat.zero_le i) hi)

theorem right15JointLabels : ∀ i < right15Cache.liftBook.size, labelCheck right15Crossing right15Layout right15Cache i = true :=
  fun i hi => CachedLift.labels right15SideChecked (audit_at right15Joint0N1044 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right16JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right16Sides right16Pairs right16Crossing right16Layout right16Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right16JointPart0 Parts.right16JointPart1

private theorem right16Joint0N1100 : audit (CachedLift.check ShapeTables.pairs 42029 right16Sides right16Pairs right16Crossing right16Layout right16Cache) 0 1100 = true :=
  @audit_join _ 0 1008 92 right16JointChunkAt0Count1008 Parts.right16JointPart2

theorem right16JointEntries : ∀ i < right16Cache.liftBook.size, (Joint.entryCheck right16Crossing right16Layout right16Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right16SideChecked (audit_at right16Joint0N1100 (Nat.zero_le i) hi)

theorem right16JointLabels : ∀ i < right16Cache.liftBook.size, labelCheck right16Crossing right16Layout right16Cache i = true :=
  fun i hi => CachedLift.labels right16SideChecked (audit_at right16Joint0N1100 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
