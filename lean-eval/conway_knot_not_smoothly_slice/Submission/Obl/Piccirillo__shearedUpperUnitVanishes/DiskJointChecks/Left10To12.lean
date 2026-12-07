-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left10To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left10JointPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left11JointPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left12JointPart0To1

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left10Joint0N554 : audit (CachedLift.check ShapeTables.pairs 42029 left10Sides left10Pairs left10Crossing left10Layout left10Cache) 0 554 = true :=
  @audit_join _ 0 504 50 Parts.left10JointPart0 Parts.left10JointPart1

theorem left10JointEntries : ∀ i < left10Cache.liftBook.size, (Joint.entryCheck left10Crossing left10Layout left10Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left10SideChecked (audit_at left10Joint0N554 (Nat.zero_le i) hi)

theorem left10JointLabels : ∀ i < left10Cache.liftBook.size, labelCheck left10Crossing left10Layout left10Cache i = true :=
  fun i hi => CachedLift.labels left10SideChecked (audit_at left10Joint0N554 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left11Joint0N671 : audit (CachedLift.check ShapeTables.pairs 42029 left11Sides left11Pairs left11Crossing left11Layout left11Cache) 0 671 = true :=
  @audit_join _ 0 504 167 Parts.left11JointPart0 Parts.left11JointPart1

theorem left11JointEntries : ∀ i < left11Cache.liftBook.size, (Joint.entryCheck left11Crossing left11Layout left11Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left11SideChecked (audit_at left11Joint0N671 (Nat.zero_le i) hi)

theorem left11JointLabels : ∀ i < left11Cache.liftBook.size, labelCheck left11Crossing left11Layout left11Cache i = true :=
  fun i hi => CachedLift.labels left11SideChecked (audit_at left11Joint0N671 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left12Joint0N616 : audit (CachedLift.check ShapeTables.pairs 42029 left12Sides left12Pairs left12Crossing left12Layout left12Cache) 0 616 = true :=
  @audit_join _ 0 504 112 Parts.left12JointPart0 Parts.left12JointPart1

theorem left12JointEntries : ∀ i < left12Cache.liftBook.size, (Joint.entryCheck left12Crossing left12Layout left12Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked left12SideChecked (audit_at left12Joint0N616 (Nat.zero_le i) hi)

theorem left12JointLabels : ∀ i < left12Cache.liftBook.size, labelCheck left12Crossing left12Layout left12Cache i = true :=
  fun i hi => CachedLift.labels left12SideChecked (audit_at left12Joint0N616 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
