-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Right17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right17JointPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right18JointPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right19JointPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Right20JointPart0To2

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right17JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right17Sides right17Pairs right17Crossing right17Layout right17Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right17JointPart0 Parts.right17JointPart1

private theorem right17Joint0N1202 : audit (CachedLift.check ShapeTables.pairs 42029 right17Sides right17Pairs right17Crossing right17Layout right17Cache) 0 1202 = true :=
  @audit_join _ 0 1008 194 right17JointChunkAt0Count1008 Parts.right17JointPart2

theorem right17JointEntries : ∀ i < right17Cache.liftBook.size, (Joint.entryCheck right17Crossing right17Layout right17Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right17SideChecked (audit_at right17Joint0N1202 (Nat.zero_le i) hi)

theorem right17JointLabels : ∀ i < right17Cache.liftBook.size, labelCheck right17Crossing right17Layout right17Cache i = true :=
  fun i hi => CachedLift.labels right17SideChecked (audit_at right17Joint0N1202 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right18JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right18Sides right18Pairs right18Crossing right18Layout right18Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right18JointPart0 Parts.right18JointPart1

private theorem right18Joint0N1355 : audit (CachedLift.check ShapeTables.pairs 42029 right18Sides right18Pairs right18Crossing right18Layout right18Cache) 0 1355 = true :=
  @audit_join _ 0 1008 347 right18JointChunkAt0Count1008 Parts.right18JointPart2

theorem right18JointEntries : ∀ i < right18Cache.liftBook.size, (Joint.entryCheck right18Crossing right18Layout right18Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right18SideChecked (audit_at right18Joint0N1355 (Nat.zero_le i) hi)

theorem right18JointLabels : ∀ i < right18Cache.liftBook.size, labelCheck right18Crossing right18Layout right18Cache i = true :=
  fun i hi => CachedLift.labels right18SideChecked (audit_at right18Joint0N1355 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right19JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right19JointPart0 Parts.right19JointPart1

private theorem right19Joint0N1318 : audit (CachedLift.check ShapeTables.pairs 42029 right19Sides right19Pairs right19Crossing right19Layout right19Cache) 0 1318 = true :=
  @audit_join _ 0 1008 310 right19JointChunkAt0Count1008 Parts.right19JointPart2

theorem right19JointEntries : ∀ i < right19Cache.liftBook.size, (Joint.entryCheck right19Crossing right19Layout right19Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right19SideChecked (audit_at right19Joint0N1318 (Nat.zero_le i) hi)

theorem right19JointLabels : ∀ i < right19Cache.liftBook.size, labelCheck right19Crossing right19Layout right19Cache i = true :=
  fun i hi => CachedLift.labels right19SideChecked (audit_at right19Joint0N1318 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Right20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right20JointChunkAt0Count1008 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 1008 = true :=
  @audit_join _ 0 504 504 Parts.right20JointPart0 Parts.right20JointPart1

private theorem right20Joint0N1113 : audit (CachedLift.check ShapeTables.pairs 42029 right20Sides right20Pairs right20Crossing right20Layout right20Cache) 0 1113 = true :=
  @audit_join _ 0 1008 105 right20JointChunkAt0Count1008 Parts.right20JointPart2

theorem right20JointEntries : ∀ i < right20Cache.liftBook.size, (Joint.entryCheck right20Crossing right20Layout right20Cache) i = true :=
  fun i hi => CachedLift.sound ShapeTables.pairsChecked right20SideChecked (audit_at right20Joint0N1113 (Nat.zero_le i) hi)

theorem right20JointLabels : ∀ i < right20Cache.liftBook.size, labelCheck right20Crossing right20Layout right20Cache i = true :=
  fun i hi => CachedLift.labels right20SideChecked (audit_at right20Joint0N1113 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
