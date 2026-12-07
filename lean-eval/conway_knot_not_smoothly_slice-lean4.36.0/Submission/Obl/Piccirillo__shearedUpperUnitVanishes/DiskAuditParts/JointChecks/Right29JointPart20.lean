-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Right29JointPart20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right29

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Right29JointPart20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29JointPart20At10080 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10080 24 = true := by decide +kernel

private theorem right29JointPart20At10104 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10104 24 = true := by decide +kernel

private theorem right29JointPart20At10128 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10128 24 = true := by decide +kernel

private theorem right29JointPart20At10152 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10152 24 = true := by decide +kernel

private theorem right29JointPart20At10176 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10176 24 = true := by decide +kernel

private theorem right29JointPart20At10200 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10200 24 = true := by decide +kernel

private theorem right29JointPart20At10224 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10224 24 = true := by decide +kernel

private theorem right29JointPart20At10248 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10248 24 = true := by decide +kernel

private theorem right29JointPart20At10272 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10272 7 = true := by decide +kernel

private theorem right29JointPart20At10080Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10080 48 = true :=
  @audit_join _ 10080 24 24 right29JointPart20At10080 right29JointPart20At10104

private theorem right29JointPart20At10128Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10128 48 = true :=
  @audit_join _ 10128 24 24 right29JointPart20At10128 right29JointPart20At10152

private theorem right29JointPart20At10176Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10176 48 = true :=
  @audit_join _ 10176 24 24 right29JointPart20At10176 right29JointPart20At10200

private theorem right29JointPart20At10224Count48 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10224 48 = true :=
  @audit_join _ 10224 24 24 right29JointPart20At10224 right29JointPart20At10248

private theorem right29JointPart20At10080Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10080 96 = true :=
  @audit_join _ 10080 48 48 right29JointPart20At10080Count48 right29JointPart20At10128Count48

private theorem right29JointPart20At10176Count96 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10176 96 = true :=
  @audit_join _ 10176 48 48 right29JointPart20At10176Count48 right29JointPart20At10224Count48

private theorem right29JointPart20At10080Count192 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10080 192 = true :=
  @audit_join _ 10080 96 96 right29JointPart20At10080Count96 right29JointPart20At10176Count96

theorem right29JointPart20 : audit (CachedLift.check ShapeTables.pairs 42029 right29Sides right29Pairs right29Crossing right29Layout right29Cache) 10080 199 = true :=
  @audit_join _ 10080 192 7 right29JointPart20At10080Count192 right29JointPart20At10272

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
