-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Left28JointPart20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedLift
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left28JointPart20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28JointPart20At10080 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10080 24 = true := by decide +kernel

private theorem left28JointPart20At10104 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10104 24 = true := by decide +kernel

private theorem left28JointPart20At10128 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10128 24 = true := by decide +kernel

private theorem left28JointPart20At10152 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10152 3 = true := by decide +kernel

private theorem left28JointPart20At10080Count48 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10080 48 = true :=
  @audit_join _ 10080 24 24 left28JointPart20At10080 left28JointPart20At10104

private theorem left28JointPart20At10128Count27 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10128 27 = true :=
  @audit_join _ 10128 24 3 left28JointPart20At10128 left28JointPart20At10152

theorem left28JointPart20 : audit (CachedLift.check ShapeTables.pairs 42029 left28Sides left28Pairs left28Crossing left28Layout left28Cache) 10080 75 = true :=
  @audit_join _ 10080 48 27 left28JointPart20At10080Count48 left28JointPart20At10128Count27

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
