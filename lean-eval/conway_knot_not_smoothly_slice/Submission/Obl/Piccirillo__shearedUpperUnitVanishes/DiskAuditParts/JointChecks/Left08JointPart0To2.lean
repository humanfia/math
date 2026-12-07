-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/JointChecks/Left08JointPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left08JointPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left08JointPart0At0 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 0 24 = true := by decide +kernel

private theorem left08JointPart0At24 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 24 24 = true := by decide +kernel

theorem left08JointPart0 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 0 48 = true :=
  @audit_join _ 0 24 24 left08JointPart0At0 left08JointPart0At24

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left08JointPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left08JointPart1At48 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 48 24 = true := by decide +kernel

private theorem left08JointPart1At72 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 72 24 = true := by decide +kernel

theorem left08JointPart1 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 48 48 = true :=
  @audit_join _ 48 24 24 left08JointPart1At48 left08JointPart1At72

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/JointChecks/Left08JointPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left08JointPart2At96 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 96 24 = true := by decide +kernel

private theorem left08JointPart2At120 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 120 18 = true := by decide +kernel

theorem left08JointPart2 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 96 42 = true :=
  @audit_join _ 96 24 18 left08JointPart2At96 left08JointPart2At120

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
