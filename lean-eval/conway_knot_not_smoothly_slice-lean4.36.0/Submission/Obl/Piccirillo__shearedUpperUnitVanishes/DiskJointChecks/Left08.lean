-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointChecks/Left08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.JointChecks.Left08JointPart0To2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskJointChecks/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left08JointChunkAt0Count96 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 0 96 = true :=
  @audit_join _ 0 48 48 Parts.left08JointPart0 Parts.left08JointPart1

private theorem left08Joint0N138 : audit (Vectors.jointEntry left08Crossing left08Layout left08Cache) 0 138 = true :=
  @audit_join _ 0 96 42 left08JointChunkAt0Count96 Parts.left08JointPart2

theorem left08JointEntries : ∀ i < left08Cache.liftBook.size, (Joint.entryCheck left08Crossing left08Layout left08Cache) i = true :=
  fun i hi => Vectors.jointEntry_sound _ _ _ i (audit_at left08Joint0N138 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
