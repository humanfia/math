-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right09To11

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right10Attachment : right10Stage.Attachment := by
  refine ⟨by decide +kernel,right10Ports,right10Rows,?_,right10Covered,right10ForestOK,right10JointEntries⟩
  intro q hit
  change ∀ p ∈ (right10Cache.ops right10Crossing right10Layout).incoming q, p.1 < 2^((right10Crossing.geometry right09Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right10Ports]
  exact bounds_on_hit _ _ _ right10Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
