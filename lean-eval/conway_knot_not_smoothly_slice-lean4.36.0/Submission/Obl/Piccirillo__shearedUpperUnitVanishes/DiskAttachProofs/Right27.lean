-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right27Attachment : right27Stage.Attachment := by
  refine ⟨by decide +kernel,right27Ports,right27Rows,?_,right27Covered,right27ForestOK,right27JointEntries⟩
  intro q hit
  change ∀ p ∈ (right27Cache.ops right27Crossing right27Layout).incoming q, p.1 < 2^((right27Crossing.geometry right26Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right27Ports]
  exact bounds_on_hit _ _ _ right27JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
