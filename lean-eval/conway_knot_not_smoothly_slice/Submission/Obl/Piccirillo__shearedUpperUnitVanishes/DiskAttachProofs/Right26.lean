-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right26Attachment : right26Stage.Attachment := by
  refine ⟨by decide +kernel,right26Ports,right26Rows,?_,right26Covered,right26ForestOK,right26JointEntries⟩
  intro q hit
  change ∀ p ∈ (right26Cache.ops right26Crossing right26Layout).incoming q, p.1 < 2^((right26Crossing.geometry right25Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right26Ports]
  exact bounds_on_hit _ _ _ right26JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
