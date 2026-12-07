-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right28Attachment : right28Stage.Attachment := by
  refine ⟨by decide +kernel,right28Ports,right28Rows,?_,right28Covered,right28ForestOK,right28JointEntries⟩
  intro q hit
  change ∀ p ∈ (right28Cache.ops right28Crossing right28Layout).incoming q, p.1 < 2^((right28Crossing.geometry right27Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right28Ports]
  exact bounds_on_hit _ _ _ right28JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
