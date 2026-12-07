-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right25Attachment : right25Stage.Attachment := by
  refine ⟨by decide +kernel,right25Ports,right25Rows,?_,right25Covered,right25ForestOK,right25JointEntries⟩
  intro q hit
  change ∀ p ∈ (right25Cache.ops right25Crossing right25Layout).incoming q, p.1 < 2^((right25Crossing.geometry right24Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right25Ports]
  exact bounds_on_hit _ _ _ right25JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
