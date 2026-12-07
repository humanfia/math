-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right20Attachment : right20Stage.Attachment := by
  refine ⟨by decide +kernel,right20Ports,right20Rows,?_,right20Covered,right20ForestOK,right20JointEntries⟩
  intro q hit
  change ∀ p ∈ (right20Cache.ops right20Crossing right20Layout).incoming q, p.1 < 2^((right20Crossing.geometry right19Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right20Ports]
  exact bounds_on_hit _ _ _ right20JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
