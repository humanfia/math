-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right17Attachment : right17Stage.Attachment := by
  refine ⟨by decide +kernel,right17Ports,right17Rows,?_,right17Covered,right17ForestOK,right17JointEntries⟩
  intro q hit
  change ∀ p ∈ (right17Cache.ops right17Crossing right17Layout).incoming q, p.1 < 2^((right17Crossing.geometry right16Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right17Ports]
  exact bounds_on_hit _ _ _ right17JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
