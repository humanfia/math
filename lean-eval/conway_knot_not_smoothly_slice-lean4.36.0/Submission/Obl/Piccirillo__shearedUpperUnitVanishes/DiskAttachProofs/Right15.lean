-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right15Attachment : right15Stage.Attachment := by
  refine ⟨by decide +kernel,right15Ports,right15Rows,?_,right15Covered,right15ForestOK,right15JointEntries⟩
  intro q hit
  change ∀ p ∈ (right15Cache.ops right15Crossing right15Layout).incoming q, p.1 < 2^((right15Crossing.geometry right14Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right15Ports]
  exact bounds_on_hit _ _ _ right15JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
