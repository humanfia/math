-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right14Attachment : right14Stage.Attachment := by
  refine ⟨by decide +kernel,right14Ports,right14Rows,?_,right14Covered,right14ForestOK,right14JointEntries⟩
  intro q hit
  change ∀ p ∈ (right14Cache.ops right14Crossing right14Layout).incoming q, p.1 < 2^((right14Crossing.geometry right13Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right14Ports]
  exact bounds_on_hit _ _ _ right14JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
