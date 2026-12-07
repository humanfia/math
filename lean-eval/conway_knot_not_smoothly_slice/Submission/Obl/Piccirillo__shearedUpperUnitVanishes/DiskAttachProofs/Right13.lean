-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right13Attachment : right13Stage.Attachment := by
  refine ⟨by decide +kernel,right13Ports,right13Rows,?_,right13Covered,right13ForestOK,right13JointEntries⟩
  intro q hit
  change ∀ p ∈ (right13Cache.ops right13Crossing right13Layout).incoming q, p.1 < 2^((right13Crossing.geometry right12Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right13Ports]
  exact bounds_on_hit _ _ _ right13JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
