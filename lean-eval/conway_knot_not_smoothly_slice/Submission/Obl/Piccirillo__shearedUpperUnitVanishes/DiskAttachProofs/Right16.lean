-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right16Attachment : right16Stage.Attachment := by
  refine ⟨by decide +kernel,right16Ports,right16Rows,?_,right16Covered,right16ForestOK,right16JointEntries⟩
  intro q hit
  change ∀ p ∈ (right16Cache.ops right16Crossing right16Layout).incoming q, p.1 < 2^((right16Crossing.geometry right15Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right16Ports]
  exact bounds_on_hit _ _ _ right16JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
