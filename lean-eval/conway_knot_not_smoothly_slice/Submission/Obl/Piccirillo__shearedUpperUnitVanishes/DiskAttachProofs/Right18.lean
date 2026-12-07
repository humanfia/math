-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right18Attachment : right18Stage.Attachment := by
  refine ⟨by decide +kernel,right18Ports,right18Rows,?_,right18Covered,right18ForestOK,right18JointEntries⟩
  intro q hit
  change ∀ p ∈ (right18Cache.ops right18Crossing right18Layout).incoming q, p.1 < 2^((right18Crossing.geometry right17Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right18Ports]
  exact bounds_on_hit _ _ _ right18JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
