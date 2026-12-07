-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right29To31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right31Attachment : right31Stage.Attachment := by
  refine ⟨by decide +kernel,right31Ports,right31Rows,?_,right31Covered,right31ForestOK,right31JointEntries⟩
  intro q hit
  change ∀ p ∈ (right31Cache.ops right31Crossing right31Layout).incoming q, p.1 < 2^((right31Crossing.geometry right30Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right31Ports]
  exact bounds_on_hit _ _ _ right31JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
