-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right29To31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right30Attachment : right30Stage.Attachment := by
  refine ⟨by decide +kernel,right30Ports,right30Rows,?_,right30Covered,right30ForestOK,right30JointEntries⟩
  intro q hit
  change ∀ p ∈ (right30Cache.ops right30Crossing right30Layout).incoming q, p.1 < 2^((right30Crossing.geometry right29Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right30Ports]
  exact bounds_on_hit _ _ _ right30JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
