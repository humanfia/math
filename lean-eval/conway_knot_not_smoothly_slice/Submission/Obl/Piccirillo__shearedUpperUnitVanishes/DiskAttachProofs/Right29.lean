-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right29To31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right29Attachment : right29Stage.Attachment := by
  refine ⟨by decide +kernel,right29Ports,right29Rows,?_,right29Covered,right29ForestOK,right29JointEntries⟩
  intro q hit
  change ∀ p ∈ (right29Cache.ops right29Crossing right29Layout).incoming q, p.1 < 2^((right29Crossing.geometry right28Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right29Ports]
  exact bounds_on_hit _ _ _ right29JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
