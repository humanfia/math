-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left25Attachment : left25Stage.Attachment := by
  refine ⟨by decide +kernel,left25Ports,left25Rows,?_,left25Covered,left25ForestOK,left25JointEntries⟩
  intro q hit
  change ∀ p ∈ (left25Cache.ops left25Crossing left25Layout).incoming q, p.1 < 2^((left25Crossing.geometry left24Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left25Ports]
  exact bounds_on_hit _ _ _ left25JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
