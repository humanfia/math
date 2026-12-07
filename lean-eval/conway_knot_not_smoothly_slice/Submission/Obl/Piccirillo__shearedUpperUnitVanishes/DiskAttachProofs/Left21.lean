-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left21Attachment : left21Stage.Attachment := by
  refine ⟨by decide +kernel,left21Ports,left21Rows,?_,left21Covered,left21ForestOK,left21JointEntries⟩
  intro q hit
  change ∀ p ∈ (left21Cache.ops left21Crossing left21Layout).incoming q, p.1 < 2^((left21Crossing.geometry left20Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left21Ports]
  exact bounds_on_hit _ _ _ left21JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
