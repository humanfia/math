-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left26Attachment : left26Stage.Attachment := by
  refine ⟨by decide +kernel,left26Ports,left26Rows,?_,left26Covered,left26ForestOK,left26JointEntries⟩
  intro q hit
  change ∀ p ∈ (left26Cache.ops left26Crossing left26Layout).incoming q, p.1 < 2^((left26Crossing.geometry left25Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left26Ports]
  exact bounds_on_hit _ _ _ left26JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
