-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left10To12

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left10Attachment : left10Stage.Attachment := by
  refine ⟨by decide +kernel,left10Ports,left10Rows,?_,left10Covered,left10ForestOK,left10JointEntries⟩
  intro q hit
  change ∀ p ∈ (left10Cache.ops left10Crossing left10Layout).incoming q, p.1 < 2^((left10Crossing.geometry left09Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left10Ports]
  exact bounds_on_hit _ _ _ left10JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
