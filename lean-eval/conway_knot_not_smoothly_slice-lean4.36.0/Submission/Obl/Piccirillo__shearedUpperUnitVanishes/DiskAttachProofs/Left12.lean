-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left10To12

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left12Attachment : left12Stage.Attachment := by
  refine ⟨by decide +kernel,left12Ports,left12Rows,?_,left12Covered,left12ForestOK,left12JointEntries⟩
  intro q hit
  change ∀ p ∈ (left12Cache.ops left12Crossing left12Layout).incoming q, p.1 < 2^((left12Crossing.geometry left11Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left12Ports]
  exact bounds_on_hit _ _ _ left12JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
