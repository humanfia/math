-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left09

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left09Attachment : left09Stage.Attachment := by
  refine ⟨by decide +kernel,left09Ports,left09Rows,?_,left09Covered,left09ForestOK,left09JointEntries⟩
  intro q hit
  change ∀ p ∈ (left09Cache.ops left09Crossing left09Layout).incoming q, p.1 < 2^((left09Crossing.geometry left08Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left09Ports]
  exact bounds_on_hit _ _ _ left09JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
