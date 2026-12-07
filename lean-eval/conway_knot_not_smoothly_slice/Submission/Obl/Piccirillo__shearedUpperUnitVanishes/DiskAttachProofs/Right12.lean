-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right12

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right12Attachment : right12Stage.Attachment := by
  refine ⟨by decide +kernel,right12Ports,right12Rows,?_,right12Covered,right12ForestOK,right12JointEntries⟩
  intro q hit
  change ∀ p ∈ (right12Cache.ops right12Crossing right12Layout).incoming q, p.1 < 2^((right12Crossing.geometry right11Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right12Ports]
  exact bounds_on_hit _ _ _ right12JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
