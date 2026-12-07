-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right09To11

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right09Attachment : right09Stage.Attachment := by
  refine ⟨by decide +kernel,right09Ports,right09Rows,?_,right09Covered,right09ForestOK,right09JointEntries⟩
  intro q hit
  change ∀ p ∈ (right09Cache.ops right09Crossing right09Layout).incoming q, p.1 < 2^((right09Crossing.geometry right08Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right09Ports]
  exact bounds_on_hit _ _ _ right09Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
