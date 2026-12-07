-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right09To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right09To11

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right11Attachment : right11Stage.Attachment := by
  refine ⟨by decide +kernel,right11Ports,right11Rows,?_,right11Covered,right11ForestOK,right11JointEntries⟩
  intro q hit
  change ∀ p ∈ (right11Cache.ops right11Crossing right11Layout).incoming q, p.1 < 2^((right11Crossing.geometry right10Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right11Ports]
  exact bounds_on_hit _ _ _ right11Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
