-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right24Attachment : right24Stage.Attachment := by
  refine ⟨by decide +kernel,right24Ports,right24Rows,?_,right24Covered,right24ForestOK,right24JointEntries⟩
  intro q hit
  change ∀ p ∈ (right24Cache.ops right24Crossing right24Layout).incoming q, p.1 < 2^((right24Crossing.geometry right23Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right24Ports]
  exact bounds_on_hit _ _ _ right24JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
