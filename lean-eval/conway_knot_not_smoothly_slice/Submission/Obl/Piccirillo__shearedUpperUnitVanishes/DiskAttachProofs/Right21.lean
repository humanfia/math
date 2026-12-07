-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right21Attachment : right21Stage.Attachment := by
  refine ⟨by decide +kernel,right21Ports,right21Rows,?_,right21Covered,right21ForestOK,right21JointEntries⟩
  intro q hit
  change ∀ p ∈ (right21Cache.ops right21Crossing right21Layout).incoming q, p.1 < 2^((right21Crossing.geometry right20Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right21Ports]
  exact bounds_on_hit _ _ _ right21JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
