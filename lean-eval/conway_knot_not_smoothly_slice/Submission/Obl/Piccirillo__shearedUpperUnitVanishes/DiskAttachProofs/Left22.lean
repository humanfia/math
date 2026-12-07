-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left22Attachment : left22Stage.Attachment := by
  refine ⟨by decide +kernel,left22Ports,left22Rows,?_,left22Covered,left22ForestOK,left22JointEntries⟩
  intro q hit
  change ∀ p ∈ (left22Cache.ops left22Crossing left22Layout).incoming q, p.1 < 2^((left22Crossing.geometry left21Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left22Ports]
  exact bounds_on_hit _ _ _ left22JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
