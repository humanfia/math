-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right22Attachment : right22Stage.Attachment := by
  refine ⟨by decide +kernel,right22Ports,right22Rows,?_,right22Covered,right22ForestOK,right22JointEntries⟩
  intro q hit
  change ∀ p ∈ (right22Cache.ops right22Crossing right22Layout).incoming q, p.1 < 2^((right22Crossing.geometry right21Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right22Ports]
  exact bounds_on_hit _ _ _ right22JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
