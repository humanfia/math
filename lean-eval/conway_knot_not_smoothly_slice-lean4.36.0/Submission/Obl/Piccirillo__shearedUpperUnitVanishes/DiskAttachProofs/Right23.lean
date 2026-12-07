-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right23Attachment : right23Stage.Attachment := by
  refine ⟨by decide +kernel,right23Ports,right23Rows,?_,right23Covered,right23ForestOK,right23JointEntries⟩
  intro q hit
  change ∀ p ∈ (right23Cache.ops right23Crossing right23Layout).incoming q, p.1 < 2^((right23Crossing.geometry right22Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right23Ports]
  exact bounds_on_hit _ _ _ right23JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
