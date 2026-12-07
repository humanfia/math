-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left23Attachment : left23Stage.Attachment := by
  refine ⟨by decide +kernel,left23Ports,left23Rows,?_,left23Covered,left23ForestOK,left23JointEntries⟩
  intro q hit
  change ∀ p ∈ (left23Cache.ops left23Crossing left23Layout).incoming q, p.1 < 2^((left23Crossing.geometry left22Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left23Ports]
  exact bounds_on_hit _ _ _ left23JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
