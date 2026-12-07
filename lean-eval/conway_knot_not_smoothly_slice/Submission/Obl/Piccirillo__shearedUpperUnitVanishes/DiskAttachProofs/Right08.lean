-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right05To08

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right08Attachment : right08Stage.Attachment := by
  refine ⟨by decide +kernel,right08Ports,right08Rows,?_,right08Covered,right08ForestOK,right08JointEntries⟩
  intro q hit
  change ∀ p ∈ (right08Cache.ops right08Crossing right08Layout).incoming q, p.1 < 2^((right08Crossing.geometry right07Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right08Ports]
  exact bounds_on_hit _ _ _ right08Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
