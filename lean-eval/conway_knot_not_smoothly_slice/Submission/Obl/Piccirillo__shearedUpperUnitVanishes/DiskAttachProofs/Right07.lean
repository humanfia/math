-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right05To08

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right07Attachment : right07Stage.Attachment := by
  refine ⟨by decide +kernel,right07Ports,right07Rows,?_,right07Covered,right07ForestOK,right07JointEntries⟩
  intro q hit
  change ∀ p ∈ (right07Cache.ops right07Crossing right07Layout).incoming q, p.1 < 2^((right07Crossing.geometry right06Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right07Ports]
  exact bounds_on_hit _ _ _ right07Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
