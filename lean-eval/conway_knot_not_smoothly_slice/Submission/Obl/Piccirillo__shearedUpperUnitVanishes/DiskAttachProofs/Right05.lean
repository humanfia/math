-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right05To08

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right05Attachment : right05Stage.Attachment := by
  refine ⟨by decide +kernel,right05Ports,right05Rows,?_,right05Covered,right05ForestOK,right05JointEntries⟩
  intro q hit
  change ∀ p ∈ (right05Cache.ops right05Crossing right05Layout).incoming q, p.1 < 2^((right05Crossing.geometry right04Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right05Ports]
  exact bounds_on_hit _ _ _ right05Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
