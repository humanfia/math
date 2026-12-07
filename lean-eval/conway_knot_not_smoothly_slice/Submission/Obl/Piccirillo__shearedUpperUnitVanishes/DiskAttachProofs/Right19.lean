-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right19Attachment : right19Stage.Attachment := by
  refine ⟨by decide +kernel,right19Ports,right19Rows,?_,right19Covered,right19ForestOK,right19JointEntries⟩
  intro q hit
  change ∀ p ∈ (right19Cache.ops right19Crossing right19Layout).incoming q, p.1 < 2^((right19Crossing.geometry right18Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right19Ports]
  exact bounds_on_hit _ _ _ right19JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
