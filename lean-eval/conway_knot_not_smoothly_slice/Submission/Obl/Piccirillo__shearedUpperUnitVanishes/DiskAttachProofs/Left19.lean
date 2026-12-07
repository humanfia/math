-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left19Attachment : left19Stage.Attachment := by
  refine ⟨by decide +kernel,left19Ports,left19Rows,?_,left19Covered,left19ForestOK,left19JointEntries⟩
  intro q hit
  change ∀ p ∈ (left19Cache.ops left19Crossing left19Layout).incoming q, p.1 < 2^((left19Crossing.geometry left18Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left19Ports]
  exact bounds_on_hit _ _ _ left19JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
