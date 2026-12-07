-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left20Attachment : left20Stage.Attachment := by
  refine ⟨by decide +kernel,left20Ports,left20Rows,?_,left20Covered,left20ForestOK,left20JointEntries⟩
  intro q hit
  change ∀ p ∈ (left20Cache.ops left20Crossing left20Layout).incoming q, p.1 < 2^((left20Crossing.geometry left19Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left20Ports]
  exact bounds_on_hit _ _ _ left20JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
