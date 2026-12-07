-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left29To31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left30Attachment : left30Stage.Attachment := by
  refine ⟨by decide +kernel,left30Ports,left30Rows,?_,left30Covered,left30ForestOK,left30JointEntries⟩
  intro q hit
  change ∀ p ∈ (left30Cache.ops left30Crossing left30Layout).incoming q, p.1 < 2^((left30Crossing.geometry left29Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left30Ports]
  exact bounds_on_hit _ _ _ left30JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
