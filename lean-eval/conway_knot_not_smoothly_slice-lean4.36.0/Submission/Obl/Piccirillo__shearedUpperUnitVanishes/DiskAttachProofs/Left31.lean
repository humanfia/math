-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left29To31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left31Attachment : left31Stage.Attachment := by
  refine ⟨by decide +kernel,left31Ports,left31Rows,?_,left31Covered,left31ForestOK,left31JointEntries⟩
  intro q hit
  change ∀ p ∈ (left31Cache.ops left31Crossing left31Layout).incoming q, p.1 < 2^((left31Crossing.geometry left30Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left31Ports]
  exact bounds_on_hit _ _ _ left31JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
