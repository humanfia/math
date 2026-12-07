-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left29To31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left29Attachment : left29Stage.Attachment := by
  refine ⟨by decide +kernel,left29Ports,left29Rows,?_,left29Covered,left29ForestOK,left29JointEntries⟩
  intro q hit
  change ∀ p ∈ (left29Cache.ops left29Crossing left29Layout).incoming q, p.1 < 2^((left29Crossing.geometry left28Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left29Ports]
  exact bounds_on_hit _ _ _ left29JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
