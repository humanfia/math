-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left14To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left14Attachment : left14Stage.Attachment := by
  refine ⟨by decide +kernel,left14Ports,left14Rows,?_,left14Covered,left14ForestOK,left14JointEntries⟩
  intro q hit
  change ∀ p ∈ (left14Cache.ops left14Crossing left14Layout).incoming q, p.1 < 2^((left14Crossing.geometry left13Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left14Ports]
  exact bounds_on_hit _ _ _ left14JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
