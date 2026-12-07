-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left13Attachment : left13Stage.Attachment := by
  refine ⟨by decide +kernel,left13Ports,left13Rows,?_,left13Covered,left13ForestOK,left13JointEntries⟩
  intro q hit
  change ∀ p ∈ (left13Cache.ops left13Crossing left13Layout).incoming q, p.1 < 2^((left13Crossing.geometry left12Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left13Ports]
  exact bounds_on_hit _ _ _ left13JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
