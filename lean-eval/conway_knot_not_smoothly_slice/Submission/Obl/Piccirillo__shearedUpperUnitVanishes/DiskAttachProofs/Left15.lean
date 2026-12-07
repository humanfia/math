-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left14To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left15Attachment : left15Stage.Attachment := by
  refine ⟨by decide +kernel,left15Ports,left15Rows,?_,left15Covered,left15ForestOK,left15JointEntries⟩
  intro q hit
  change ∀ p ∈ (left15Cache.ops left15Crossing left15Layout).incoming q, p.1 < 2^((left15Crossing.geometry left14Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left15Ports]
  exact bounds_on_hit _ _ _ left15JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
