-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left14To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left13To16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left16Attachment : left16Stage.Attachment := by
  refine ⟨by decide +kernel,left16Ports,left16Rows,?_,left16Covered,left16ForestOK,left16JointEntries⟩
  intro q hit
  change ∀ p ∈ (left16Cache.ops left16Crossing left16Layout).incoming q, p.1 < 2^((left16Crossing.geometry left15Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left16Ports]
  exact bounds_on_hit _ _ _ left16JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
