-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left21To24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left24Attachment : left24Stage.Attachment := by
  refine ⟨by decide +kernel,left24Ports,left24Rows,?_,left24Covered,left24ForestOK,left24JointEntries⟩
  intro q hit
  change ∀ p ∈ (left24Cache.ops left24Crossing left24Layout).incoming q, p.1 < 2^((left24Crossing.geometry left23Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left24Ports]
  exact bounds_on_hit _ _ _ left24JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
