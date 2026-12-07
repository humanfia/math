-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left28Attachment : left28Stage.Attachment := by
  refine ⟨by decide +kernel,left28Ports,left28Rows,?_,left28Covered,left28ForestOK,left28JointEntries⟩
  intro q hit
  change ∀ p ∈ (left28Cache.ops left28Crossing left28Layout).incoming q, p.1 < 2^((left28Crossing.geometry left27Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left28Ports]
  exact bounds_on_hit _ _ _ left28JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
