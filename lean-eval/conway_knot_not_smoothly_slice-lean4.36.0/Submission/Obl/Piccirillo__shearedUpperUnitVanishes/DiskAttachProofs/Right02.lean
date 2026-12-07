-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right02Attachment : right02Stage.Attachment := by
  refine ⟨by decide +kernel,right02Ports,right02Rows,?_,right02Covered,right02ForestOK,right02JointEntries⟩
  intro q hit
  change ∀ p ∈ (right02Cache.ops right02Crossing right02Layout).incoming q, p.1 < 2^((right02Crossing.geometry right01Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right02Ports]
  exact bounds_on_hit _ _ _ right02Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
