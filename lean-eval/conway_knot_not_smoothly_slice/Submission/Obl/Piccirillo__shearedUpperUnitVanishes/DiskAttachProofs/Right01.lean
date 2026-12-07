-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right01Attachment : right01Stage.Attachment := by
  refine ⟨by decide +kernel,right01Ports,right01Rows,?_,right01Covered,right01ForestOK,right01JointEntries⟩
  intro q hit
  change ∀ p ∈ (right01Cache.ops right01Crossing right01Layout).incoming q, p.1 < 2^((right01Crossing.geometry emptyDisk).ports ⟨q.src,q.low⟩).2
  rw [← right01Ports]
  exact bounds_on_hit _ _ _ right01Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
