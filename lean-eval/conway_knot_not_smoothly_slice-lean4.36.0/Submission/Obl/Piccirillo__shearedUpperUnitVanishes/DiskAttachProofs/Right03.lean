-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right03Attachment : right03Stage.Attachment := by
  refine ⟨by decide +kernel,right03Ports,right03Rows,?_,right03Covered,right03ForestOK,right03JointEntries⟩
  intro q hit
  change ∀ p ∈ (right03Cache.ops right03Crossing right03Layout).incoming q, p.1 < 2^((right03Crossing.geometry right02Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right03Ports]
  exact bounds_on_hit _ _ _ right03Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
