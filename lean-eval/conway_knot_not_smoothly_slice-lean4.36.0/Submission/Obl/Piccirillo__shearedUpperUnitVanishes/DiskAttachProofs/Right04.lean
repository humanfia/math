-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Right04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Right01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Right01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem right04Attachment : right04Stage.Attachment := by
  refine ⟨by decide +kernel,right04Ports,right04Rows,?_,right04Covered,right04ForestOK,right04JointEntries⟩
  intro q hit
  change ∀ p ∈ (right04Cache.ops right04Crossing right04Layout).incoming q, p.1 < 2^((right04Crossing.geometry right03Reduced).ports ⟨q.src,q.low⟩).2
  rw [← right04Ports]
  exact bounds_on_hit _ _ _ right04Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
