-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left03Attachment : left03Stage.Attachment := by
  refine ⟨by decide +kernel,left03Ports,left03Rows,?_,left03Covered,left03ForestOK,left03JointEntries⟩
  intro q hit
  change ∀ p ∈ (left03Cache.ops left03Crossing left03Layout).incoming q, p.1 < 2^((left03Crossing.geometry left02Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left03Ports]
  exact bounds_on_hit _ _ _ left03Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
