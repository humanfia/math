-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left08

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left08Attachment : left08Stage.Attachment := by
  refine ⟨by decide +kernel,left08Ports,left08Rows,?_,left08Covered,left08ForestOK,left08JointEntries⟩
  intro q hit
  change ∀ p ∈ (left08Cache.ops left08Crossing left08Layout).incoming q, p.1 < 2^((left08Crossing.geometry left07Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left08Ports]
  exact bounds_on_hit _ _ _ left08Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
