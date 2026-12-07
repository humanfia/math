-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left05To07

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left07Attachment : left07Stage.Attachment := by
  refine ⟨by decide +kernel,left07Ports,left07Rows,?_,left07Covered,left07ForestOK,left07JointEntries⟩
  intro q hit
  change ∀ p ∈ (left07Cache.ops left07Crossing left07Layout).incoming q, p.1 < 2^((left07Crossing.geometry left06Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left07Ports]
  exact bounds_on_hit _ _ _ left07Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
