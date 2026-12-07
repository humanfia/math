-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left05To07

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left05Attachment : left05Stage.Attachment := by
  refine ⟨by decide +kernel,left05Ports,left05Rows,?_,left05Covered,left05ForestOK,left05JointEntries⟩
  intro q hit
  change ∀ p ∈ (left05Cache.ops left05Crossing left05Layout).incoming q, p.1 < 2^((left05Crossing.geometry left04Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left05Ports]
  exact bounds_on_hit _ _ _ left05Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
