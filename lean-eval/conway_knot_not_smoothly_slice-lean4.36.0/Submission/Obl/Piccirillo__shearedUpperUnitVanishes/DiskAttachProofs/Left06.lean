-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left05To07

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left06Attachment : left06Stage.Attachment := by
  refine ⟨by decide +kernel,left06Ports,left06Rows,?_,left06Covered,left06ForestOK,left06JointEntries⟩
  intro q hit
  change ∀ p ∈ (left06Cache.ops left06Crossing left06Layout).incoming q, p.1 < 2^((left06Crossing.geometry left05Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left06Ports]
  exact bounds_on_hit _ _ _ left06Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
