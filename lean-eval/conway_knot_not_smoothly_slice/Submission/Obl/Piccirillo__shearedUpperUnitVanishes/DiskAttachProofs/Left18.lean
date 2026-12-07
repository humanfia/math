-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left18Attachment : left18Stage.Attachment := by
  refine ⟨by decide +kernel,left18Ports,left18Rows,?_,left18Covered,left18ForestOK,left18JointEntries⟩
  intro q hit
  change ∀ p ∈ (left18Cache.ops left18Crossing left18Layout).incoming q, p.1 < 2^((left18Crossing.geometry left17Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left18Ports]
  exact bounds_on_hit _ _ _ left18JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
