-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left17To20

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left17Attachment : left17Stage.Attachment := by
  refine ⟨by decide +kernel,left17Ports,left17Rows,?_,left17Covered,left17ForestOK,left17JointEntries⟩
  intro q hit
  change ∀ p ∈ (left17Cache.ops left17Crossing left17Layout).incoming q, p.1 < 2^((left17Crossing.geometry left16Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left17Ports]
  exact bounds_on_hit _ _ _ left17JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
