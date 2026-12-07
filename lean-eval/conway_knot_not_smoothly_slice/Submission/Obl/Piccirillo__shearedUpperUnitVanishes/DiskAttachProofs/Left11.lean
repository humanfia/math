-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left10To12

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left11Attachment : left11Stage.Attachment := by
  refine ⟨by decide +kernel,left11Ports,left11Rows,?_,left11Covered,left11ForestOK,left11JointEntries⟩
  intro q hit
  change ∀ p ∈ (left11Cache.ops left11Crossing left11Layout).incoming q, p.1 < 2^((left11Crossing.geometry left10Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left11Ports]
  exact bounds_on_hit _ _ _ left11JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
