-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left25To28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left27Attachment : left27Stage.Attachment := by
  refine ⟨by decide +kernel,left27Ports,left27Rows,?_,left27Covered,left27ForestOK,left27JointEntries⟩
  intro q hit
  change ∀ p ∈ (left27Cache.ops left27Crossing left27Layout).incoming q, p.1 < 2^((left27Crossing.geometry left26Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left27Ports]
  exact bounds_on_hit _ _ _ left27JointLabels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
