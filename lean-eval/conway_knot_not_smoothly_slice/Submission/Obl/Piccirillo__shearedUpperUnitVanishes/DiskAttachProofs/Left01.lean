-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left01Attachment : left01Stage.Attachment := by
  refine ⟨by decide +kernel,left01Ports,left01Rows,?_,left01Covered,left01ForestOK,left01JointEntries⟩
  intro q hit
  change ∀ p ∈ (left01Cache.ops left01Crossing left01Layout).incoming q, p.1 < 2^((left01Crossing.geometry emptyDisk).ports ⟨q.src,q.low⟩).2
  rw [← left01Ports]
  exact bounds_on_hit _ _ _ left01Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
