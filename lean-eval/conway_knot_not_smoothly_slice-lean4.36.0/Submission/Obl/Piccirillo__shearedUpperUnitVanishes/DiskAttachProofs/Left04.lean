-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left04Attachment : left04Stage.Attachment := by
  refine ⟨by decide +kernel,left04Ports,left04Rows,?_,left04Covered,left04ForestOK,left04JointEntries⟩
  intro q hit
  change ∀ p ∈ (left04Cache.ops left04Crossing left04Layout).incoming q, p.1 < 2^((left04Crossing.geometry left03Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left04Ports]
  exact bounds_on_hit _ _ _ left04Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
