-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAttachProofs/Left02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAttachment
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLabelChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCovered.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestChecks.Left01To04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointChecks.Left01To04

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAttachProofs/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

theorem left02Attachment : left02Stage.Attachment := by
  refine ⟨by decide +kernel,left02Ports,left02Rows,?_,left02Covered,left02ForestOK,left02JointEntries⟩
  intro q hit
  change ∀ p ∈ (left02Cache.ops left02Crossing left02Layout).incoming q, p.1 < 2^((left02Crossing.geometry left01Reduced).ports ⟨q.src,q.low⟩).2
  rw [← left02Ports]
  exact bounds_on_hit _ _ _ left02Labels q hit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
