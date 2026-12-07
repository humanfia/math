-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/Domain.lean.
-- Adapted from o108/x0243, Domain.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.HandleIncidence
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes
import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Function Set LeanEval.KnotTheory Submission.Lib.RibbonSurface
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
  (domain_iff planeDist planeDist_nonneg planeDist_sq capSquaredDist center unitLen unitLen_pos
   patchDisk patchDisk_interior patchDisk_mono)

theorem circle_in_domain (d : ℕ) : circle1 ⊆ domain d := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
  refine domain_iff.mpr ⟨hp.le, fun i => le_of_not_gt fun h => ?_⟩
  have inside := patchDisk_interior i (patchDisk_mono i (by norm_num : (4 : ℝ) ≤ 7) h.le)
  exact hp.not_lt inside

/-- Moving vertically toward the outer semicircle on the same side of the real
axis stays outside each of the holes. -/
theorem vertical_mem {d : ℕ} {x y v : ℝ} (hxy : (x,y) ∈ domain d)
    (out : y ^ 2 ≤ v ^ 2) (inside : x ^ 2 + v ^ 2 ≤ 1) : (x,v) ∈ domain d := by
  refine domain_iff.mpr ⟨inside, fun i => ((domain_iff.mp hxy).2 i).trans ?_⟩
  apply (sq_le_sq₀ (planeDist_nonneg (x,y) (center i))
    (planeDist_nonneg (x,v) (center i))).mp
  simp only [planeDist_sq, capSquaredDist, Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.center, sub_zero]
  linarith

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
