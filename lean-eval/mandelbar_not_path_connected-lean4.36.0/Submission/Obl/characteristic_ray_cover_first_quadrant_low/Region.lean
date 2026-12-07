import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue031
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.RegionGlue044
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.Frozen

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover

/-- The two certificate subtrees cover the first quadrant below height one. -/
theorem region_alternative {c : ℂ} (hc : c ∈ Mandelbar)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (hu : c.im ≤ 1) : RegionAlternative c := by
  have hre : c.re ≤ 2 := (Complex.re_le_norm c).trans (norm_le_two_of_mem_mandelbar hc)
  rcases le_total c.re 1 with hx | hx
  · apply globalCoverNode07944 c _ hc
    simpa [Rectangle.Mem] using
      (show 0 ≤ c.re ∧ c.re ≤ 1 ∧ 0 ≤ c.im ∧ c.im ≤ 1 from ⟨hr, hx, hi, hu⟩)
  · apply globalCoverNode11367 c _ hc
    simpa [Rectangle.Mem] using
      (show 1 ≤ c.re ∧ c.re ≤ 2 ∧ 0 ≤ c.im ∧ c.im ≤ 1 from ⟨hx, hre, hi, hu⟩)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalParameterCover
