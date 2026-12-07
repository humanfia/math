
import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.E, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Basic.lean:12-12, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean (namespace renamed).
abbrev E := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.Disk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Basic.lean:13-13, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean (namespace renamed).
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.Essential, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Basic.lean:15-19, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Basic.lean (namespace renamed).
/-- The boundary loop, read in the regular level, does not extend to a disk. -/
def Essential {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk, Y)) : Prop :=
  ¬ ∃ c : C(Disk, {x : E | ρ x = 0}),
    ∀ z : Disk, ‖(z : ℂ)‖ = 1 → (c z : E) = q (d z)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
