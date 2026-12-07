
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O044.DiskExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.Boundary, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Essential.lean:13-13, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Essential.lean (namespace renamed).
abbrev Boundary := ↥(sphere (0 : ℂ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.boundaryInclusion, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Essential.lean:15-16, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Essential.lean (namespace renamed).
noncomputable def boundaryInclusion : C(Boundary, Disk) :=
  ContinuousMap.inclusion sphere_subset_closedBall

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Metric
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.boundaryMap, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Essential.lean:21-26, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Essential.lean (namespace renamed).
/-- The boundary, as a map to the regular level surface. -/
noncomputable def boundaryMap (hq : Continuous q)
    (hz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0) :
    C(Boundary, {x : E | ρ x = 0}) where
  toFun z := ⟨q (d (boundaryInclusion z)), hz _ (mem_sphere_zero_iff_norm.mp z.property)⟩
  continuous_toFun := (hq.comp (d.continuous.comp boundaryInclusion.continuous)).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.essential_iff_not_nullhomotopic, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Essential.lean:28-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Essential.lean (namespace renamed).
/-- The exact non-extension clause is equivalent to non-nullhomotopy of the boundary. -/
theorem essential_iff_not_nullhomotopic (hq : Continuous q)
    (hz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0) :
    Essential q ρ d ↔ ¬ (boundaryMap hq hz).Nullhomotopic := by
  apply not_congr
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ⟨0, by simp⟩, ?_⟩
    apply ContinuousMap.Homotopic.symm
    apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_disk_extension
      (boundaryMap hq hz) c
    intro z
    apply Subtype.ext
    exact hc _ (mem_sphere_zero_iff_norm.mp z.property)
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, _⟩ :=
      Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_pi1_endomorphism_map.exists_disk_extension_of_nullhomotopic
        (⟨1, by simp⟩ : Boundary) (boundaryMap hq hz) y hy.symm
    refine ⟨c, ?_⟩
    intro z hzn
    exact congrArg Subtype.val (hc ⟨z, mem_sphere_zero_iff_norm.mpr hzn⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.essential_iff_of_boundary_homotopic, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Essential.lean:50-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Essential.lean (namespace renamed).
/-- A free homotopy of the boundary in the level surface preserves essentiality. -/
theorem essential_iff_of_boundary_homotopic {q' : Y → E} {e : C(Disk, Y)}
    (hq : Continuous q) (hq' : Continuous q')
    (hdz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0)
    (hez : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q' (e z)) = 0)
    (H : (boundaryMap hq hdz).Homotopic (boundaryMap hq' hez)) :
    Essential q ρ d ↔ Essential q' ρ e := by
  rw [essential_iff_not_nullhomotopic hq hdz, essential_iff_not_nullhomotopic hq' hez]
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, H.symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, H.trans hy⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
