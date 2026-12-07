-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/AffineImages.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/AffineImages.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/AffineImages.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/AffineImages.lean.
import Mathlib

noncomputable section


section
open Set
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine
variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_tetrahedron_pl_boundary_image.affineIndependent_image_of_injOn, obligation o407, Submission/Obl/hs_tetrahedron_pl_boundary_image/AffineImage.lean:10-26, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_tetrahedron_pl_boundary_image | variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
/-- Injectivity on the convex hull suffices to preserve affine independence.
Radon's partition would otherwise identify points in two disjoint faces. -/
theorem affineIndependent_image_of_injOn {t : ι → E}
    (ht : AffineIndependent ℝ t) (A : E →ᵃ[ℝ] F)
    (hA : InjOn A (convexHull ℝ (range t))) :
    AffineIndependent ℝ (A ∘ t) := by
  by_contra h
  obtain ⟨I, z, hz, hz'⟩ := Convex.radon_partition h
  rw [image_comp, ← A.image_convexHull] at hz hz'
  obtain ⟨x, hx, hxz⟩ := hz
  obtain ⟨y, hy, hyz⟩ := hz'
  have hxy : x = y := hA
    (convexHull_mono (image_subset_range _ _) hx)
    (convexHull_mono (image_subset_range _ _) hy) (hxz.trans hyz.symm)
  subst y
  exact (ht.affineSpan_disjoint_of_disjoint disjoint_compl_right).le_bot
    ⟨convexHull_subset_affineSpan _ hx, convexHull_subset_affineSpan _ hy⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_tetrahedron_pl_boundary_image.image_hull_of_eqOn, obligation o407, Submission/Obl/hs_tetrahedron_pl_boundary_image/AffineImage.lean:28-34, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_tetrahedron_pl_boundary_image | variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
/-- An affine formula on a simplex takes its hull to the hull of the image vertices. -/
theorem image_hull_of_eqOn {t : ι → E} {f : E → F} (A : E →ᵃ[ℝ] F)
    (hA : EqOn f A (convexHull ℝ (range t))) :
    f '' convexHull ℝ (range t) = convexHull ℝ (range (f ∘ t)) := by
  have hv : f ∘ t = A ∘ t := funext fun i => hA (subset_convexHull ℝ _ (mem_range_self i))
  rw [hv, range_comp, ← A.image_convexHull]
  exact hA.image_eq

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine
end

end
