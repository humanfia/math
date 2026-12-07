-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/HullWeights.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/HullWeights.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/HullWeights.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/HullWeights.lean.
import Mathlib

noncomputable section


section
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights
open Set
open scoped BigOperators
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_locally_triangular_finite.weightedPoint, obligation o271, Submission/Obl/hs_compact_locally_triangular_finite/Weights.lean:10-11, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compact_locally_triangular_finite | open Set | open scoped BigOperators | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The point specified by a finite family of barycentric weights. -/
def weightedPoint (t : ι → E) (w : ι → ℝ) : E := ∑ i, w i • t i


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compact_locally_triangular_finite.convexHull_eq_weightedPoint_image, obligation o271, Submission/Obl/hs_compact_locally_triangular_finite/Weights.lean:17-29, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compact_locally_triangular_finite | open Set | open scoped BigOperators | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The convex hull of a finite family is parametrized by the standard simplex. -/
lemma convexHull_eq_weightedPoint_image (t : ι → E) :
    convexHull ℝ (range t) = weightedPoint t '' stdSimplex ℝ ι := by
  classical
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by simp [weightedPoint]⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
      refine ⟨a • u + b • v, convex_stdSimplex ℝ ι hu hv ha hb hab, ?_⟩
      simp [weightedPoint, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_convexHull_of_exists_fintype w t hw.1 hw.2 (fun i => mem_range_self i) rfl

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights
end

end
