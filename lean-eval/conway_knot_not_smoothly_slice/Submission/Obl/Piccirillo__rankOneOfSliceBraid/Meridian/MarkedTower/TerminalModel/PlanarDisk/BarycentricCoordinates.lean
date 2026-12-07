-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/BarycentricCoordinates.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/BarycentricCoordinates.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/BarycentricCoordinates.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/BarycentricCoordinates.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.HullWeights

noncomputable section


section
open Set
open scoped BigOperators
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskCoordinates
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_surface_conical_rounding.augmentedVertexMap, obligation o298, Submission/Obl/hs_polyhedral_surface_conical_rounding/SimplexCoordinates.lean:12-18, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_polyhedral_surface_conical_rounding | open Submission.Obl.hs_compact_locally_triangular_finite | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The affine augmentation of the vertex map records the sum of the weights. -/
noncomputable def augmentedVertexMap (t : ι → E) : (ι → ℝ) →ₗ[ℝ] (ℝ × E) where
  toFun w := (∑ i, w i, weightedPoint t w)
  map_add' u v := by
    ext <;> simp [weightedPoint, Finset.sum_add_distrib, add_smul]
  map_smul' a w := by
    ext <;> simp [weightedPoint, Finset.mul_sum, Finset.smul_sum, mul_smul]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_surface_conical_rounding.augmentedVertexMap_injective, obligation o298, Submission/Obl/hs_polyhedral_surface_conical_rounding/SimplexCoordinates.lean:20-26, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_polyhedral_surface_conical_rounding | open Submission.Obl.hs_compact_locally_triangular_finite | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem augmentedVertexMap_injective {t : ι → E} (ht : AffineIndependent ℝ t) :
    Function.Injective (augmentedVertexMap t) := by
  intro u v h
  have hsum : ∑ i, u i = ∑ i, v i := congrArg Prod.fst h
  have hpoint : weightedPoint t u = weightedPoint t v := congrArg Prod.snd h
  funext i
  exact ht.eq_of_sum_eq_sum hsum hpoint i (Finset.mem_univ i)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_surface_conical_rounding.exists_simplex_coordinates, obligation o298, Submission/Obl/hs_polyhedral_surface_conical_rounding/SimplexCoordinates.lean:28-63, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_polyhedral_surface_conical_rounding | open Submission.Obl.hs_compact_locally_triangular_finite | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Barycentric coordinates of an independent finite family extend affinely
and continuously to the ambient finite-dimensional vector space. -/
theorem exists_simplex_coordinates [FiniteDimensional ℝ E]
    (t : ι → E) (ht : AffineIndependent ℝ t) :
    ∃ c : E →ᵃ[ℝ] (ι → ℝ),
      (∀ w : ι → ℝ, ∑ i, w i = 1 → c (weightedPoint t w) = w) ∧
      (∀ x ∈ affineSpan ℝ (range t),
        (∑ i, c x i = 1) ∧ weightedPoint t (c x) = x) ∧
      (∀ x, x ∈ convexHull ℝ (range t) ↔
        x ∈ affineSpan ℝ (range t) ∧ ∀ i, 0 ≤ c x i) := by
  obtain ⟨L, hL⟩ := (augmentedVertexMap t).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (augmentedVertexMap_injective ht))
  let c : E →ᵃ[ℝ] (ι → ℝ) :=
    L.toAffineMap.comp ((AffineMap.const ℝ E (1 : ℝ)).prod (AffineMap.id ℝ E))
  have hc (w : ι → ℝ) (hw : ∑ i, w i = 1) : c (weightedPoint t w) = w := by
    have h := DFunLike.congr_fun hL w
    simpa [c, augmentedVertexMap, hw] using h
  have hspan (x : E) (hx : x ∈ affineSpan ℝ (range t)) :
      (∑ i, c x i = 1) ∧ weightedPoint t (c x) = x := by
    obtain ⟨w, hw, hxw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
    have hxw' : weightedPoint t w = x := by
      simpa [weightedPoint, Finset.univ.affineCombination_eq_linear_combination _ _ hw] using hxw.symm
    rw [← hxw', hc w hw]
    exact ⟨hw, rfl⟩
  refine ⟨c, hc, hspan, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := (convexHull_eq_weightedPoint_image t).symm ▸ hx
    refine ⟨convexHull_subset_affineSpan _ (mem_convexHull_of_exists_fintype w t hw.1 hw.2
      (fun i => mem_range_self i) rfl), ?_⟩
    rw [hc w hw.2]
    exact hw.1
  · rintro ⟨hx, hnonneg⟩
    have h := hspan x hx
    exact mem_convexHull_of_exists_fintype (c x) t hnonneg h.1
      (fun i => mem_range_self i) h.2


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_surface_conical_rounding.SimplexCoordinates, obligation o298, Submission/Obl/hs_polyhedral_surface_conical_rounding/SimplexCoordinates.lean:65-72, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_polyhedral_surface_conical_rounding | open Submission.Obl.hs_compact_locally_triangular_finite | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Ambient affine coordinates of a finite simplex. -/
structure SimplexCoordinates (t : ι → E) where
  map : E →ᵃ[ℝ] (ι → ℝ)
  on_weights : ∀ w : ι → ℝ, ∑ i, w i = 1 → map (weightedPoint t w) = w
  on_span : ∀ x ∈ affineSpan ℝ (range t),
    (∑ i, map x i = 1) ∧ weightedPoint t (map x) = x
  mem_hull : ∀ x, x ∈ convexHull ℝ (range t) ↔
    x ∈ affineSpan ℝ (range t) ∧ ∀ i, 0 ≤ map x i


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_surface_conical_rounding.simplexCoordinates, obligation o298, Submission/Obl/hs_polyhedral_surface_conical_rounding/SimplexCoordinates.lean:74-77, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_polyhedral_surface_conical_rounding | open Submission.Obl.hs_compact_locally_triangular_finite | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def simplexCoordinates [FiniteDimensional ℝ E]
    (t : ι → E) (ht : AffineIndependent ℝ t) : SimplexCoordinates t := by
  let h := exists_simplex_coordinates t ht
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskCoordinates
end

section
open Set
open scoped BigOperators
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskCoordinates
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SimplexCoordinates
variable {t : ι → E} (c : SimplexCoordinates t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_surface_conical_rounding.SimplexCoordinates.map_vertex, obligation o298, Submission/Obl/hs_polyhedral_surface_conical_rounding/SimplexCoordinates.lean:83-85, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_polyhedral_surface_conical_rounding | open Submission.Obl.hs_compact_locally_triangular_finite | variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace SimplexCoordinates | variable {t : ι → E} (c : SimplexCoordinates t)
theorem map_vertex [DecidableEq ι] (i : ι) : c.map (t i) = Pi.single i 1 := by
  classical
  simpa [weightedPoint] using c.on_weights (Pi.single i 1) (by simp)

end SimplexCoordinates
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskCoordinates
end

end
