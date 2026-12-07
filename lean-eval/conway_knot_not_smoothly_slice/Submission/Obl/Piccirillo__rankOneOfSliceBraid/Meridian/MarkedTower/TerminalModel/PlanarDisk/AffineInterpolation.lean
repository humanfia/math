-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/AffineInterpolation.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/AffineInterpolation.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/AffineInterpolation.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/AffineInterpolation.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.BarycentricCoordinates

noncomputable section


section
open Set
open scoped BigOperators
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.Interpolation
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskCoordinates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_tetrahedron_boundary_pl_cone.exists_affine_interpolant, obligation o410, Submission/Obl/hs_tetrahedron_boundary_pl_cone/Pieces.lean:44-54, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | namespace Submission.Obl.hs_tetrahedron_boundary_pl_cone | open Submission.Obl.hs_compact_locally_triangular_finite | open Submission.Obl.hs_polyhedral_surface_conical_rounding | variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Arbitrary prescribed values on an affinely independent finite family have
an ambient affine interpolant. -/
lemma exists_affine_interpolant [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {s : ι → E} (hs : AffineIndependent ℝ s) (v : ι → F) :
    ∃ A : E →ᵃ[ℝ] F, ∀ i, A (s i) = v i := by
  classical
  let c := simplexCoordinates s hs
  let A : E →ᵃ[ℝ] F :=
    ((LinearMap.snd ℝ ℝ F).comp (augmentedVertexMap v)).toAffineMap.comp c.map
  refine ⟨A, fun i => ?_⟩
  simp [A, c.map_vertex, augmentedVertexMap, weightedPoint]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.Interpolation
end

end
