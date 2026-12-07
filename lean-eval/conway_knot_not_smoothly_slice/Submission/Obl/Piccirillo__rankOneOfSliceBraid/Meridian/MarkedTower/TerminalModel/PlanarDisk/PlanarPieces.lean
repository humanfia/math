-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/PlanarPieces.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/PlanarPieces.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/PlanarPieces.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/PlanarPieces.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.AffinePieces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.PLApproximation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common

noncomputable section


section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.plane_complex_piecewise, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/PlanarPieces.lean:13-40, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma plane_complex_piecewise (K : PlaneComplex) (hpure : K.IsPure2) {f : Plane → E}
    (hf : ∀ s ∈ K.simplexes, ∃ A : Plane →ᵃ[ℝ] E, EqOn f A (K.cellCarrier s)) :
    PiecewiseAffineOn 3 K.support f := by
  classical
  let v : K.toTriangleMesh.Triangle → Fin 3 → Plane :=
    fun t => K.position ∘ K.toTriangleMesh.orderedVertex t
  have hv (t : K.toTriangleMesh.Triangle) :
      convexHull ℝ (range (v t)) = K.cellCarrier t.1 := by
    change convexHull ℝ (range (K.toTriangleMesh.position ∘ K.toTriangleMesh.orderedVertex t)) =
      convexHull ℝ (K.toTriangleMesh.position '' (t.1 : Set K.toTriangleMesh.Vertex))
    rw [range_comp, K.toTriangleMesh.range_orderedVertex t]
  refine ⟨Finset.univ.image v, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    exact K.toTriangleMesh.orderedVertex_affineIndependent t
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      exact K.cellCarrier_subset_support (K.mem_simplexes_of_mem_cells t.2) ((hv t) ▸ hxs)
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := K.exists_cell_of_mem_support hpure hx
      exact mem_iUnion₂.mpr ⟨v ⟨t, ht⟩, Finset.mem_image.mpr ⟨⟨t, ht⟩,
        Finset.mem_univ _, rfl⟩, (hv ⟨t, ht⟩).symm ▸ hxt⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    rw [hv t]
    exact hf t.1 (K.mem_simplexes_of_mem_cells t.2)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.finitePL_piecewise, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/PlanarPieces.lean:42-45, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma finitePL_piecewise {f : Plane → Plane} {D R : Set Plane}
    (C : FinitePLHomeomorphBetween f D R) : PiecewiseAffineOn 3 D f := by
  rw [← C.support_eq]
  exact plane_complex_piecewise C.complex C.pure C.affineOn


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.finitePL_inverse_piecewise, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/PlanarPieces.lean:47-51, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma finitePL_inverse_piecewise {f : Plane → Plane} {D R : Set Plane}
    (C : FinitePLHomeomorphBetween f D R) :
    PiecewiseAffineOn 3 R C.inverseOn := by
  have h := (finitePL_piecewise C).inverse C.injOn (fun x hx => C.inverseOn_apply hx)
  simpa only [C.image_eq] using h

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

end
