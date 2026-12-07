-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/ModelFacts.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/ModelFacts.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/ModelFacts.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/ModelFacts.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Flattening
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common

noncomputable section


section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace PlanarModel
variable {D : Set E} (M : PlanarModel D)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse_eq, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/ModelFacts.lean:17-20, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma inverse_eq {y : E} (hy : y ∈ D) :
    M.inverse y = (M.equiv.symm ⟨y, hy⟩).1 := by
  classical
  simp only [inverse, dite_eq_left hy]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse_mem, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/ModelFacts.lean:22-24, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma inverse_mem {y : E} (hy : y ∈ D) : M.inverse y ∈ M.complex.support := by
  rw [M.inverse_eq hy]
  exact (M.equiv.symm ⟨y, hy⟩).2


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.apply_inverse, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/ModelFacts.lean:26-27, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma apply_inverse {y : E} (hy : y ∈ D) : M.param (M.inverse y) = y := by
  rw [M.inverse_eq hy, M.param_eq, M.equiv.apply_symm_apply]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse_injOn, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/ModelFacts.lean:29-31, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma inverse_injOn : InjOn M.inverse D := by
  intro x hx y hy hxy
  rw [← M.apply_inverse hx, ← M.apply_inverse hy, hxy]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse_image, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/ModelFacts.lean:33-40, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma inverse_image : M.inverse '' D = M.complex.support := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact M.inverse_mem hx
  · intro x hx
    refine ⟨M.param x, ?_, M.inverse_apply hx⟩
    have hm : M.param x ∈ M.param '' M.complex.support := mem_image_of_mem M.param hx
    simpa only [M.image_eq] using hm

end PlanarModel
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

end
