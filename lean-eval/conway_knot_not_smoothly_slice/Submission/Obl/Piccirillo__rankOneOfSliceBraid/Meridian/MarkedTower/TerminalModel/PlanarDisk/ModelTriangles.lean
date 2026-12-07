-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/ModelTriangles.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/ModelTriangles.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/ModelTriangles.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/ModelTriangles.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.ModelRealization
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common

noncomputable section

open scoped Classical

section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyVertices, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:15-17, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- All vertices in the given finite triangle family. -/
def familyVertices (T : Finset (Fin 3 → E)) : Finset E :=
  by classical exact T.biUnion (fun t => Finset.univ.image t)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.mem_familyVertices, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:19-22, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma mem_familyVertices (T : Finset (Fin 3 → E)) (t : Fin 3 → E) (ht : t ∈ T)
    (i : Fin 3) : t i ∈ familyVertices T := by
  classical
  exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyFace, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:24-26, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The face indexed by a triangle, using the shared vertex type. -/
def familyFace (T : Finset (Fin 3 → E)) (t : Fin 3 → E) : Finset (familyVertices T) :=
  by classical exact Finset.univ.filter (fun v => v.1 ∈ range t)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyFace_image, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:28-37, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma familyFace_image (T : Finset (Fin 3 → E)) (t : Fin 3 → E) (ht : t ∈ T) :
    Subtype.val '' (familyFace T t : Set (familyVertices T)) = range t := by
  classical
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  · rintro ⟨i, rfl⟩
    exact ⟨⟨t i, mem_familyVertices T t ht i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_range_self i⟩, rfl⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyFace_card, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:39-48, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma familyFace_card (T : Finset (Fin 3 → E)) (t : Fin 3 → E) (ht : t ∈ T)
    (hind : AffineIndependent ℝ t) : (familyFace T t).card = 3 := by
  classical
  have hi : (familyFace T t).image Subtype.val = Finset.univ.image t := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ,
      familyFace_image T t ht]
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, hi,
    Finset.card_image_of_injective _ hind.injective]
  simp


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyComplex, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:50-57, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
@[reducible] def familyComplex (T : Finset (Fin 3 → E)) (hind : ∀ t ∈ T, AffineIndependent ℝ t) :
    IntrinsicTwoComplex where
  Vertex := familyVertices T
  faces := T.image (familyFace T)
  faces_card := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact familyFace_card T t ht (hind t ht)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyRealization, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:59-82, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def familyRealization (T : Finset (Fin 3 → E)) (hind : ∀ t ∈ T, AffineIndependent ℝ t)
    (hmeet : ∀ t ∈ T, ∀ u ∈ T,
      convexHull ℝ (range t) ∩ convexHull ℝ (range u) = convexHull ℝ (range t ∩ range u)) :
    AffineRealization (familyComplex T hind) E where
  position := Subtype.val
  injective := Subtype.val_injective
  independent := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    let e : (familyFace T t) ↪ range t :=
      ⟨fun v => ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩,
        by
          intro v w h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : range t => z.1) h⟩
    exact (hind t ht).range.comp_embedding e
  meet := by
    intro s hs q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.coe_inter, image_inter Subtype.val_injective,
      familyFace_image T t ht, familyFace_image T u hu]
    exact hmeet t ht u hu


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.familyRealization_support, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/TriangleFamily.lean:84-100, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma familyRealization_support (T : Finset (Fin 3 → E))
    (hind : ∀ t ∈ T, AffineIndependent ℝ t)
    (hmeet : ∀ t ∈ T, ∀ u ∈ T,
      convexHull ℝ (range t) ∩ convexHull ℝ (range u) = convexHull ℝ (range t ∩ range u)) :
    (familyRealization T hind hmeet).support = ⋃ t ∈ T, convexHull ℝ (range t) := by
  classical
  change (⋃ s ∈ T.image (familyFace T),
    convexHull ℝ (Subtype.val '' (s : Set (familyVertices T)))) = _
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hx⟩
    rw [familyFace_image T t ht] at hx
    exact ⟨t, ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨familyFace T t, ⟨t, ht, rfl⟩, ?_⟩
    rwa [familyFace_image T t ht]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

end
