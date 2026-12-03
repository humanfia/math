-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/SemialgebraicCellConstants.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/SemialgebraicCellConstants.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/SemialgebraicCellConstants.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolytopeGraphs
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.FiniteHalfspaces
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SubspaceConstants
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SemialgebraicCutoff

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance cellConstantsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cellConstantsSemialgebraicNonempty (d : ℕ) :
    (semialgebraicGenerators d).Nonempty := ⟨0, Or.inl rfl⟩
local instance cellConstantsSemialgebraicTriangulated (d : ℕ) :
    (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance cellConstantsSemialgebraicIsoClosed (d : ℕ) :
    (semialgebraicObjects d).IsClosedUnderIsomorphisms := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- Direct image of the ACTUAL supported constant complex on any compact
finite-halfspace source cell lies in the fixed semialgebraic category. -/
theorem semialgebraic_supported_cell_constant {N d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (T : Set (Fin N → ℝ)) (hTK : T ⊆ K.space)
    (hTpoly : HasFiniteHalfspaces T) (hTk : IsCompact T)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex (TopCat.of ↥K.space) ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' T))) := by
  let X := TopCat.of ↥K.space
  let Y := (TestSpace.sphere d).top
  let q : X ⟶ Y := TopCat.ofHom f
  rcases Set.eq_empty_or_nonempty T with rfl | hTne
  · have : (derivedPush q).Additive := by
      dsimp [derivedPush]
      infer_instance
    exact (semialgebraicObjects d).prop_of_isZero
      ((derivedPush q).map_isZero (subsetCoefficientComplex_empty_isZero X))
  · obtain ⟨ι, hι, a, c, hT⟩ := hTpoly
    let : Fintype ι := hι
    obtain ⟨M, L, hL, h, hg⟩ := compact_halfspace_semialgebraic_source_model
      K T hTK a c hT hTk hTne f hf
    let S : Set X := (Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' T
    let he : ↥L.space ≃ₜ S :=
      h.trans (nestedSubsetHomeomorph (TopCat.of (Fin N → ℝ)) K.space T hTK).symm
    exact Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.semialgebraic_push_subset_of_model
      (X := X) S L hL he f hg

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
