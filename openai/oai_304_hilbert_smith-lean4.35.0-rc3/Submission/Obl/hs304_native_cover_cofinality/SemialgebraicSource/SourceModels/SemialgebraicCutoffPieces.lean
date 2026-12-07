-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/SemialgebraicCutoffPieces.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/SemialgebraicCutoffPieces.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/SemialgebraicCutoffPieces.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.HalfspaceCutoff
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SemialgebraicCellUnions

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance cutoffPiecesDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Both actual closed-piece direct images of a source cutoff lie in the
fixed semialgebraic category. The compact boundary is retained for the
actual kernel short exact sequence and local restriction comparison. -/
theorem exists_semialgebraic_source_cutoff_pieces {N d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f))
    (F V : Set (Fin N → ℝ)) (hF : IsCompact F) (hFK : F ⊆ K.space)
    (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin N → ℝ),
      IsOpen ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ IsCompact (C \ U) ∧ C ⊆ K.space ∧
      semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
        (subsetCoefficientComplex (TopCat.of ↥K.space)
          ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' C))) ∧
      semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
        (subsetCoefficientComplex (TopCat.of ↥K.space)
          ((Subtype.val : ↥K.space → Fin N → ℝ) ⁻¹' (C \ U)))) := by
  obtain ⟨U, C, hopen, hFU, hUC, hCV, hCc, hCK, hCcover, hBcover⟩ :=
    Cutoff.exists_finite_polyhedron_halfspace_cutoff K hK F V hF hFK hV hFV
  exact ⟨U, C, hopen, hFU, hUC, hCV, hCc,
    finiteCompactHalfspaceCover_isCompact hBcover, hCK,
    semialgebraic_supported_cell_cover K C hCK hCcover f hf,
    semialgebraic_supported_cell_cover K (C \ U) (Set.sdiff_subset.trans hCK) hBcover f hf⟩

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
