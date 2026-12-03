-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/TestCutoff.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.FiniteUnionConstants
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.PolyhedronCutoff
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubspaceConstants
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffKernel

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance testCutoffDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The finite-polyhedron cutoff has actual closed-piece coefficient
complexes in the fixed test category, as well as the required support bounds. -/
theorem exists_finite_polyhedron_test_cutoff {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (F V : Set (Fin n → ℝ)) (hF : IsCompact F) (hFK : F ⊆ K.space)
    (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : K.space → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ C ⊆ K.space ∧
      testObjects (TopCat.of (Fin n → ℝ))
        (subsetCoefficientComplex (TopCat.of (Fin n → ℝ)) C) ∧
      testObjects (TopCat.of (Fin n → ℝ))
        (subsetCoefficientComplex (TopCat.of (Fin n → ℝ)) (C \ U)) := by
  obtain ⟨U, C, hopen, hFU, hUC, hCV, hCc, hCK, hC, hB⟩ :=
    Cutoff.exists_finite_polyhedron_cutoff K hK F V hF hFK hV hFV
  exact ⟨U, C, hopen, hFU, hUC, hCV, hCc, hCK,
    subsetConstant_mem_test_of_finite_convex_cover _ C hC,
    subsetConstant_mem_test_of_finite_convex_cover _ (C \ U) hB⟩

/-- The open cutoff kernel belongs to the test category on the finite
polyhedron itself. This is the source category needed before proper image. -/
theorem exists_finite_polyhedron_test_cutoff_on_source {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (F V : Set (Fin n → ℝ)) (hF : IsCompact F) (hFK : F ⊆ K.space)
    (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : K.space → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ C ⊆ K.space ∧
      testObjects (TopCat.of ↥K.space)
        (cutoffCoefficientComplex (TopCat.of ↥K.space)
          ((Subtype.val : K.space → Fin n → ℝ) ⁻¹' C)
          ((Subtype.val : K.space → Fin n → ℝ) ⁻¹' U)) := by
  obtain ⟨U, C, hopen, hFU, hUC, hCV, hCc, hCK, hC, hB⟩ :=
    Cutoff.exists_finite_polyhedron_cutoff K hK F V hF hFK hV hFV
  have hBc : IsCompact (C \ U) := by
    obtain ⟨A, hA, hEq⟩ := hB
    rw [← hEq]
    exact A.isCompact_biUnion fun a ha => (hA a ha).2
  have hCtest := subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    (Fin n → ℝ) K.space C hCK hC
  have hBtest := subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    (Fin n → ℝ) K.space (C \ U) (Set.sdiff_subset.trans hCK) hB
  exact ⟨U, C, hopen, hFU, hUC, hCV, hCc, hCK,
    cutoffCoefficientComplex_mem_test (TopCat.of ↥K.space) _ _
      (hBc.isClosed.preimage continuous_subtype_val) hCtest hBtest⟩

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
