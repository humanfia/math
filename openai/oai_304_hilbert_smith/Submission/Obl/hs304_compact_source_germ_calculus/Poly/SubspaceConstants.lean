-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/SubspaceConstants.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.FiniteUnionConstants

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance subspaceConstantsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance subspaceConstantsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance subspaceConstantsIsoClosed (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- A compact convex cell contained in an arbitrary Euclidean subspace is
a constant direct-image test object on that subspace itself. -/
theorem subsetConstant_mem_test_of_compact_convex_on_subspace
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S A : Set E) (hc : Convex ℝ A) (hk : IsCompact A) (hAS : A ⊆ S) :
    testObjects (TopCat.of S)
      (subsetCoefficientComplex (TopCat.of S) ((Subtype.val : S → E) ⁻¹' A)) := by
  rcases Set.eq_empty_or_nonempty A with rfl | hne
  · simpa using subsetConstant_empty_mem_test (TopCat.of S)
  · obtain ⟨N, K, hK, ⟨e⟩⟩ := finite_model_of_compact_convex E A hc hk hne
    exact subsetConstant_mem_test_of_finite_model (TopCat.of S) _
      (hk.isClosed.preimage continuous_subtype_val) N K hK
      (e.trans (nestedSubsetHomeomorph (TopCat.of E) S A hAS).symm)

/-- Finite compact-convex unions contained in a Euclidean subspace give
actual supported constants on that subspace. -/
theorem subsetConstant_mem_test_of_finite_convex_union_on_subspace
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) {ι : Type*} (s : Finset ι) (K : ι → Set E)
    (hK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i))
    (hKS : (⋃ i ∈ s, K i) ⊆ S) :
    testObjects (TopCat.of S) (subsetCoefficientComplex (TopCat.of S)
      ((Subtype.val : S → E) ⁻¹' (⋃ i ∈ s, K i))) := by
  apply Cutoff.finite_compact_convex_union_induction s K hK
    (fun A => A ⊆ S → testObjects (TopCat.of S)
      (subsetCoefficientComplex (TopCat.of S) ((Subtype.val : S → E) ⁻¹' A)))
    ?_ ?_ ?_ hKS
  · intro _
    simpa using subsetConstant_empty_mem_test (TopCat.of S)
  · intro A hc hk hAS
    exact subsetConstant_mem_test_of_compact_convex_on_subspace E S A hc hk hAS
  · intro A B hAc hBc hPA hPB hPAB hABS
    exact subsetCoefficientComplex_union (TopCat.of S) (testObjects (TopCat.of S))
      ((Subtype.val : S → E) ⁻¹' A) ((Subtype.val : S → E) ⁻¹' B)
      (hAc.isClosed.preimage continuous_subtype_val) (hBc.isClosed.preimage continuous_subtype_val)
      (hPA (Set.subset_union_left.trans hABS))
      (hPB (Set.subset_union_right.trans hABS))
      (hPAB ((Set.inter_subset_left.trans Set.subset_union_left).trans hABS))

theorem subsetConstant_mem_test_of_finite_convex_cover_on_subspace
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S C : Set E) (hCS : C ⊆ S)
    (hC : ∃ A : Finset (Set E), (∀ c ∈ A, Convex ℝ c ∧ IsCompact c) ∧
      (⋃ c ∈ A, c) = C) :
    testObjects (TopCat.of S)
      (subsetCoefficientComplex (TopCat.of S) ((Subtype.val : S → E) ⁻¹' C)) := by
  obtain ⟨A, hA, rfl⟩ := hC
  exact subsetConstant_mem_test_of_finite_convex_union_on_subspace E S A id hA hCS

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
