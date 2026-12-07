-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/FiniteUnionConstants.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetUnionTriangle
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.FiniteConvexUnions

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance finiteUnionConstantsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteUnionConstantsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance finiteUnionConstantsIsoClosed (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- Constants supported on a finite union of compact convex Euclidean cells
are objects of the actual thick compact-source test category. -/
theorem subsetConstant_mem_test_of_finite_convex_union
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (s : Finset ι) (K : ι → Set E)
    (hK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i)) :
    testObjects (TopCat.of E)
      (subsetCoefficientComplex (TopCat.of E) (⋃ i ∈ s, K i)) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => simpa using subsetConstant_empty_mem_test (TopCat.of E)
  | @insert a s ha ih =>
      have haK := hK a (Finset.mem_insert_self a s)
      have hsK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i) :=
        fun i hi => hK i (Finset.mem_insert_of_mem hi)
      have hc : IsCompact (⋃ i ∈ s, K i) :=
        Finset.isCompact_biUnion s (fun i hi => (hsK i hi).2)
      have hinter : testObjects (TopCat.of E) (subsetCoefficientComplex (TopCat.of E)
          (K a ∩ ⋃ i ∈ s, K i)) := by
        simpa only [Set.inter_iUnion] using ih (fun i => K a ∩ K i)
          (fun i hi => ⟨haK.1.inter (hsK i hi).1,
            haK.2.inter_right (hsK i hi).2.isClosed⟩)
      have hu := subsetCoefficientComplex_union (TopCat.of E) (testObjects (TopCat.of E))
        (K a) (⋃ i ∈ s, K i) haK.2.isClosed hc.isClosed
        (subsetConstant_mem_test_of_compact_convex' E (K a) haK.1 haK.2) (ih K hsK) hinter
      simpa using hu

/-- The finite-convex-cover interface produced by the cutoff topology gives
an actual supported constant test object. -/
theorem subsetConstant_mem_test_of_finite_convex_cover
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E)
    (hS : ∃ A : Finset (Set E), (∀ c ∈ A, Convex ℝ c ∧ IsCompact c) ∧
      (⋃ c ∈ A, c) = S) :
    testObjects (TopCat.of E) (subsetCoefficientComplex (TopCat.of E) S) := by
  obtain ⟨A, hA, rfl⟩ := hS
  exact subsetConstant_mem_test_of_finite_convex_union E A id hA

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
