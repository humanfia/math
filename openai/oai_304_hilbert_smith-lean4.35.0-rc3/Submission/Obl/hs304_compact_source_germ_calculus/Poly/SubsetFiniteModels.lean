-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/SubsetFiniteModels.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetDerived
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ConvexModels

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance subsetFiniteModelsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance subsetFiniteModelsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance subsetFiniteModelsIsoClosed (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- The actual extension by direct image of constant coefficients on a
subspace, placed in degree zero. -/
def subsetCoefficientComplex (X : TopCat.{0}) (A : Set X) : Ambient X :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
    (subsetCoefficientSheaf ℝ X A)

theorem subsetCoefficientSheaf_empty_isZero (X : TopCat.{0}) :
    IsZero (subsetCoefficientSheaf ℝ X ∅) := by
  rw [IsZero.iff_id_eq_zero]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro x
  exact False.elim x.1.2

theorem subsetCoefficientComplex_empty_isZero (X : TopCat.{0}) :
    IsZero (subsetCoefficientComplex X ∅) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map_isZero
    (subsetCoefficientSheaf_empty_isZero X)

theorem subsetConstant_empty_mem_test (X : TopCat.{0}) :
    testObjects X (subsetCoefficientComplex X ∅) :=
  (testObjects X).prop_of_isZero (subsetCoefficientComplex_empty_isZero X)

/-- A closed subspace with a finite-polyhedron model supplies its actual
constant direct-image complex as a compact-source test object. -/
theorem subsetConstant_mem_test_of_finite_model (X : TopCat.{0})
    (A : Set X) (hA : IsClosed A) (N : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (e : ↥K.space ≃ₜ A) : testObjects X (subsetCoefficientComplex X A) := by
  let q : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(↥K.space, X) := ⟨fun x => (e x).1, continuous_subtype_val.comp e.continuous⟩
  let f' : TopCat.of ↥K.space ⟶ X := TopCat.ofHom f
  have hf : IsClosedMap f' := hA.isClosedMap_subtype_val.comp e.isClosedMap
  have hinj : Function.Injective f' := Subtype.val_injective.comp e.injective
  let E : (derivedPush f').obj (realConstantComplex (TopCat.of ↥K.space)) ≅
      subsetCoefficientComplex X A :=
    closedConstantDerivedIso f' hf hinj ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
        (locallyConstantPushIsoOfHomeomorph ℝ e f' q (fun _ => rfl))
  exact (generators X).le_triangEnvelope _
    (Or.inr ⟨N, K, hK, f, ⟨E.symm⟩⟩)

/-- Nonempty compact convex cells, including lower-dimensional ones, supply
the actual direct-image constants in the fixed test category. -/
theorem subsetConstant_mem_test_of_compact_convex
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Set E) (hc : Convex ℝ A) (hk : IsCompact A) (hne : A.Nonempty) :
    testObjects (TopCat.of E) (subsetCoefficientComplex (TopCat.of E) A) := by
  obtain ⟨N, K, hK, ⟨e⟩⟩ := finite_model_of_compact_convex E A hc hk hne
  exact subsetConstant_mem_test_of_finite_model (TopCat.of E) A hk.isClosed N K hK e

/-- The compact-convex statement also includes the empty cell. -/
theorem subsetConstant_mem_test_of_compact_convex' (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Set E) (hc : Convex ℝ A) (hk : IsCompact A) :
    testObjects (TopCat.of E) (subsetCoefficientComplex (TopCat.of E) A) := by
  rcases Set.eq_empty_or_nonempty A with rfl | hne
  · exact subsetConstant_empty_mem_test _
  · exact subsetConstant_mem_test_of_compact_convex E A hc hk hne

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
