import Submission.Obl.hs304_compact_cylinder_neutral.PrismModels
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteComplex
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304CompactSourceFunctors.TestPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance prismConstantsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance prismConstantsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance prismConstantsIsoClosed (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- A closed coefficient complex with a compact finite-polyhedron model is
one of the literal compact-source generators, up to its actual sheaf iso. -/
theorem subsetCoefficientComplex_mem_test_of_model (X : TopCat.{0}) [T2Space X]
    (A : Set X) (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (e : ↥K.space ≃ₜ A) : testObjects X (subsetCoefficientComplex X A) := by
  let Y := TopCat.of ↥K.space
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp (polyhedron_isCompact N K hK)
  let f : C(Y, X) := ⟨fun y => (e y).1, by fun_prop⟩
  have hf : IsClosedMap (TopCat.ofHom f) := f.continuous.isClosedMap
  have hinj : Function.Injective (TopCat.ofHom f) := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  let q : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let v : (derivedPush (TopCat.ofHom f)).obj (realConstantComplex Y) ≅
      subsetCoefficientComplex X A :=
    closedConstantDerivedIso (TopCat.ofHom f) hf hinj ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
        (locallyConstantPushIsoOfHomeomorph e (TopCat.ofHom f) q (fun _ => rfl))
  exact (testObjects X).prop_of_iso v
    ((generators X).le_triangEnvelope _ (Or.inr ⟨N, K, hK, f, ⟨Iso.refl _⟩⟩))

/-- The closed prism over a face, with its actual subspace topology. -/
def intervalFaceSupportHomeomorph {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) :
    unitInterval × convexHull ℝ (s : Set (Fin N → ℝ)) ≃ₜ
      ↥((Prod.snd : unitInterval × ↥K.space → ↥K.space) ⁻¹' faceSupport K s) where
  toFun := fun x => ⟨(x.1, ⟨x.2.1, K.convexHull_subset_space hs x.2.2⟩), x.2.2⟩
  invFun := fun x => (x.1.1, ⟨x.1.2.1, x.2⟩)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The constant complex on a finite polyhedron prism belongs to the fixed
compact-source core. Closed Mayer--Vietoris assembles the simplex prisms;
no global prism triangulation is assumed. -/
theorem intervalPolyhedronConstant_mem_test (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite) :
    testObjects (TopCat.of (unitInterval × ↥K.space))
      (realConstantComplex (TopCat.of (unitInterval × ↥K.space))) := by
  let X := TopCat.of (unitInterval × ↥K.space)
  let q : C(X, ↥K.space) := ⟨Prod.snd, continuous_snd⟩
  let P : Set ↥K.space → Prop := fun A =>
    testObjects X (subsetCoefficientComplex X (q ⁻¹' A))
  have hzero : P ∅ := by
    change testObjects X (subsetCoefficientComplex X (q ⁻¹' ∅))
    rw [Set.preimage_empty]
    exact (testObjects X).prop_of_isZero (subsetCoefficientComplex_empty_isZero X)
  have hunion : ∀ A B, IsClosed A → IsClosed B →
      P A → P B → P (A ∩ B) → P (A ∪ B) := by
    intro A B hA hB hPA hPB hPAB
    change testObjects X (subsetCoefficientComplex X (q ⁻¹' (A ∪ B)))
    rw [Set.preimage_union]
    apply subsetCoefficientComplex_union X (testObjects X) (q ⁻¹' A) (q ⁻¹' B)
      (hA.preimage q.continuous) (hB.preimage q.continuous) hPA hPB
    rw [← Set.preimage_inter]
    exact hPAB
  have hface : ∀ s ∈ K.faces, P (faceSupport K s) := by
    intro s hs
    obtain ⟨M, L, hL, ⟨e⟩⟩ := finiteSimplex_model_interval_face s
      (K.isRelLowerSet_faces hs).1 (K.indep hs)
    exact subsetCoefficientComplex_mem_test_of_model X (q ⁻¹' faceSupport K s)
      M L hL (e.trans (intervalFaceSupportHomeomorph K s hs))
  have hu := property_of_finite_faces K hK P hzero hface hunion
  change testObjects X (subsetCoefficientComplex X (q ⁻¹' Set.univ)) at hu
  rw [Set.preimage_univ] at hu
  exact (testObjects X).prop_of_iso
    ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
      (subsetCoefficientSheafUnivIso X ≪≫ (realConstantLCIso X).symm)) hu

/-- Constant-core membership transports along actual homeomorphisms. -/
theorem realConstant_mem_test_of_homeomorph {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    (h : testObjects X (realConstantComplex X)) : testObjects Y (realConstantComplex Y) := by
  let f : X ⟶ Y := TopCat.ofHom (e : C(X, Y))
  haveI : IsIso (canonicalConstantPush f) := canonicalConstantPush_isIso_of_iso
    (TopCat.isoOfHomeo e)
  exact (testObjects Y).prop_of_iso (asIso (canonicalConstantPush f)).symm
    (derivedPush_testObjects f _ h)

end
end Submission.Obl.hs304_compact_cylinder_neutral
