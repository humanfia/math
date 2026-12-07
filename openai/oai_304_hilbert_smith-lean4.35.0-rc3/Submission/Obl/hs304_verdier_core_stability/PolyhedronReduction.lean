import Submission.Obl.hs304_verdier_core_stability.Reduction
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304TestTopology.BallPolyhedron

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

local instance polyhedronDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance polyhedronTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance polyhedronTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance
local instance polyhedronLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- A finite geometric polyhedron is itself one of the literal local test spaces. -/
def polyhedronTestSpace (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) : TestSpace where
  top := TopCat.of ↥K.space
  euclidean := by
    let e : (Fin N → ℝ) ≃ₜ EuclideanSpace ℝ (Fin N) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph
    exact ⟨N, e '' K.space,
      (e.isClosedMap _ (polyhedron_isCompact N K hK).isClosed).isLocallyClosed,
      ⟨e.image K.space⟩⟩

/-- A finite polyhedral model puts the actual degree-zero constant in the core. -/
theorem constant_test_of_polyhedron_model (X : TopCat.{0})
    (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (e : ↥K.space ≃ₜ X) : testObjects X (realConstantComplex X) := by
  let e' : TopCat.of ↥K.space ≅ X := TopCat.isoOfHomeo e
  haveI : IsIso (canonicalConstantPush e'.hom) := canonicalConstantPush_isIso_of_iso e'
  let ce := asIso (canonicalConstantPush e'.hom)
  apply (generators X).le_triangEnvelope
  exact Or.inr ⟨N, K, hK, (e : C(↥K.space, X)),
    ⟨ce⟩⟩

theorem polyhedron_constant_test (N : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite) :
    testObjects (polyhedronTestSpace N K hK).top
      (realConstantComplex (polyhedronTestSpace N K hK).top) :=
  constant_test_of_polyhedron_model _ N K hK (Homeomorph.refl _)

theorem ball_constant_test (n : ℕ) :
    testObjects (TestSpace.closedBall n).top
      (realConstantComplex (TestSpace.closedBall n).top) := by
  obtain ⟨N, K, hK, ⟨e⟩⟩ :=
    Submission.Lib.HS304TestTopology.exists_finiteSimplex_model_closedBall
      (EuclideanSpace ℝ (Fin n)) 1 zero_lt_one
  exact constant_test_of_polyhedron_model _ N K hK e

/-- The specified compact polyhedron constant, as an object of the actual test category. -/
def polyhedronConstant (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) : TestCategory (polyhedronTestSpace N K hK).top :=
  ⟨realConstantComplex _, polyhedron_constant_test N K hK⟩

/-- Proper comparison transports core membership of a local dual. -/
theorem proper_dual_test {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) (A : LocalCategory (L X))
    (hA : testObjects X.top ((M.duality X).obj A).obj) :
    testObjects Y.top ((M.duality Y).obj ((M.proper X Y f hf).functor.obj A)).obj := by
  apply (testObjects Y.top).prop_of_iso
    ((localInclusion (L Y)).mapIso ((M.proper X Y f hf).compare A))
  apply (testObjects Y.top).prop_of_iso
    ((M.properUnderlying X Y f hf).app ((M.duality X).obj A)).symm
  exact derivedPush_testObjects (TopCat.ofHom f) _ hA

/-- Every generator dual comes from a constant on its compact polyhedral source.
The final extension through the fixed thick envelope is entirely categorical. -/
theorem core_stability_of_polyhedron_constants {j : ℕ}
    (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L)
    (hpoly : ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (hK : K.faces.Finite),
      testObjects (polyhedronTestSpace N K hK).top
        ((M.duality (polyhedronTestSpace N K hK)).obj
          ((coreToLocal (L (polyhedronTestSpace N K hK))).obj
            (polyhedronConstant N K hK))).obj)
    (X : TestSpace) (A : TestCategory X.top) :
    testObjects X.top ((M.duality X).obj ((coreToLocal (L X)).obj A)).obj := by
  apply core_stability_of_generators (L X) (M.duality X) (M.exact X) _ A
  intro B hB
  rcases hB with hB | ⟨N, K, hK, f, ⟨e⟩⟩
  · have hzero : IsZero B := by
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      change 𝟙 B.obj = 0
      rw [hB]
      exact (isZero_zero (Ambient X.top)).eq_of_src _ _
    letI := (M.duality X).additive
    exact (testObjects X.top).prop_of_isZero
      ((localInclusion (L X)).map_isZero ((M.duality X).functor.map_isZero hzero.op))
  · let Y := polyhedronTestSpace N K hK
    let C := (coreToLocal (L Y)).obj (polyhedronConstant N K hK)
    have hf : IsProperMap f := generatorMap_isProper X N K hK f
    let e' : B ≅ (M.proper Y X f hf).functor.obj C :=
      ObjectProperty.isoMk (L X).objects
        (e ≪≫ ((M.properUnderlying Y X f hf).app C).symm)
    exact (testObjects X.top).prop_of_iso
      ((localInclusion (L X)).mapIso ((M.duality X).functor.mapIso e'.op))
      (proper_dual_test M Y X f hf C (hpoly N K hK))

end

end Submission.Obl.hs304_verdier_core_stability
