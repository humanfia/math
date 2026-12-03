import Submission.Obl.hs304_semialgebraic_sphere_duality.ThickClosure
import Submission.Obl.hs304_semialgebraic_sphere_duality.Orientation
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance sourceReductionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance sourceReductionTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance sourceReductionSemiRetracts (d : ℕ) :
    (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

local instance sourceReductionSemiGenerators (d : ℕ) : (semialgebraicGenerators d).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance sourceReductionSemiNonempty (d : ℕ) : (semialgebraicObjects d).Nonempty := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- Reduce the actual frozen statement to duals of constant objects on its
literal compact sources, pushed by the supplied proper-duality comparison. -/
theorem semialgebraicDuality_of_literal_source_duals {j : ℕ} (T : Geometry j)
    (h : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (hK : K.faces.Finite) (f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top)),
      PolynomialSet (Fin N ⊕ Fin (2 * j + 3 + 1)) (sphereGraph K f) →
      ∀ Q : TestCategory (polyhedronTestSpace N K hK).top,
      Nonempty (Q.obj ≅ realConstantComplex (polyhedronTestSpace N K hK).top) →
      semialgebraicObjects (2 * j + 3)
        (((T.push (polyhedronTestSpace N K hK) (TestSpace.sphere (2 * j + 3)) f).functor.obj
          ((T.duality (polyhedronTestSpace N K hK)).obj Q)).obj)) :
    SemialgebraicDuality T := by
  refine ⟨duality_stable_of_generators T ?_, orientation_semialgebraic T⟩
  intro A hA
  let S := TestSpace.sphere (2 * j + 3)
  let D := T.duality S
  letI := D.additive
  rcases hA with hzero | ⟨N, K, hK, f, hf, ⟨eA⟩⟩
  · have hzA : IsZero A.obj := by rw [hzero]; exact isZero_zero _
    have hz : IsZero A := IsZero.of_full_of_faithful_of_isZero
      (testInclusion S.top) A hzA
    exact (semialgebraicObjects (2 * j + 3)).prop_of_isZero
      ((testInclusion S.top).map_isZero (D.functor.map_isZero hz.op))
  · let X := polyhedronTestSpace N K hK
    have eId : realConstantComplex X.top ≅
        (derivedPush (TopCat.ofHom (ContinuousMap.id X.top))).obj
          (realConstantComplex X.top) :=
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardIdIso (R := ℝ) (X := X.top)).symm.app _
    have hQ : testObjects X.top (realConstantComplex X.top) :=
      (generators X.top).le_triangEnvelope _ (Or.inr
        ⟨N, K, hK, ContinuousMap.id X.top,
          ⟨eId⟩⟩)
    let Q : TestCategory X.top := ⟨realConstantComplex X.top, hQ⟩
    let F := T.push X S f
    let e : A ≅ F.functor.obj Q :=
      (testInclusion S.top).preimageIso (eA ≪≫ ((T.underlyingPush X S f).app Q).symm)
    have he : (D.obj A).obj ≅ (F.functor.obj ((T.duality X).obj Q)).obj :=
      (testInclusion S.top).mapIso
        ((D.functor.mapIso e.op).symm ≪≫ (F.compare Q).symm)
    exact (semialgebraicObjects (2 * j + 3)).prop_of_iso he.symm
      (h N K hK f hf Q ⟨Iso.refl _⟩)

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
