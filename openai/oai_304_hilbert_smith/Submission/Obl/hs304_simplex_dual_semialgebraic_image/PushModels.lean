-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/PushModels.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.Orientation
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.BallSimplexModel
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped Submission.Lib.HS304DerivedSheaves ZeroObject

noncomputable section

local instance pushModelsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pushModelsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pushModelsSemiRetracts (d : ℕ) : (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance pushModelsSemiNonempty (d : ℕ) : (semialgebraicGenerators d).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance pushModelsSemiTriangulated (d : ℕ) : (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- A specified homeomorphic source model turns an actual constant direct
image into one of the literal semialgebraic generators. -/
lemma semialgebraic_push_constant_of_model {j d : ℕ} (T : Geometry j)
    (X : TestSpace) (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) (e : ↥K.space ≃ₜ X.top)
    (g : C(X.top, (TestSpace.sphere d).top))
    (hg : PolynomialSet (Fin N ⊕ Fin (d + 1))
      (sphereGraph K (g.comp (e : C(↥K.space, X.top))))) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom g)).obj (realConstantComplex X.top)) := by
  haveI : IsIso (canonicalConstantPush (TopCat.ofHom (e : C(↥K.space, X.top)))) :=
    T.localTheory.homeoConstantIso (polyhedronTestSpace N K hK) X e
  apply (semialgebraicGenerators d).le_triangEnvelope
  refine Or.inr ⟨N, K, hK, g.comp (e : C(↥K.space, X.top)), hg, ⟨?_⟩⟩
  exact (derivedPush (TopCat.ofHom g)).mapIso
      (asIso (canonicalConstantPush (TopCat.ofHom (e : C(↥K.space, X.top))))) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
      (R := ℝ) (TopCat.ofHom (e : C(↥K.space, X.top))) (TopCat.ofHom g)).symm.app _

/-- The closed boundary subtype is itself an actual Euclidean test space. -/
def ballBoundaryTestSpace (n : ℕ) : TestSpace where
  top := TopCat.of ↥(ballBoundarySet n)
  euclidean := ⟨n, Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Metric.isClosed_sphere.isLocallyClosed, ⟨(sphereBallBoundaryHomeomorph n).symm⟩⟩

def ballBoundaryInclusion (n : ℕ) :
    C((ballBoundaryTestSpace n).top, (TestSpace.closedBall n).top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The actual boundary constant direct image used by the relative ball
normal form. -/
def ballBoundaryComplex (n : ℕ) : Ambient (TestSpace.closedBall n).top :=
  (derivedPush (TopCat.ofHom (ballBoundaryInclusion n))).obj
    (realConstantComplex (ballBoundaryTestSpace n).top)

/-- The two normal-form objects generate a fixed thick subcategory of the
actual ball ambient category. -/
def ballEnvelope (n : ℕ) : ObjectProperty (Ambient (TestSpace.closedBall n).top) :=
  (ObjectProperty.singleton (realConstantComplex (TestSpace.closedBall n).top) ⊔
    ObjectProperty.singleton (ballBoundaryComplex n)).triangEnvelope

/-- A ball dual in the relative two-object envelope has semialgebraic direct
image whenever both its full model and boundary model have polynomial graphs. -/
theorem ball_dual_push_of_models {j : ℕ} (T : Geometry j) (n : ℕ)
    (hball : ballEnvelope n ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj)
    (g : C((TestSpace.closedBall n).top, (TestSpace.sphere (2 * j + 3)).top))
    (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (e : ↥K.space ≃ₜ (TestSpace.closedBall n).top)
    (hg : PolynomialSet (Fin N ⊕ Fin (2 * j + 3 + 1))
      (sphereGraph K (g.comp (e : C(↥K.space, (TestSpace.closedBall n).top)))))
    (M : ℕ) (L : _root_.Geometry.SimplicialComplex ℝ (Fin M → ℝ)) (hL : L.faces.Finite)
    (eL : ↥L.space ≃ₜ (ballBoundaryTestSpace n).top)
    (hgL : PolynomialSet (Fin M ⊕ Fin (2 * j + 3 + 1))
      (sphereGraph L ((g.comp (ballBoundaryInclusion n)).comp
        (eL : C(↥L.space, (ballBoundaryTestSpace n).top))))) :
    semialgebraicObjects (2 * j + 3) ((derivedPush (TopCat.ofHom g)).obj
      ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj) := by
  let F := derivedPush (TopCat.ofHom g)
  let P := (semialgebraicObjects (2 * j + 3)).inverseImage F
  letI : F.CommShift ℤ := by dsimp [F, derivedPush]; infer_instance
  letI : F.IsTriangulated := by dsimp [F, derivedPush]; infer_instance
  letI : P.IsTriangulated := by dsimp [P]; infer_instance
  letI : P.IsStableUnderRetracts :=
    ⟨fun r h => (semialgebraicObjects (2 * j + 3)).prop_of_retract (r.map F) h⟩
  have hP : ballEnvelope n ≤ P := by
    dsimp only [ballEnvelope]
    refine (ObjectProperty.triangEnvelope_le_iff
      (ObjectProperty.singleton (realConstantComplex (TestSpace.closedBall n).top) ⊔
        ObjectProperty.singleton (ballBoundaryComplex n)) (Q := P)).mpr ?_
    intro A hA
    rcases hA with hA | hA
    · have hA := (ObjectProperty.singleton_iff _ _).mp hA
      subst A
      exact semialgebraic_push_constant_of_model T (TestSpace.closedBall n) N K hK e g hg
    · have hA := (ObjectProperty.singleton_iff _ _).mp hA
      subst A
      change semialgebraicObjects (2 * j + 3) (F.obj (ballBoundaryComplex n))
      have hh := semialgebraic_push_constant_of_model T (ballBoundaryTestSpace n) M L hL eL
        (g.comp (ballBoundaryInclusion n)) hgL
      exact (semialgebraicObjects (2 * j + 3)).prop_of_iso
        ((Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ)
          (TopCat.ofHom (ballBoundaryInclusion n)) (TopCat.ofHom g)).app _) hh
  exact hP _ hball

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
