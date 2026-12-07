-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/Orientation.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.SphereModel
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance orientationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance orientationTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- A finite geometric source has the locally closed Euclidean model required
by the specified geometry. Its topological space is literally the source. -/
def polyhedronTestSpace (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite) :
    TestSpace where
  top := TopCat.of ↥K.space
  euclidean := by
    let e := (EuclideanSpace.equiv (Fin N) ℝ).symm
    refine ⟨N, e '' K.space, ?_, ⟨e.toHomeomorph.image K.space⟩⟩
    exact ((Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK).image
      e.continuous).isClosed.isLocallyClosed

/-- The specified actual orientation is itself a semialgebraic generator. -/
theorem orientation_generator {j : ℕ} (T : Geometry j) :
    semialgebraicGenerators (2 * j + 3) T.orientation.obj.obj := by
  obtain ⟨N, K, hK, h, hh⟩ := sphere_semialgebraic_model (2 * j + 3)
  let f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top) := (h : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top))
  haveI : IsIso (canonicalConstantPush (TopCat.ofHom f)) :=
    T.localTheory.homeoConstantIso (polyhedronTestSpace N K hK)
      (TestSpace.sphere (2 * j + 3)) h
  exact Or.inr ⟨N, K, hK, f, hh,
    ⟨T.orientationIso ≪≫ asIso (canonicalConstantPush (TopCat.ofHom f))⟩⟩

theorem orientation_semialgebraic {j : ℕ} (T : Geometry j) :
    IsSemialgebraicObject T T.orientation.obj :=
  (semialgebraicGenerators (2 * j + 3)).le_triangEnvelope _ (orientation_generator T)

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
