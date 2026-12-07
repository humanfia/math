import Submission.Obl.hs304_concrete_character_measures.FormClassMap
import Submission.Lib.HS304CharacterGeometry.Model

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits Submission.Lib
open HS304SheafWitt

noncomputable section

local instance spherePlaneDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance spherePlaneTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {j : ℕ} (T : Geometry j)

local instance spherePlaneDualityAdditive :
    (ConcreteBridge.forget (T.duality (TestSpace.sphere (2 * j + 3)))).functor.Additive :=
  (T.duality (TestSpace.sphere (2 * j + 3))).additive

/-- The actual orthogonal double of the supplied orientation form. -/
abbrev spherePlane : (T.duality (TestSpace.sphere (2 * j + 3))).Form :=
  HS304CharacterGeometry.spherePlane T

theorem spherePlane_class :
    wittClass (T.duality (TestSpace.sphere (2 * j + 3))) (spherePlane T) =
      2 • sphereUnit T := by
  have h := ConcreteBridge.class_orthogonal (T.duality (TestSpace.sphere (2 * j + 3)))
    T.orientation T.orientation (spherePlane T)
    (HS304WittBridge.Witt.SharedBridge.sharedForm_isOrthogonal _
      (ConcreteBridge.abstractForm _ T.orientation) (ConcreteBridge.abstractForm _ T.orientation))
  exact h.trans (two_nsmul (sphereUnit T)).symm

/-- The two real coefficient lines give two times the collapsed degree;
the projector-class construction supplies the second factor of two. -/
theorem spherePlane_push_coefficient (ρ : sphereGroup T →+ ℚ)
    (hρ : IsSphereCoefficient T ρ)
    (f : C((TestSpace.sphere (2 * j + 3)).top, (TestSpace.sphere (2 * j + 3)).top)) :
    ρ (spherePush T f
      (wittClass (T.duality (TestSpace.sphere (2 * j + 3))) (spherePlane T))) =
      2 * (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f : ℚ) := by
  rw [hρ.2.2, spherePlane_class, map_nsmul, hρ.1]
  simp only [nsmul_eq_mul, mul_one]
  ring

end

end Submission.Obl.hs304_concrete_character_measures
