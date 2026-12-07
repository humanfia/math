import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace Submission.Obl.hs304_semialgebraic_unit_push

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance (d : ℕ) : (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- The given orientation and direct-image comparisons identify the actual
underlying pushed form with the direct image of the constant complex. -/
def push_orientation_obj_iso {j : ℕ}
    [hS : (testObjects (TestSpace.sphere (2 * j + 3)).top).IsTriangulated]
    (T : Geometry j)
    (g : C((TestSpace.sphere (2 * j + 3)).top,
      (TestSpace.sphere (2 * j + 3)).top)) :
    ((T.push _ _ g).mapForm T.orientation).obj.obj ≅
      (derivedPush (TopCat.ofHom g)).obj
        (realConstantComplex (TestSpace.sphere (2 * j + 3)).top) :=
  (T.underlyingPush _ _ g).app T.orientation.obj ≪≫
    (derivedPush (TopCat.ofHom g)).mapIso T.orientationIso

/-- Membership can be established on the literal direct image of constants. -/
theorem unit_push_of_constant_push {j : ℕ}
    [hS : (testObjects (TestSpace.sphere (2 * j + 3)).top).IsTriangulated]
    (T : Geometry j)
    (g : C((TestSpace.sphere (2 * j + 3)).top,
      (TestSpace.sphere (2 * j + 3)).top))
    (h : semialgebraicObjects (2 * j + 3)
      ((derivedPush (TopCat.ofHom g)).obj
        (realConstantComplex (TestSpace.sphere (2 * j + 3)).top))) :
    IsSemialgebraicObject T ((T.push _ _ g).mapForm T.orientation).obj := by
  exact (semialgebraicObjects (2 * j + 3)).prop_of_iso
    (push_orientation_obj_iso T g).symm h

/-- A finite polyhedral parameterization with a polynomial composite graph
puts the direct image of the sphere constant complex among the generators. -/
theorem constant_push_of_polyhedral_model {d N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : Set.Finite K.faces)
    (e : ↥K.space ≃ₜ (TestSpace.sphere d).top)
    (g : C((TestSpace.sphere d).top, (TestSpace.sphere d).top))
    (hgraph : PolynomialSet (Fin N ⊕ Fin (d + 1))
      (sphereGraph K (g.comp (e : C(↥K.space, (TestSpace.sphere d).top))))) :
    semialgebraicObjects d
      ((derivedPush (TopCat.ofHom g)).obj
        (realConstantComplex (TestSpace.sphere d).top)) := by
  apply (semialgebraicGenerators d).le_triangEnvelope
  refine Or.inr ⟨N, K, hK, g.comp e, hgraph, ⟨?_⟩⟩
  let E : TopCat.of ↥K.space ≅ (TestSpace.sphere d).top := TopCat.isoOfHomeo e
  letI :=
    Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso
      E
  exact (derivedPush (TopCat.ofHom g)).mapIso (asIso (canonicalConstantPush E.hom)) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
      (R := ℝ) E.hom (TopCat.ofHom g)).symm.app _

/-- Categorical reduction of the obligation to a finite semialgebraic sphere
parameterization. -/
theorem unit_push_of_polyhedral_model {j N : ℕ}
    [hS : (testObjects (TestSpace.sphere (2 * j + 3)).top).IsTriangulated]
    (T : Geometry j)
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : Set.Finite K.faces)
    (e : ↥K.space ≃ₜ (TestSpace.sphere (2 * j + 3)).top)
    (g : C((TestSpace.sphere (2 * j + 3)).top,
      (TestSpace.sphere (2 * j + 3)).top))
    (hgraph : PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1))
      (sphereGraph K (g.comp (e : C(↥K.space,
        (TestSpace.sphere (2 * j + 3)).top))))) :
    IsSemialgebraicObject T ((T.push _ _ g).mapForm T.orientation).obj := by
  exact unit_push_of_constant_push T g
    (constant_push_of_polyhedral_model K hK e g hgraph)

end

end Submission.Obl.hs304_semialgebraic_unit_push
