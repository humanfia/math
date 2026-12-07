import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304TestTopology.BallPolyhedron

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance modelsDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- A literal constant complex on a finite-polyhedron model is a test generator. -/
theorem constant_is_generator_of_polyhedron (X : TopCat.{0})
    (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) (e : ↥K.space ≃ₜ X) :
    generators X (realConstantComplex X) := by
  letI : IsIso (canonicalConstantPush (TopCat.ofHom (e : C(↥K.space, X)))) :=
    Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso
      (TopCat.isoOfHomeo (X := TopCat.of ↥K.space) (Y := X) e)
  exact Or.inr ⟨N, K, hK, (e : C(↥K.space, X)),
    ⟨asIso (canonicalConstantPush (TopCat.ofHom (e : C(↥K.space, X))))⟩⟩

/-- Closed balls of all dimensions, including zero, have literal constant test objects. -/
theorem ball_constant_is_test (n : ℕ) :
    testObjects (TestSpace.closedBall n).top
      (realConstantComplex (TestSpace.closedBall n).top) := by
  obtain ⟨N, K, hK, ⟨e⟩⟩ :=
    Submission.Lib.HS304TestTopology.exists_finiteSimplex_model_closedBall
      (EuclideanSpace ℝ (Fin n)) 1 (by norm_num)
  exact (generators _).le_triangEnvelope _
    (constant_is_generator_of_polyhedron _ N K hK e)

/-- The specified point and the zero-dimensional closed ball are homeomorphic. -/
def zeroBallPointHomeomorph :
    (TestSpace.closedBall 0).top ≃ₜ TestSpace.point.top where
  toFun _ := ⟨0, rfl⟩
  invFun _ := ⟨0, by simp⟩
  left_inv x := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  right_inv x := by
    apply Subtype.ext
    exact (Set.mem_singleton_iff.mp x.property).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The literal point constant is a test object. -/
theorem point_constant_is_test :
    testObjects TestSpace.point.top (realConstantComplex TestSpace.point.top) := by
  obtain ⟨N, K, hK, ⟨e⟩⟩ :=
    Submission.Lib.HS304TestTopology.exists_finiteSimplex_model_closedBall
      (EuclideanSpace ℝ (Fin 0)) 1 (by norm_num)
  exact (generators _).le_triangEnvelope _
    (constant_is_generator_of_polyhedron _ N K hK
      (e.trans zeroBallPointHomeomorph))

/-- A point test object whose underlying ambient object is literally constant. -/
def pointConstant : TestCategory TestSpace.point.top :=
  ⟨realConstantComplex TestSpace.point.top, point_constant_is_test⟩

/-- Ball test objects whose underlying ambient objects are literally constant. -/
def ballConstant (n : ℕ) : TestCategory (TestSpace.closedBall n).top :=
  ⟨realConstantComplex (TestSpace.closedBall n).top, ball_constant_is_test n⟩

def pointConstantIso :
    (testInclusion TestSpace.point.top).obj pointConstant ≅
      realConstantComplex TestSpace.point.top := Iso.refl _

def ballConstantIso (n : ℕ) :
    (testInclusion (TestSpace.closedBall n).top).obj (ballConstant n) ≅
      realConstantComplex (TestSpace.closedBall n).top := Iso.refl _

end

end Submission.Obl.hs304_local_point_ball_models
