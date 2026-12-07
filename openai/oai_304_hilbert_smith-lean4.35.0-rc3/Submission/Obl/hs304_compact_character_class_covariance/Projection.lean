import Submission.Lib.HS304CharacterGeometry

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance projectionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance projectionTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Every specified projection is the literal localization as an underlying functor. -/
theorem projection_isLocalization {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U : Opens X.top) (Q : LocalizedTheory T X U) :
    letI := Q.supportTriangulated
    Q.projection.functor.IsLocalization (supportIn T X U).trW := by
  letI := Q.supportTriangulated
  rw [Q.projection_eq]
  infer_instance

/-- Objects of the literal localization are actual images of core objects. -/
theorem projection_obj_surjective {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U : Opens X.top) (Q : LocalizedTheory T X U) :
    letI := Q.supportTriangulated
    Function.Surjective Q.projection.functor.obj := by
  letI := Q.supportTriangulated
  rw [Q.projection_eq]
  intro A
  obtain ⟨⟨A⟩⟩ := A
  exact ⟨A, rfl⟩

end
end Submission.Obl.hs304_compact_character_class_covariance
