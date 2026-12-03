import Mathlib.CategoryTheory.Adjunction.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
  {B : Type u₃} [Category.{v₃} B]

/-- The adjoint of a natural projected trace. This is the precise comparison
from the actual relative interval to any chosen projection right adjoint. -/
def relativeTraceComparison {P : C ⥤ B} {R : B ⥤ C} (a : P ⊣ R)
    (F : D ⥤ C) (U : D ⥤ B) (τ : F ⋙ P ⟶ U) : F ⟶ U ⋙ R where
  app A := a.homEquiv (F.obj A) (U.obj A) (τ.app A)
  naturality A B f := by
    change F.map f ≫ a.homEquiv (F.obj B) (U.obj B) (τ.app B) =
      a.homEquiv (F.obj A) (U.obj A) (τ.app A) ≫ R.map (U.map f)
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
    exact congrArg (a.homEquiv _ _) (τ.naturality f)

theorem relativeTraceComparison_counit {P : C ⥤ B} {R : B ⥤ C} (a : P ⊣ R)
    (F : D ⥤ C) (U : D ⥤ B) (τ : F ⋙ P ⟶ U) (A : D) :
    P.map ((relativeTraceComparison a F U τ).app A) ≫ a.counit.app (U.obj A) = τ.app A :=
  (a.homEquiv_counit (g := a.homEquiv (F.obj A) (U.obj A) (τ.app A))).symm.trans
    (Equiv.symm_apply_apply _ _)

end Submission.Obl.hs304_compact_cylinder_neutral
