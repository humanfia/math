-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/LinearAdjunction.lean. Original source credits are retained below.
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.LinearFunctor

set_option autoImplicit false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory

noncomputable section

variable (R : Type*) [Semiring R]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [F.Linear R]

/-- An adjunction with a linear left adjoint identifies the coefficient Hom modules. -/
def linearAdjunctionHomEquiv (adj : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) :=
  (show (X ⟶ G.obj Y) ≃ₗ[R] (F.obj X ⟶ Y) from
    { toAddEquiv := (adj.homAddEquiv X Y).symm
      map_smul' r f := by
        change (adj.homEquiv X Y).symm (r • f) = r • (adj.homEquiv X Y).symm f
        simp only [Adjunction.homEquiv_counit, Functor.map_smul, Linear.smul_comp] }).symm

omit [F.Additive] [F.Linear R] in
/-- The same linear Hom identification can be obtained from linearity of the right adjoint. -/
def linearAdjunctionHomEquivOfRight [G.Additive] [G.Linear R]
    (adj : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) where
  toEquiv := adj.homEquiv X Y
  map_add' f g := by
    change adj.unit.app X ≫ G.map (f + g) =
      adj.unit.app X ≫ G.map f + adj.unit.app X ≫ G.map g
    rw [Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by
    change adj.unit.app X ≫ G.map (r • f) = r • (adj.unit.app X ≫ G.map f)
    rw [Functor.map_smul, Linear.comp_smul]

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
