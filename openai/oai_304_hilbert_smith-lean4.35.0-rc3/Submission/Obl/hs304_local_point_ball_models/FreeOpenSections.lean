import Submission.Obl.hs304_local_point_ball_models.LinearAdjunction
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Yoneda

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- The canonical coefficient-free presheaf on an open set. -/
def freeOpenPresheafFunctor (X : TopCat.{0}) :
    Opens X ⥤ (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free ℝ)

/-- The canonical sheafification of the free presheaf on an open set. -/
def freeOpenSheafFunctor (X : TopCat.{0}) : Opens X ⥤ RealSheaf X :=
  freeOpenPresheafFunctor X ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)

/-- Linear Yoneda for the coefficient-free presheaf on an open set. -/
def freeOpenPresheafSectionsLinearEquiv (X : TopCat.{0}) (U : Opens X)
    (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ) :
    ((freeOpenPresheafFunctor X).obj U ⟶ F) ≃ₗ[ℝ] F.obj (op U) where
  toEquiv := (((ModuleCat.adj ℝ).whiskerRight (Opens X)ᵒᵖ).homEquiv
    (yoneda.obj U) F).trans yonedaEquiv
  map_add' f g := by
    change (f.app (op U) + g.app (op U)) (ModuleCat.freeMk (𝟙 U)) = _
    rfl
  map_smul' r f := by
    change (r • f.app (op U)) (ModuleCat.freeMk (𝟙 U)) = _
    rfl

theorem freeOpenPresheafSectionsLinearEquiv_apply (X : TopCat.{0}) (U : Opens X)
    (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ)
    (f : (freeOpenPresheafFunctor X).obj U ⟶ F) :
    freeOpenPresheafSectionsLinearEquiv X U F f =
      f.app (op U) (ModuleCat.freeMk (𝟙 U)) := rfl

theorem freeOpenPresheafSectionsLinearEquiv_naturality (X : TopCat.{0})
    {U V : Opens X} (a : U ⟶ V) (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ)
    (f : (freeOpenPresheafFunctor X).obj V ⟶ F) :
    freeOpenPresheafSectionsLinearEquiv X U F ((freeOpenPresheafFunctor X).map a ≫ f) =
      F.map a.op (freeOpenPresheafSectionsLinearEquiv X V F f) := by
  have hn := ConcreteCategory.congr_hom (f.naturality a.op) (ModuleCat.freeMk (𝟙 V))
  change f.app (op U)
      (((ModuleCat.free ℝ).map ((yoneda.map a).app (op U))) (ModuleCat.freeMk (𝟙 U))) =
    F.map a.op (f.app (op V) (ModuleCat.freeMk (𝟙 V)))
  simpa [freeOpenPresheafFunctor] using hn

/-- Sheafification turns the canonical free open object into the section functor. -/
def freeOpenSheafSectionsLinearEquiv (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) :
    ((freeOpenSheafFunctor X).obj U ⟶ F) ≃ₗ[ℝ] F.obj.obj (op U) :=
  (linearAdjunctionHomEquivOfRight ℝ
    (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ))
    ((freeOpenPresheafFunctor X).obj U) F).trans
      (freeOpenPresheafSectionsLinearEquiv X U F.obj)

theorem freeOpenSheafSectionsLinearEquiv_naturality (X : TopCat.{0})
    {U V : Opens X} (a : U ⟶ V) (F : RealSheaf X)
    (f : (freeOpenSheafFunctor X).obj V ⟶ F) :
    freeOpenSheafSectionsLinearEquiv X U F ((freeOpenSheafFunctor X).map a ≫ f) =
      F.obj.map a.op (freeOpenSheafSectionsLinearEquiv X V F f) := by
  change freeOpenPresheafSectionsLinearEquiv X U F.obj
      ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).homEquiv
        _ F ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
          ((freeOpenPresheafFunctor X).map a) ≫ f)) =
    F.obj.map a.op (freeOpenPresheafSectionsLinearEquiv X V F.obj
      ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).homEquiv
        _ F f))
  rw [Adjunction.homEquiv_naturality_left]
  exact freeOpenPresheafSectionsLinearEquiv_naturality X a F.obj _

end

end Submission.Obl.hs304_local_point_ball_models
