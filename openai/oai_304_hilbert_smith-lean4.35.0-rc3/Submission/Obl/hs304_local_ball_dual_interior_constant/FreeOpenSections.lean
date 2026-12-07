import Submission.Obl.hs304_local_ball_dual_interior_constant.BasisDefinitions
import Mathlib.CategoryTheory.Adjunction.Whiskering

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open BasisDefinitions

noncomputable section

local instance freeOpenSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

/-- Free modules on an open representable, followed by sheafification,
represent the actual sections on that open. -/
def freeOpenHomEquiv (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) :
    ((freeOpenSheaf X).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).homEquiv
    (yoneda.obj U ⋙ ModuleCat.free ℝ) F).trans
    ((((ModuleCat.adj ℝ).whiskerRight (Opens X)ᵒᵖ).homEquiv
      (yoneda.obj U) F.obj).trans yonedaEquiv)

theorem freeOpenHomEquiv_apply (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X)
    (a : (freeOpenSheaf X).obj U ⟶ F) :
    freeOpenHomEquiv X U F a =
      (((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).unit.app
        (yoneda.obj U ⋙ ModuleCat.free ℝ)).app (op U) ≫ a.hom.app (op U))
        (ModuleCat.freeMk (𝟙 U)) := rfl

/-- The representing correspondence preserves the actual real module structure. -/
def freeOpenHomLinearEquiv (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) :
    ((freeOpenSheaf X).obj U ⟶ F) ≃ₗ[ℝ] F.obj.obj (op U) where
  toEquiv := freeOpenHomEquiv X U F
  map_add' a b := by
    change freeOpenHomEquiv X U F (a + b) =
      freeOpenHomEquiv X U F a + freeOpenHomEquiv X U F b
    rw [freeOpenHomEquiv_apply, freeOpenHomEquiv_apply, freeOpenHomEquiv_apply]
    rfl
  map_smul' r a := by
    change freeOpenHomEquiv X U F (r • a) = r • freeOpenHomEquiv X U F a
    rw [freeOpenHomEquiv_apply, freeOpenHomEquiv_apply]
    rfl

/-- Changing the open in the representable corresponds to restriction of sections. -/
theorem freeOpenHomLinearEquiv_naturality (X : TopCat.{0})
    (U V : Opens X) (a : U ⟶ V) (F : RealSheaf X)
    (b : (freeOpenSheaf X).obj V ⟶ F) :
    freeOpenHomLinearEquiv X U F ((freeOpenSheaf X).map a ≫ b) =
      F.obj.map a.op (freeOpenHomLinearEquiv X V F b) := by
  change freeOpenHomEquiv X U F ((freeOpenSheaf X).map a ≫ b) =
    F.obj.map a.op (freeOpenHomEquiv X V F b)
  unfold freeOpenHomEquiv
  simp only [Equiv.trans_apply]
  erw [Adjunction.homEquiv_naturality_left]
  erw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ a).symm

end
end Submission.Obl.hs304_local_ball_dual_interior_constant
