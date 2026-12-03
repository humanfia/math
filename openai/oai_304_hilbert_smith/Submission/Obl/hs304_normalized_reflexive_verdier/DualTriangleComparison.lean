import Submission.Lib.HS304SheafWitt.Forms
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_normalized_reflexive_verdier

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {D : Duality C} {E : Duality B} (F : ExactDualityFunctor D E)

local instance : D.functor.CommShift ℤ := D.commShift
local instance : E.functor.CommShift ℤ := E.commShift
local instance : F.functor.CommShift ℤ := F.commShift
local instance : D.functor.Additive := D.additive
local instance : E.functor.Additive := E.additive
local instance : F.functor.Additive := F.additive
local instance : NatTrans.CommShift F.comparison.hom ℤ := F.comparisonShift

/-- Shift compatibility of a duality comparison includes the connecting map
of every triangle. The first two components are its original comparison. -/
def dualTriangleComparison (T : Triangle C) :
    F.functor.mapTriangle.obj (D.dualTriangle T) ≅
      E.dualTriangle (F.functor.mapTriangle.obj T) :=
  ((Functor.mapTriangleCompIso D.functor F.functor).app
    ((triangleOpEquivalence C).functor.obj (op T))).symm ≪≫
  (Functor.mapTriangleIso F.comparison).app
    ((triangleOpEquivalence C).functor.obj (op T)) ≪≫
  (Functor.mapTriangleCompIso F.functor.op E.functor).app
    ((triangleOpEquivalence C).functor.obj (op T)) ≪≫
  E.functor.mapTriangle.mapIso
    (F.functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp T).symm

@[simp] theorem dualTriangleComparison_hom₁ (T : Triangle C) :
    (dualTriangleComparison F T).hom.hom₁ = (F.compare T.obj₃).hom := by
  dsimp [dualTriangleComparison, Functor.mapTriangleCompIso, Functor.mapTriangleIso,
    Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp, Functor.mapTriangle]
  simp
  exact Category.id_comp _

@[simp] theorem dualTriangleComparison_hom₂ (T : Triangle C) :
    (dualTriangleComparison F T).hom.hom₂ = (F.compare T.obj₂).hom := by
  dsimp [dualTriangleComparison, Functor.mapTriangleCompIso, Functor.mapTriangleIso,
    Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp, Functor.mapTriangle]
  simp
  exact Category.id_comp _

@[simp] theorem dualTriangleComparison_hom₃ (T : Triangle C) :
    (dualTriangleComparison F T).hom.hom₃ = (F.compare T.obj₁).hom := by
  dsimp [dualTriangleComparison, Functor.mapTriangleCompIso, Functor.mapTriangleIso,
    Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp, Functor.mapTriangle]
  simp
  exact Category.id_comp _

/-- The connecting-square identity follows from the chosen shift comparison. -/
theorem dualTriangleComparison_connecting (T : Triangle C) :
    (F.functor.mapTriangle.obj (D.dualTriangle T)).mor₃ ≫
        (shiftFunctor B (1 : ℤ)).map (F.compare T.obj₃).hom =
      (F.compare T.obj₁).hom ≫
        (E.dualTriangle (F.functor.mapTriangle.obj T)).mor₃ := by
  have h := (dualTriangleComparison F T).hom.comm₃
  rw [dualTriangleComparison_hom₁, dualTriangleComparison_hom₃] at h
  exact h

end
end Submission.Obl.hs304_normalized_reflexive_verdier
