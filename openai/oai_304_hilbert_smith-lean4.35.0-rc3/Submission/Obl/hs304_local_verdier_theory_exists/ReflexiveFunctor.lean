import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveClosure
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-! Proper and open comparison data restrict to the actual reflexive objects. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor
open CategoryTheory.Pretriangulated.Opposite

noncomputable section

universe v u v' u'

variable {C : Type u} [Category.{v} C] {B : Type u'} [Category.{v'} B]

/-- Intertwining coherent evaluations makes sense before they are invertible. -/
structure BidualityFunctor
    (D : Submission.Lib.HS304CategoricalForms.Biduality C)
    (E : Submission.Lib.HS304CategoricalForms.Biduality B) where
  functor : C ⥤ B
  comparison : D.functor ⋙ functor ≅ functor.op ⋙ E.functor
  coherent : ∀ X : C,
    functor.map (D.evaluation.app X) ≫ (comparison.app (op (D.obj X))).hom =
      E.evaluation.app (functor.obj X) ≫ E.map (comparison.app (op X)).hom

namespace BidualityFunctor

variable {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B} (F : BidualityFunctor D E)

/-- Invertibility transfers through the specified comparison and its evaluation square. -/
theorem preserves_reflexive (X : C) (hX : D.reflexive X) :
    E.reflexive (F.functor.obj X) := by
  haveI : IsIso (D.evaluation.app X) := hX
  have h : IsIso (E.evaluation.app (F.functor.obj X) ≫
      E.map (F.comparison.app (op X)).hom) := by
    rw [← F.coherent X]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp h

/-- Restrict the same underlying ambient functor, without choosing new objects. -/
def onReflexive : D.reflexive.FullSubcategory ⥤ E.reflexive.FullSubcategory :=
  E.reflexive.lift (D.reflexive.ι ⋙ F.functor)
    (fun X => F.preserves_reflexive X.obj X.property)

/-- The underlying ambient comparison is the identity on actual objects and maps. -/
def onReflexiveUnderlying :
    F.onReflexive ⋙ E.reflexive.ι ≅ D.reflexive.ι ⋙ F.functor := Iso.refl _

/-- Restrict the given duality comparison component by component. -/
def onReflexiveComparison :
    D.reflexiveFunctor ⋙ F.onReflexive ≅ F.onReflexive.op ⋙ E.reflexiveFunctor :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk E.reflexive (F.comparison.app (op X.unop.obj))) (by
      intro X Y f
      apply E.reflexive.ι.map_injective
      exact F.comparison.hom.naturality f.unop.hom.op)

section Native

variable [Preadditive C] [HasShift C ℤ] [Preadditive B] [HasShift B ℤ]
  [D.functor.Additive] [D.functor.CommShift ℤ] [D.reflexive.IsStableUnderShift ℤ]
  [E.functor.Additive] [E.functor.CommShift ℤ] [E.reflexive.IsStableUnderShift ℤ]

/-- The inherited comparison preserves the actual inherited invertible evaluation. -/
def native : Submission.Lib.HS304SheafWitt.DualityFunctor
    (reflexiveDuality D) (reflexiveDuality E) where
  functor := F.onReflexive
  comparison := F.onReflexiveComparison
  coherent X := by
    apply E.reflexive.ι.map_injective
    exact F.coherent X.obj

variable [F.functor.Additive] [F.functor.CommShift ℤ]

/-- The restricted functor retains the ambient shifts. -/
@[instance_reducible] def onReflexiveCommShift : F.onReflexive.CommShift ℤ :=
  ObjectProperty.commShiftLift E.reflexive (D.reflexive.ι ⋙ F.functor) _

section Exact

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [D.reflexive.IsTriangulated] [E.reflexive.IsTriangulated]
  [F.functor.IsTriangulated] [NatTrans.CommShift F.comparison.hom ℤ]

/-- Exact ambient comparison data restricts to exact duality-preserving functors. -/
def nativeExact : Submission.Lib.HS304SheafWitt.ExactDualityFunctor
    (reflexiveDuality D) (reflexiveDuality E) where
  toDualityFunctor := F.native
  additive := by
    change (E.reflexive.lift (D.reflexive.ι ⋙ F.functor) _).Additive
    infer_instance
  commShift := F.onReflexiveCommShift
  distinguished := by
    letI := F.onReflexiveCommShift
    haveI : F.onReflexive.IsTriangulated := by
      change (E.reflexive.lift (D.reflexive.ι ⋙ F.functor) _).IsTriangulated
      infer_instance
    exact F.onReflexive.map_distinguished
  comparisonShift := by
    let R := F.native
    letI : R.functor.CommShift ℤ := F.onReflexiveCommShift
    letI : (reflexiveDuality D).functor.CommShift ℤ := (reflexiveDuality D).commShift
    letI : (reflexiveDuality E).functor.CommShift ℤ := (reflexiveDuality E).commShift
    let a : R.functor ⋙ E.reflexive.ι ≅ D.reflexive.ι ⋙ F.functor :=
      F.onReflexiveUnderlying
    let d : (reflexiveDuality D).functor ⋙ D.reflexive.ι ≅
        D.reflexive.ι.op ⋙ D.functor :=
      D.reflexive.liftCompιIso (D.reflexive.ι.op ⋙ D.functor) _
    let e : (reflexiveDuality E).functor ⋙ E.reflexive.ι ≅
        E.reflexive.ι.op ⋙ E.functor :=
      E.reflexive.liftCompιIso (E.reflexive.ι.op ⋙ E.functor) _
    letI : NatTrans.CommShift a.hom ℤ :=
      ObjectProperty.commShift_liftCompιIso_hom E.reflexive (D.reflexive.ι ⋙ F.functor) _
    letI : NatTrans.CommShift d.hom ℤ :=
      ObjectProperty.commShift_liftCompιIso_hom D.reflexive (D.reflexive.ι.op ⋙ D.functor) _
    letI : NatTrans.CommShift e.hom ℤ :=
      ObjectProperty.commShift_liftCompιIso_hom E.reflexive (E.reflexive.ι.op ⋙ E.functor) _
    letI := Submission.Obl.hs304_open_core_image_duality.oppositeCompositionShift
      D.reflexive.ι F.functor
    letI := Submission.Obl.hs304_open_core_image_duality.oppositeCompositionShift
      R.functor E.reflexive.ι
    let c₁ := Functor.associator (reflexiveDuality D).functor R.functor E.reflexive.ι ≪≫
      isoWhiskerLeft _ a ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight d _ ≪≫ Functor.associator _ _ _
    letI : NatTrans.CommShift c₁.hom ℤ := by dsimp [c₁]; infer_instance
    let c₂ := isoWhiskerLeft D.reflexive.ι.op F.comparison
    letI : NatTrans.CommShift c₂.hom ℤ := by dsimp [c₂]; infer_instance
    let c₃ := (Functor.associator D.reflexive.ι.op F.functor.op E.functor).symm ≪≫
      isoWhiskerRight (Functor.opComp D.reflexive.ι F.functor).symm E.functor ≪≫
      isoWhiskerRight (NatIso.op a) E.functor
    letI : NatTrans.CommShift c₃.hom ℤ := by dsimp [c₃]; infer_instance
    let c₄ := isoWhiskerRight (Functor.opComp R.functor E.reflexive.ι) E.functor ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft R.functor.op e.symm ≪≫
      (Functor.associator _ _ _).symm
    letI : NatTrans.CommShift c₄.hom ℤ := by dsimp [c₄]; infer_instance
    let c := c₁ ≪≫ c₂ ≪≫ c₃ ≪≫ c₄
    have hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
    refine NatTrans.CommShift.of_comp_faithful (G := E.reflexive.ι) (h := ?_)
    have heq : Functor.whiskerRight R.comparison.hom E.reflexive.ι = c.hom := by
      ext X
      change F.comparison.hom.app (op X.unop.obj) = c.hom.app X
      dsimp [c, c₁, c₂, c₃, c₄, a, d, e, R, native, onReflexiveComparison,
        onReflexiveUnderlying, ObjectProperty.liftCompιIso]
      erw [F.functor.map_id, E.functor.map_id]
      simp
    rw [heq]
    exact hc

end Exact
end Native
end BidualityFunctor

end

end Submission.Obl.hs304_local_verdier_theory_exists
