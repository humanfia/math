-- Exact-composition helpers from o169/x0622, retained by x0644 in split s073,
-- Submission/Obl/hs304_compact_support_image_duality/ExactFunctor.lean.
import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  {D : Duality C} {E : Duality B} {H : Duality A}

noncomputable section

/-- Opposites of composites have the composite shift compatibility, also for
the negative shift convention on opposite triangulated categories. -/
theorem oppositeCompositionShift (F : C ⥤ B) (G : B ⥤ A)
    [F.CommShift ℤ] [G.CommShift ℤ] :
    NatTrans.CommShift (Functor.opComp F G).hom ℤ := by
  let neg : ℤ →+ ℤ := AddMonoidHom.mk' (fun n : ℤ => -n) (by intros; lia)
  have h : NatTrans.CommShift
      (PullbackShift.natTrans neg (NatTrans.OppositeShift.natIsoComp ℤ F G).hom ≫
        (NatTrans.PullbackShift.natIsoComp neg
          (OppositeShift.functor ℤ F) (OppositeShift.functor ℤ G)).hom) ℤ := by
    infer_instance
  have heq : PullbackShift.natTrans neg (NatTrans.OppositeShift.natIsoComp ℤ F G).hom ≫
      (NatTrans.PullbackShift.natIsoComp neg
        (OppositeShift.functor ℤ F) (OppositeShift.functor ℤ G)).hom =
          (Functor.opComp F G).hom := by
    ext X
    dsimp [PullbackShift.natTrans, NatTrans.OppositeShift.natIsoComp,
      NatTrans.PullbackShift.natIsoComp, Functor.opComp]
    simp
    rfl
  rw [heq] at h
  exact h

/-- Composition retains the given exact and shift-compatible duality comparisons. -/
def composeExact (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H) :
    ExactDualityFunctor D H where
  toDualityFunctor := F.toDualityFunctor.comp G.toDualityFunctor
  additive := by
    letI := F.additive
    letI := G.additive
    change (F.functor ⋙ G.functor).Additive
    infer_instance
  commShift := by
    letI := F.commShift
    letI := G.commShift
    exact Functor.CommShift.comp F.functor G.functor
  distinguished := by
    letI := F.commShift
    letI := G.commShift
    letI : F.functor.IsTriangulated := ⟨F.distinguished⟩
    letI : G.functor.IsTriangulated := ⟨G.distinguished⟩
    exact (F.functor ⋙ G.functor).map_distinguished
  comparisonShift := by
    letI := D.commShift
    letI := E.commShift
    letI := H.commShift
    letI := F.commShift
    letI := G.commShift
    letI := F.comparisonShift
    letI := G.comparisonShift
    letI := oppositeCompositionShift F.functor G.functor
    let c := (Functor.associator D.functor F.functor G.functor).symm ≪≫
      isoWhiskerRight F.comparison G.functor ≪≫
      Functor.associator F.functor.op E.functor G.functor ≪≫
      isoWhiskerLeft F.functor.op G.comparison ≪≫
      (Functor.associator F.functor.op G.functor.op H.functor).symm ≪≫
      isoWhiskerRight (Functor.opComp F.functor G.functor).symm H.functor
    have hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
    have heq : (F.toDualityFunctor.comp G.toDualityFunctor).comparison.hom = c.hom := by
      ext X
      simp [c, DualityFunctor.comp, DualityFunctor.compare]
    rw [heq]
    exact hc

end
end Submission.Obl.hs304_compactification_image_descent
