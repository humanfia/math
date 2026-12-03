-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/ExactFunctor.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.FunctorDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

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

/-- Reflect the shift structure from a composite through a fully faithful functor. -/
abbrev reflectedShift (J : ExactDualityFunctor E H) (hJ : J.functor.FullyFaithful)
    (F : C ⥤ B) (G : ExactDualityFunctor D H) (a : F ⋙ J.functor ≅ G.functor) :
    F.CommShift ℤ := by
  letI := hJ.full
  letI := hJ.faithful
  letI := J.commShift
  letI := G.commShift
  exact Functor.CommShift.ofComp a ℤ

/-- Exact duality functors reflect through fully faithful exact duality functors. -/
def reflectExact (J : ExactDualityFunctor E H) (hJ : J.functor.FullyFaithful)
    (F : C ⥤ B) (G : ExactDualityFunctor D H) (a : F ⋙ J.functor ≅ G.functor) :
    ExactDualityFunctor D E where
  toDualityFunctor := reflectDualityFunctor J.toDualityFunctor hJ F G.toDualityFunctor a
  additive := by
    letI := hJ.faithful
    letI := J.additive
    letI := G.additive
    letI : (F ⋙ J.functor).Additive := Functor.additive_of_iso a.symm
    exact Functor.additive_of_comp_faithful F J.functor
  commShift := reflectedShift J hJ F G a
  distinguished := by
    letI := hJ.full
    letI := hJ.faithful
    letI := J.commShift
    letI := G.commShift
    letI := reflectedShift J hJ F G a
    letI : NatTrans.CommShift a.hom ℤ := Functor.CommShift.ofComp_compatibility a ℤ
    letI : J.functor.IsTriangulated := ⟨J.distinguished⟩
    letI : G.functor.IsTriangulated := ⟨G.distinguished⟩
    letI : F.IsTriangulated := (Functor.isTriangulated_iff_comp_right a).mpr inferInstance
    exact F.map_distinguished
  comparisonShift := by
    letI := hJ.full
    letI := hJ.faithful
    letI := D.commShift
    letI := E.commShift
    letI := H.commShift
    letI := J.commShift
    letI := G.commShift
    letI := reflectedShift J hJ F G a
    letI : NatTrans.CommShift a.hom ℤ := Functor.CommShift.ofComp_compatibility a ℤ
    letI := J.comparisonShift
    letI := G.comparisonShift
    letI := oppositeCompositionShift F J.functor
    let c := Functor.associator D.functor F J.functor ≪≫
      isoWhiskerLeft D.functor a ≪≫ G.comparison ≪≫
      isoWhiskerRight (NatIso.op a) H.functor ≪≫
      isoWhiskerRight (Functor.opComp F J.functor) H.functor ≪≫
      Functor.associator F.op J.functor.op H.functor ≪≫
      isoWhiskerLeft F.op J.comparison.symm ≪≫
      (Functor.associator F.op E.functor J.functor).symm
    have hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
    refine NatTrans.CommShift.of_comp_faithful (G := J.functor) (h := ?_)
    have heq : whiskerRight
        (reflectDualityFunctor J.toDualityFunctor hJ F G.toDualityFunctor a).comparison.hom
          J.functor = c.hom := by
      ext X
      simp [reflectDualityFunctor, reflectedComparison, c, DualityFunctor.compare]
    rw [heq]
    exact hc

end
end Submission.Obl.hs304_open_core_image_duality
