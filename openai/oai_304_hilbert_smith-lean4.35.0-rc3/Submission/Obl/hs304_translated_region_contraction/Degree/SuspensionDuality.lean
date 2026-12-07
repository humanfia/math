-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file SuspensionDuality.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
-- Adapted from this LOT tree, o028, session x0121, commit 704f239,
-- Submission/Obl/hs304_fixed_lattice_characters/WittDoubleTranslate.lean.
-- The native comparison-shift proof uses the accepted HS304TranslatedDuality API.
import Submission.Lib.HS304TranslatedDuality
import Submission.Obl.hs304_translated_region_contraction.Degree.ShiftCompatibility
import Submission.Obl.hs304_translated_region_contraction.Degree.ExactComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (D : Duality C) (hD : D.IsExact)

def suspensionTarget : Duality C :=
  neighborDuality (translatedDuality D hD) (translatedDuality_exact D hD)

theorem suspensionTarget_eta (X : C) :
    ((suspensionTarget D hD).eta X).hom =
      (D.eta X).hom ≫ (dualConnectingIso D).hom.app (op (D.obj X)) ≫
        ((dualConnectingIso D).hom.app (op ((D.obj X)⟦(1 : ℤ)⟧)))⟦(1 : ℤ)⟧' := by
  change -(((D.eta X).hom ≫ (dualConnectingIso D).hom.app (op (D.obj X))) ≫
    (dualConnectingIso (translatedDuality D hD)).hom.app (op ((D.obj X)⟦(1 : ℤ)⟧))) = _
  rw [translatedDuality_connecting]
  simp only [Preadditive.comp_neg, neg_neg, Category.assoc]

def suspensionComparison :
    D.functor ⋙ shiftFunctor C (1 : ℤ) ≅
      (shiftFunctor C (1 : ℤ)).op ⋙ (suspensionTarget D hD).functor :=
  NatIso.ofComponents (fun X => (shiftFunctor C (1 : ℤ)).mapIso
    ((dualConnectingIso D).app X)) (by
      intro X Y f
      change (D.map f.unop)⟦(1 : ℤ)⟧' ≫
          ((dualConnectingIso D).hom.app Y)⟦(1 : ℤ)⟧' =
        ((dualConnectingIso D).hom.app X)⟦(1 : ℤ)⟧' ≫
          ((D.map (f.unop⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
      simpa only [Functor.map_comp, Functor.comp_map, Functor.comp_obj, Functor.op_obj,
        Functor.op_map, Duality.obj, Duality.map,
        Quiver.Hom.op_unop, Quiver.Hom.unop_op] using congrArg (shiftFunctor C (1 : ℤ)).map
        ((dualConnectingIso D).hom.naturality f))

def suspensionDualityFunctor : DualityFunctor D (suspensionTarget D hD) where
  functor := shiftFunctor C (1 : ℤ)
  comparison := suspensionComparison D hD
  coherent := by
    intro X
    change ((D.eta X).hom)⟦(1 : ℤ)⟧' ≫
      ((dualConnectingIso D).hom.app (op (D.obj X)))⟦(1 : ℤ)⟧' =
        ((suspensionTarget D hD).eta (X⟦(1 : ℤ)⟧)).hom ≫
          ((D.map (((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
    rw [suspensionTarget_eta]
    have hn : (D.map ((dualConnectingIso D).hom.app (op X)))⟦(1 : ℤ)⟧' ≫
        ((dualConnectingIso D).hom.app (op (D.obj X)))⟦(1 : ℤ)⟧' =
      ((dualConnectingIso D).hom.app (op ((D.obj (X⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧)))⟦(1 : ℤ)⟧' ≫
        ((D.map (((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
      simpa only [Functor.map_comp, Functor.comp_map, Functor.comp_obj, Functor.op_obj,
        Functor.op_map, Duality.obj, Duality.map,
        Quiver.Hom.op_unop, Quiver.Hom.unop_op] using
        congrArg (shiftFunctor C (1 : ℤ)).map
          ((dualConnectingIso D).hom.naturality
            ((dualConnectingIso D).hom.app (op X)).op)
    simp only [Category.assoc]
    rw [← hn]
    simpa only [Category.assoc] using congrArg
      (fun g => g ≫ ((dualConnectingIso D).hom.app (op (D.obj X)))⟦(1 : ℤ)⟧')
      (bidual_connecting_shift D hD X)

open Submission.Lib.HS304WittBridge.Witt.SharedBridge

theorem suspensionTarget_connecting (X : C) :
    (dualConnectingIso (suspensionTarget D hD)).hom.app (op X) =
      (((dualConnectingIso D).hom.app (op X))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
  change (dualConnectingIso
      (neighborDuality (translatedDuality D hD) (translatedDuality_exact D hD))).hom.app
        (op X) = _
  rw [neighborDuality_connecting, translatedDuality_connecting]
  simp only [Functor.map_neg, neg_neg]

theorem suspensionTarget_third (T : Triangle C) :
    ((suspensionTarget D hD).dualTriangle T).mor₃ =
      ((D.dualTriangle T).mor₃⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
  rw [dualTriangle_mor₃, suspensionTarget_connecting, dualTriangle_mor₃]
  change (((dualConnectingIso D).hom.app (op T.obj₁))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
      (((D.map T.mor₃)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' = _
  simp only [Functor.map_comp]

theorem suspension_categoricalExact :
    letI : (parentDuality D).functor.CommShift ℤ := D.commShift
    letI : (parentDuality (suspensionTarget D hD)).functor.CommShift ℤ :=
      (suspensionTarget D hD).commShift
    letI : (parentFunctor (suspensionDualityFunctor D hD)).functor.CommShift ℤ :=
      signedShiftCommShift (C := C)
    (parentFunctor (suspensionDualityFunctor D hD)).Exact := by
  letI : (parentDuality D).functor.CommShift ℤ := D.commShift
  letI : (parentDuality (suspensionTarget D hD)).functor.CommShift ℤ :=
    (suspensionTarget D hD).commShift
  letI : (parentFunctor (suspensionDualityFunctor D hD)).functor.CommShift ℤ :=
    signedShiftCommShift (C := C)
  letI := signedShiftCommShift (C := C)
  have hm (T : Triangle C) : ((shiftFunctor C (1 : ℤ)).mapTriangle.obj T).mor₃ =
      -T.mor₃⟦(1 : ℤ)⟧' := by
    change T.mor₃⟦(1 : ℤ)⟧' ≫
      ((1 : ℤ).negOnePow • (shiftFunctorComm C (1 : ℤ) (1 : ℤ)).hom.app T.obj₁) = _
    simp [shiftFunctorComm_eq_refl]
  constructor
  · exact ⟨signedShift_distinguished⟩
  · intro T
    change ((shiftFunctor C (1 : ℤ)).mapTriangle.obj (D.dualTriangle T)).mor₃ ≫
        (((dualConnectingIso D).hom.app (op T.obj₃))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' =
      ((dualConnectingIso D).hom.app (op T.obj₁))⟦(1 : ℤ)⟧' ≫
        ((suspensionTarget D hD).dualTriangle
          ((shiftFunctor C (1 : ℤ)).mapTriangle.obj T)).mor₃
    rw [hm, suspensionTarget_third, dualTriangle_mor₃, dualTriangle_mor₃, hm]
    letI := D.additive
    simp only [Duality.map, op_neg, Functor.map_neg, Preadditive.comp_neg,
      Preadditive.neg_comp]
    congr 1
    simp only [Functor.map_comp, Category.assoc]
    have hn := congrArg (fun g => (g⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧')
      ((dualConnectingIso D).hom.naturality T.mor₃.op)
    simp only [Functor.map_comp, Functor.comp_map, Functor.op_map] at hn
    exact congrArg (fun g => ((dualConnectingIso D).hom.app (op T.obj₁))⟦(1 : ℤ)⟧' ≫ g) hn

/-- The shifted comparison is a native exact functor, including full
integer shift compatibility, with the actual shift as underlying functor. -/
def suspensionExactFunctor : ExactDualityFunctor D (suspensionTarget D hD) := by
  letI : (suspensionDualityFunctor D hD).functor.CommShift ℤ :=
    signedShiftCommShift (C := C)
  letI : (suspensionDualityFunctor D hD).functor.Additive :=
    inferInstanceAs (shiftFunctor C (1 : ℤ)).Additive
  exact nativeExactOfCategoricalExact (suspensionDualityFunctor D hD)
    (suspension_categoricalExact D hD)


end

end Submission.Obl.hs304_translated_region_contraction
