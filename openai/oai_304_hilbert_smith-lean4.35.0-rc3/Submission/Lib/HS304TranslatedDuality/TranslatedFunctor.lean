-- Adapted from: here:o218
-- Exact translated dualities and functors developed by session x0781, commits 828c5b3 and 5ee4cc1.
import Submission.Lib.HS304TranslatedDuality.Translation
import Submission.Lib.HS304SemialgebraicWitt.NativeFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304TranslatedDuality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive]

/-- A functor's shift comparison is compatible with signed translation. -/
theorem shiftComparison_commShift (F : C ⥤ B) [F.CommShift ℤ] [F.Additive] :
    letI := signedShiftCommShift (C := C)
    letI := signedShiftCommShift (C := B)
    NatTrans.CommShift (F.commShiftIso (1 : ℤ)).hom ℤ := by
  let := signedShiftCommShift (C := C)
  let := signedShiftCommShift (C := B)
  constructor
  intro n
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Category.assoc]
  change F.map (n.negOnePow • (shiftFunctorComm C n 1).hom.app X) ≫
      (F.commShiftIso n).hom.app (X⟦(1 : ℤ)⟧) ≫
        ((F.commShiftIso (1 : ℤ)).hom.app X)⟦n⟧' =
    (F.commShiftIso (1 : ℤ)).hom.app (X⟦n⟧) ≫
      ((F.commShiftIso n).hom.app X)⟦(1 : ℤ)⟧' ≫
        (n.negOnePow • (shiftFunctorComm B n 1).hom.app (F.obj X))
  have h := congrArg
    (fun z => z ≫ (F.commShiftIso n).hom.app (X⟦(1 : ℤ)⟧) ≫
      ((F.commShiftIso (1 : ℤ)).hom.app X)⟦n⟧')
    (F.map_shiftFunctorComm_hom_app X n (1 : ℤ))
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app] at h
  simpa [Functor.map_units_smul, Linear.units_smul_comp,
    Linear.comp_units_smul] using
    congrArg (fun z => n.negOnePow • z) h

variable [HasZeroObject C] [Pretriangulated C]
  [HasZeroObject B] [Pretriangulated B]
  {D : Duality C} {E : Duality B}

/-- The exact duality comparison respects the intrinsic connecting isomorphism. -/
theorem exactFunctor_connecting (F : ExactDualityFunctor D E) (X : C) :
    letI := F.commShift
    F.functor.map ((dualConnectingIso D).hom.app (op X)) ≫
      (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj (X⟦(1 : ℤ)⟧)) ≫
        ((F.toDualityFunctor.compare (X⟦(1 : ℤ)⟧)).hom)⟦(1 : ℤ)⟧' =
      (F.toDualityFunctor.compare X).hom ≫
        (dualConnectingIso E).hom.app (op (F.functor.obj X)) ≫
        (E.map ((F.functor.commShiftIso (1 : ℤ)).hom.app X))⟦(1 : ℤ)⟧' := by
  let := F.commShift
  let T := Triangle.mk (0 : X ⟶ 0) (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧)
    (𝟙 (X⟦(1 : ℤ)⟧))
  have h := (Submission.Lib.HS304SemialgebraicWitt.nativeDualTriangleComparison F T).hom.comm₃
  rw [(Submission.Lib.HS304SemialgebraicWitt.nativeDualTriangleComparison_components F T).1,
    (Submission.Lib.HS304SemialgebraicWitt.nativeDualTriangleComparison_components F T).2] at h
  simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, dualTriangle_mor₃] at h
  simpa [T, Duality.map, Duality.dualTriangle] using h

/-- The ordinary comparison underlying translation of an exact duality functor. -/
def translatedComparison (F : ExactDualityFunctor D E) :
    (D.functor ⋙ shiftFunctor C (1 : ℤ)) ⋙ F.functor ≅
      F.functor.op ⋙ E.functor ⋙ shiftFunctor B (1 : ℤ) := by
  letI := F.commShift
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D.functor (F.functor.commShiftIso (1 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.comparison (shiftFunctor B (1 : ℤ)) ≪≫
    Functor.associator _ _ _

theorem translatedComparison_hom_app (F : ExactDualityFunctor D E) (X : C) :
    letI := F.commShift
    (translatedComparison F).hom.app (op X) =
      (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X) ≫
        ((F.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' := by
  simp [translatedComparison]

/-- Translation of an exact duality functor keeps its actual underlying functor. -/
def translatedFunctor (hD : D.IsExact) (hE : E.IsExact)
    (F : ExactDualityFunctor D E) :
    ExactDualityFunctor (translatedDuality D hD) (translatedDuality E hE) where
  functor := F.functor
  comparison := translatedComparison F
  coherent := by
    let := F.commShift
    intro X
    change F.functor.map ((D.eta X).hom ≫
      (dualConnectingIso D).hom.app (op (D.obj X))) ≫
      (translatedComparison F).hom.app (op ((D.obj X)⟦(1 : ℤ)⟧)) =
      ((E.eta (F.functor.obj X)).hom ≫
        (dualConnectingIso E).hom.app (op (E.obj (F.functor.obj X)))) ≫
      (E.map ((translatedComparison F).hom.app (op X)))⟦(1 : ℤ)⟧'
    rw [translatedComparison_hom_app, translatedComparison_hom_app, Functor.map_comp]
    have hc := exactFunctor_connecting F (D.obj X)
    have hv : E.map (F.toDualityFunctor.compare X).hom ≫
        (dualConnectingIso E).hom.app (op (F.functor.obj (D.obj X))) =
        (dualConnectingIso E).hom.app (op (E.obj (F.functor.obj X))) ≫
          (E.map (((F.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
      (dualConnectingIso E).hom.naturality (F.toDualityFunctor.compare X).hom.op
    calc
      _ = F.functor.map (D.eta X).hom ≫
          (F.toDualityFunctor.compare (D.obj X)).hom ≫
            (dualConnectingIso E).hom.app (op (F.functor.obj (D.obj X))) ≫
              (E.map ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X)))⟦(1 : ℤ)⟧' := by
        simpa only [Category.assoc] using
          congrArg (fun z => F.functor.map (D.eta X).hom ≫ z) hc
      _ = _ := by
        rw [← Category.assoc, ← Category.assoc, F.coherent X]
        simpa only [E.map_comp, Functor.map_comp, Category.assoc] using
          congrArg (fun z => (E.eta (F.functor.obj X)).hom ≫ z ≫
            (E.map ((F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj X)))⟦(1 : ℤ)⟧') hv
  additive := F.additive
  commShift := F.commShift
  distinguished := F.distinguished
  comparisonShift := by
    let := D.commShift
    let := E.commShift
    let := F.commShift
    let := signedShiftCommShift (C := C)
    let := signedShiftCommShift (C := B)
    let := F.additive
    let := F.comparisonShift
    let := shiftComparison_commShift F.functor
    change NatTrans.CommShift (translatedComparison F).hom ℤ
    dsimp [translatedComparison]
    infer_instance

end

end Submission.Lib.HS304TranslatedDuality
