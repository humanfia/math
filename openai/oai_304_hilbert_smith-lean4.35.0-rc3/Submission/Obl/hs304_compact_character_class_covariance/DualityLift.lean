-- Adapted from LOT o166, session x0614,
-- Submission/Obl/hs304_concrete_character_measures/DualityLift.lean,
-- as inherited on o166/x0899 at commit fc8b937. The lifting instance is file-local here.
import Submission.Lib.HS304SheafWitt
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Lifting a duality-preserving functor through a localization

Let `F : (C, D) → (E₀, D₀)` be a duality-preserving functor whose underlying functor is a
localization at `W`, and `G : (C, D) → (E₁, D₁)` a duality-preserving functor inverting `W`.
Then the induced functor `Φ : E₀ ⥤ E₁` (with `F ⋙ Φ ≅ G`) preserves the dualities, and the
composite comparison `F ⋙ Φ ≅ G` is coherent.
-/

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

universe v u v₀ u₀ v₁ u₁

noncomputable section

theorem sheafWitt_bidual_naturality {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ]
    (D : Duality B) {X Y : B} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) :=
  D.bidual.hom.naturality f

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {E₀ : Type u₀} [Category.{v₀} E₀] [Preadditive E₀] [HasShift E₀ ℤ]
  {E₁ : Type u₁} [Category.{v₁} E₁] [Preadditive E₁] [HasShift E₁ ℤ]
  {D : Duality C} {D₀ : Duality E₀} {D₁ : Duality E₁}
  (F : DualityFunctor D D₀) (G : DualityFunctor D D₁)
  (W : MorphismProperty C) [F.functor.IsLocalization W] (hG : W.IsInvertedBy G.functor)

/-- The functor induced on the localization. -/
def liftFunctor : E₀ ⥤ E₁ := Localization.lift G.functor hG F.functor

local instance liftFunctor_lifting :
    Localization.Lifting F.functor W G.functor (liftFunctor F G W hG) :=
  Localization.liftingLift _ _ _

/-- The defining comparison `F ⋙ Φ ≅ G`. -/
def liftFac : F.functor ⋙ liftFunctor F G W hG ≅ G.functor :=
  Localization.Lifting.iso F.functor W G.functor (liftFunctor F G W hG)

/-- The comparison before descending to the localization. -/
def liftComparisonAux :
    F.functor.op ⋙ (D₀.functor ⋙ liftFunctor F G W hG) ≅
      F.functor.op ⋙ ((liftFunctor F G W hG).op ⋙ D₁.functor) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.comparison.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D.functor (liftFac F G W hG) ≪≫ G.comparison ≪≫
    Functor.isoWhiskerRight (NatIso.op (liftFac F G W hG)) D₁.functor ≪≫
    Functor.isoWhiskerRight (Functor.opComp _ _) D₁.functor ≪≫ Functor.associator _ _ _

/-- The duality comparison of the induced functor. -/
def liftComparison :
    D₀.functor ⋙ liftFunctor F G W hG ≅ (liftFunctor F G W hG).op ⋙ D₁.functor :=
  Localization.liftNatIso F.functor.op W.op
    (F.functor.op ⋙ (D₀.functor ⋙ liftFunctor F G W hG))
    (F.functor.op ⋙ ((liftFunctor F G W hG).op ⋙ D₁.functor)) _ _
    (liftComparisonAux F G W hG)

theorem liftComparison_hom_app (X : C) :
    (liftComparison F G W hG).hom.app (op (F.functor.obj X)) =
      (liftFunctor F G W hG).map (F.compare X).inv ≫ ((liftFac F G W hG).hom.app (D.obj X)) ≫
        (G.compare X).hom ≫ D₁.map ((liftFac F G W hG).hom.app X) := by
  change (Localization.liftNatTrans F.functor.op W.op _ _ _ _
    (liftComparisonAux F G W hG).hom).app (F.functor.op.obj (op X)) = _
  rw [Localization.liftNatTrans_app]
  simp [liftComparisonAux, Duality.map]

theorem liftComparison_naturality {Y Y' : E₀} (g : Y ⟶ Y') :
    (liftFunctor F G W hG).map (D₀.map g) ≫ (liftComparison F G W hG).hom.app (op Y) =
      (liftComparison F G W hG).hom.app (op Y') ≫ D₁.map ((liftFunctor F G W hG).map g) :=
  (liftComparison F G W hG).hom.naturality g.op

/-- First side of the biduality coherence, as a natural transformation. -/
def liftCoherenceLeft :
    liftFunctor F G W hG ⟶
      D₀.functor.rightOp ⋙ (liftFunctor F G W hG).op ⋙ D₁.functor where
  app Y := (liftFunctor F G W hG).map (D₀.eta Y).hom ≫
    (liftComparison F G W hG).hom.app (op (D₀.obj Y))
  naturality Y Y' g := by
    change (liftFunctor F G W hG).map g ≫ (liftFunctor F G W hG).map (D₀.eta Y').hom ≫
        (liftComparison F G W hG).hom.app (op (D₀.obj Y')) =
      ((liftFunctor F G W hG).map (D₀.eta Y).hom ≫
        (liftComparison F G W hG).hom.app (op (D₀.obj Y))) ≫
        D₁.map ((liftFunctor F G W hG).map (D₀.map g))
    rw [← Functor.map_comp_assoc, sheafWitt_bidual_naturality D₀ g, Functor.map_comp_assoc,
      liftComparison_naturality, Category.assoc]

/-- Second side of the biduality coherence, as a natural transformation. -/
def liftCoherenceRight :
    liftFunctor F G W hG ⟶
      D₀.functor.rightOp ⋙ (liftFunctor F G W hG).op ⋙ D₁.functor where
  app Y := (D₁.eta ((liftFunctor F G W hG).obj Y)).hom ≫
    D₁.map ((liftComparison F G W hG).hom.app (op Y))
  naturality Y Y' g := by
    change (liftFunctor F G W hG).map g ≫ (D₁.eta ((liftFunctor F G W hG).obj Y')).hom ≫
        D₁.map ((liftComparison F G W hG).hom.app (op Y')) =
      ((D₁.eta ((liftFunctor F G W hG).obj Y)).hom ≫
        D₁.map ((liftComparison F G W hG).hom.app (op Y))) ≫
        D₁.map ((liftFunctor F G W hG).map (D₀.map g))
    rw [← Category.assoc, sheafWitt_bidual_naturality D₁, Category.assoc, Category.assoc,
      ← Duality.map_comp, ← Duality.map_comp, liftComparison_naturality]

theorem liftFac_naturality {X Y : C} (f : X ⟶ Y) :
    (liftFunctor F G W hG).map (F.functor.map f) ≫ (liftFac F G W hG).hom.app Y =
      (liftFac F G W hG).hom.app X ≫ G.functor.map f :=
  (liftFac F G W hG).hom.naturality f

theorem liftComparison_comp_eq (X : C) :
    (liftFunctor F G W hG).map (F.compare X).hom ≫
        (liftComparison F G W hG).hom.app (op (F.functor.obj X)) =
      ((liftFac F G W hG).hom.app (D.obj X)) ≫ (G.compare X).hom ≫
        D₁.map ((liftFac F G W hG).hom.app X) := by
  rw [liftComparison_hom_app, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option maxHeartbeats 1000000 in
theorem liftCoherence : liftCoherenceLeft F G W hG = liftCoherenceRight F G W hG := by
  apply Localization.natTrans_ext F.functor W
  intro X
  change (liftFunctor F G W hG).map (D₀.eta (F.functor.obj X)).hom ≫
      (liftComparison F G W hG).hom.app (op (D₀.obj (F.functor.obj X))) =
    (D₁.eta ((liftFunctor F G W hG).obj (F.functor.obj X))).hom ≫
      D₁.map ((liftComparison F G W hG).hom.app (op (F.functor.obj X)))
  rw [← cancel_mono (D₁.map ((liftFunctor F G W hG).map (F.compare X).hom))]
  have hnat := liftComparison_naturality F G W hG (F.compare X).hom
  have hF := F.coherent X
  have hG' := G.coherent X
  have hε := liftFac_naturality F G W hG (D.eta X).hom
  have hη := sheafWitt_bidual_naturality D₁ ((liftFac F G W hG).hom.app X)
  simp only [Category.assoc]
  calc (liftFunctor F G W hG).map (D₀.eta (F.functor.obj X)).hom ≫
        (liftComparison F G W hG).hom.app (op (D₀.obj (F.functor.obj X))) ≫
          D₁.map ((liftFunctor F G W hG).map (F.compare X).hom)
      = (liftFunctor F G W hG).map ((D₀.eta (F.functor.obj X)).hom ≫ D₀.map (F.compare X).hom) ≫
          (liftComparison F G W hG).hom.app (op (F.functor.obj (D.obj X))) := by
        rw [← hnat, Functor.map_comp, Category.assoc]
    _ = (liftFunctor F G W hG).map (F.functor.map (D.eta X).hom) ≫
          ((liftFunctor F G W hG).map (F.compare (D.obj X)).hom ≫
          (liftComparison F G W hG).hom.app (op (F.functor.obj (D.obj X)))) := by
        rw [← hF, Functor.map_comp, Category.assoc]
    _ = ((liftFac F G W hG).hom.app X ≫ G.functor.map (D.eta X).hom) ≫
          (G.compare (D.obj X)).hom ≫ D₁.map ((liftFac F G W hG).hom.app (D.obj X)) := by
        rw [liftComparison_comp_eq, ← Category.assoc, hε]
    _ = (liftFac F G W hG).hom.app X ≫ (D₁.eta (G.functor.obj X)).hom ≫
          D₁.map (G.compare X).hom ≫ D₁.map ((liftFac F G W hG).hom.app (D.obj X)) := by
        rw [Category.assoc, ← Category.assoc (G.functor.map _), hG', Category.assoc]
    _ = (D₁.eta ((liftFunctor F G W hG).obj (F.functor.obj X))).hom ≫
          D₁.map ((liftComparison F G W hG).hom.app (op (F.functor.obj X))) ≫
            D₁.map ((liftFunctor F G W hG).map (F.compare X).hom) := by
        conv_rhs => rw [← Duality.map_comp, liftComparison_comp_eq, Duality.map_comp,
          Duality.map_comp]
        rw [← Category.assoc ((liftFac F G W hG).hom.app X), hη]
        simp only [Category.assoc]
        rfl

/-- The induced duality-preserving functor. -/
def liftDualityFunctor : DualityFunctor D₀ D₁ where
  functor := liftFunctor F G W hG
  comparison := liftComparison F G W hG
  coherent Y := congrArg (fun τ => NatTrans.app τ Y) (liftCoherence F G W hG)

/-- The comparison `F ⋙ Φ ≅ G` is coherent. -/
def liftCompositionComparison :
    DualityFunctor.CompositionComparison F (liftDualityFunctor F G W hG) G where
  iso := liftFac F G W hG
  coherent X := (liftComparison_comp_eq F G W hG X).symm

theorem associator_commShift {A : Type*} [AddMonoid A]
    {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
    [HasShift C₁ A] [HasShift C₂ A] [HasShift C₃ A] [HasShift C₄ A]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₃ ⥤ C₄) [F.CommShift A] [G.CommShift A] [H.CommShift A] :
    NatTrans.CommShift (Functor.associator F G H).hom A :=
  ⟨fun a => by ext X; simp [Functor.commShiftIso_comp_hom_app]⟩

open CategoryTheory.Pretriangulated.Opposite in
theorem opComp_commShift
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift C₃ ℤ]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.CommShift ℤ] [G.CommShift ℤ] :
    NatTrans.CommShift (Functor.opComp F G).hom ℤ :=
  ⟨fun n => by
    ext X
    simp [Functor.opComp, Functor.op_commShiftIso_hom_app _ _ n (-n) (by omega),
      Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_inv_app]⟩

section Exact

open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {E₀ : Type u₀} [Category.{v₀} E₀] [Preadditive E₀] [HasShift E₀ ℤ] [HasZeroObject E₀]
  [∀ n : ℤ, (shiftFunctor E₀ n).Additive] [Pretriangulated E₀]
  {E₁ : Type u₁} [Category.{v₁} E₁] [Preadditive E₁] [HasShift E₁ ℤ] [HasZeroObject E₁]
  [∀ n : ℤ, (shiftFunctor E₁ n).Additive] [Pretriangulated E₁]
  {D : Duality C} {D₀ : Duality E₀} {D₁ : Duality E₁}
  (F : ExactDualityFunctor D D₀) (G : ExactDualityFunctor D D₁)
  (W : MorphismProperty C) [F.functor.IsLocalization W]
  [W.HasLeftCalculusOfFractions] [W.HasRightCalculusOfFractions]
  (hG : W.IsInvertedBy G.functor)

theorem liftFunctor_additive :
    (liftFunctor F.toDualityFunctor G.toDualityFunctor W hG).Additive := by
  have := F.additive
  have := G.additive
  rw [Localization.functor_additive_iff F.functor W]
  exact Functor.additive_of_iso (liftFac F.toDualityFunctor G.toDualityFunctor W hG).symm

/-- The induced functor commutes with the shift. -/
@[instance_reducible]
def liftFunctor_commShift :
    (liftFunctor F.toDualityFunctor G.toDualityFunctor W hG).CommShift ℤ := by
  letI := F.commShift
  letI := G.commShift
  exact Functor.commShiftOfLocalization F.functor W ℤ G.functor _

theorem liftFac_commShift :
    letI := F.commShift
    letI := G.commShift
    letI := liftFunctor_commShift F G W hG
    NatTrans.CommShift (liftFac F.toDualityFunctor G.toDualityFunctor W hG).hom ℤ := by
  letI := F.commShift
  letI := G.commShift
  exact NatTrans.commShift_iso_hom_of_localization F.functor W ℤ G.functor _

theorem liftFunctor_isTriangulated :
    letI := liftFunctor_commShift F G W hG
    (liftFunctor F.toDualityFunctor G.toDualityFunctor W hG).IsTriangulated := by
  letI := F.commShift
  letI := G.commShift
  letI := liftFunctor_commShift F G W hG
  have : F.functor.IsTriangulated := ⟨F.distinguished⟩
  have : G.functor.IsTriangulated := ⟨G.distinguished⟩
  have := Localization.essSurj_mapArrow F.functor W
  have := liftFac_commShift F G W hG
  exact Functor.isTriangulated_of_precomp_iso (liftFac F.toDualityFunctor G.toDualityFunctor W hG)

theorem liftComparisonAux_commShift :
    letI := F.commShift
    letI := G.commShift
    letI := D.commShift
    letI := D₀.commShift
    letI := D₁.commShift
    letI := liftFunctor_commShift F G W hG
    NatTrans.CommShift (liftComparisonAux F.toDualityFunctor G.toDualityFunctor W hG).hom ℤ := by
  letI := F.commShift
  letI := G.commShift
  letI := D.commShift
  letI := D₀.commShift
  letI := D₁.commShift
  letI := liftFunctor_commShift F G W hG
  have := liftFac_commShift F G W hG
  have : NatTrans.CommShift F.comparison.hom ℤ := F.comparisonShift
  have : NatTrans.CommShift G.comparison.hom ℤ := G.comparisonShift
  have := associator_commShift (A := ℤ) F.functor.op D₀.functor (liftFunctor F.toDualityFunctor
    G.toDualityFunctor W hG)
  have := associator_commShift (A := ℤ) D.functor F.functor (liftFunctor F.toDualityFunctor
    G.toDualityFunctor W hG)
  have := associator_commShift (A := ℤ) F.functor.op (liftFunctor F.toDualityFunctor
    G.toDualityFunctor W hG).op D₁.functor
  have := opComp_commShift F.functor (liftFunctor F.toDualityFunctor G.toDualityFunctor W hG)
  have : NatTrans.CommShift (NatIso.op (liftFac F.toDualityFunctor G.toDualityFunctor W hG)).hom
      ℤ := commShift_natTrans_op_int _
  unfold liftComparisonAux
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

theorem liftComparison_commShift :
    letI := D₀.commShift
    letI := D₁.commShift
    letI := liftFunctor_commShift F G W hG
    NatTrans.CommShift (liftComparison F.toDualityFunctor G.toDualityFunctor W hG).hom ℤ := by
  letI := F.commShift
  letI := G.commShift
  letI := D.commShift
  letI := D₀.commShift
  letI := D₁.commShift
  letI := liftFunctor_commShift F G W hG
  have := liftComparisonAux_commShift F G W hG
  have : NatTrans.CommShift (Localization.Lifting.iso F.functor.op W.op
      (F.functor.op ⋙ (D₀.functor ⋙ liftFunctor F.toDualityFunctor G.toDualityFunctor W hG))
      (D₀.functor ⋙ liftFunctor F.toDualityFunctor G.toDualityFunctor W hG)).hom ℤ := by
    rw [Localization.Lifting.compLeft_iso]
    infer_instance
  have : NatTrans.CommShift (Localization.Lifting.iso F.functor.op W.op
      (F.functor.op ⋙ ((liftFunctor F.toDualityFunctor G.toDualityFunctor W hG).op ⋙
        D₁.functor))
      ((liftFunctor F.toDualityFunctor G.toDualityFunctor W hG).op ⋙ D₁.functor)).hom ℤ := by
    rw [Localization.Lifting.compLeft_iso]
    infer_instance
  exact NatTrans.CommShift.liftNatTrans F.functor.op W.op ℤ _ _ _ _ _

/-- The induced exact duality-preserving functor. -/
def liftExactDualityFunctor : ExactDualityFunctor D₀ D₁ where
  toDualityFunctor := liftDualityFunctor F.toDualityFunctor G.toDualityFunctor W hG
  additive := liftFunctor_additive F G W hG
  commShift := liftFunctor_commShift F G W hG
  distinguished := (liftFunctor_isTriangulated F G W hG).map_distinguished
  comparisonShift := liftComparison_commShift F G W hG

end Exact

end

end Submission.Obl.hs304_compact_character_class_covariance
