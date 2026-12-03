import Submission.Obl.hs304_compact_cylinder_neutral.CoreBoundary

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance coreEndpointDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) := derivedChoice Y
local instance coreEndpointTriangulated (Y : TopCat.{0}) : (testObjects Y).IsTriangulated :=
  testObjects_triangulated Y
local instance coreEndpointIsoClosed (Y : TopCat.{0}) : (testObjects Y).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance
local instance coreEndpointBiproducts (Y : TopCat.{0}) :
    PreservesBinaryBiproducts (testInclusion Y) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)
  (hH : testObjects X.top ≤ (testObjects Z.top).inverseImage (ambientCylinder X Z e))

def ambientSingleEvaluationNat (a : unitInterval) :
    ambientCylinder X Z e ⟶ ambientEndpoint X Z e a where
  app A := ambientEndpointEvaluation X Z e a A
  naturality _ _ f := ambientEndpointEvaluation_naturality X Z e a f

/-- The natural actual endpoint evaluation in the supplied core model. -/
def coreEndpointEvaluationNat (a : unitInterval)
    (F : TestCategory X.top ⥤ TestCategory Z.top)
    (α : F ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e a) :
    coreCylinder X Z e hH ⟶ F :=
  ((Functor.FullyFaithful.ofFullyFaithful (testInclusion Z.top)).whiskeringRight
    (TestCategory X.top)).preimage
      ((coreCylinderUnderlyingIso X Z e hH).hom ≫
        Functor.whiskerLeft (testInclusion X.top) (ambientSingleEvaluationNat X Z e a) ≫ α.inv)

theorem map_coreEndpointEvaluationNat (a : unitInterval)
    (F : TestCategory X.top ⥤ TestCategory Z.top)
    (α : F ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e a)
    (A : TestCategory X.top) :
    (testInclusion Z.top).map ((coreEndpointEvaluationNat X Z e hH a F α).app A) =
      (coreCylinderUnderlyingIso X Z e hH).hom.app A ≫
        ambientEndpointEvaluation X Z e a A.obj ≫ α.inv.app A := by
  exact NatTrans.congr_app
    (((Functor.FullyFaithful.ofFullyFaithful (testInclusion Z.top)).whiskeringRight
      (TestCategory X.top)).map_preimage _) A

/-- The endpoint/projection left mate, for arbitrary supplied core pushes. -/
def coreEndpointLeftMateNat
    (Fp : TestCategory Z.top ⥤ TestCategory X.top)
    (αp : Fp ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (a : unitInterval) (F : TestCategory X.top ⥤ TestCategory Z.top)
    (α : F ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e a) :
    𝟭 (TestCategory X.top) ⟶ F ⋙ Fp where
  app A := (coreCylinderAdjunction X Z e hH Fp αp).homEquiv A (F.obj A)
    ((coreEndpointEvaluationNat X Z e hH a F α).app A)
  naturality A B f := by
    change f ≫ (coreCylinderAdjunction X Z e hH Fp αp).homEquiv B (F.obj B)
      ((coreEndpointEvaluationNat X Z e hH a F α).app B) = _
    rw [← Adjunction.homEquiv_naturality_left,
      (coreEndpointEvaluationNat X Z e hH a F α).naturality f,
      Adjunction.homEquiv_naturality_right]
    rfl

theorem coreEndpointLeftMateNat_app_isIso
    (Fp : TestCategory Z.top ⥤ TestCategory X.top)
    (αp : Fp ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (a : unitInterval) (F : TestCategory X.top ⥤ TestCategory Z.top)
    (α : F ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e a)
    (A : TestCategory X.top) :
    IsIso ((coreEndpointLeftMateNat X Z e hH Fp αp a F α).app A) := by
  haveI : IsIso ((testInclusion X.top).map
      ((coreEndpointLeftMateNat X Z e hH Fp αp a F α).app A)) := by
    change IsIso ((testInclusion X.top).map
      ((coreCylinderAdjunction X Z e hH Fp αp).homEquiv A (F.obj A)
        ((coreEndpointEvaluationNat X Z e hH a F α).app A)))
    rw [coreCylinderAdjunction, Adjunction.restrictFullyFaithful_homEquiv_apply,
      Functor.FullyFaithful.map_preimage, map_coreEndpointEvaluationNat]
    change IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj ≫
      (ambientProjectionPush X Z e).map (𝟙 ((ambientCylinder X Z e).obj A.obj)) ≫
      (ambientProjectionPush X Z e).map
        ((𝟙 ((ambientCylinder X Z e).obj A.obj)) ≫
          ambientEndpointEvaluation X Z e a A.obj ≫ α.inv.app A) ≫
      αp.inv.app (F.obj A))
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp,
      Category.assoc]
    erw [Category.id_comp]
    haveI := ambientEndpointLeftMateNat_app_isIso X Z e a A.obj
    have hIso : IsIso ((ambientEndpointLeftMateNat X Z e a).app A.obj ≫
        (ambientProjectionPush X Z e).map (α.inv.app A) ≫ αp.inv.app (F.obj A)) :=
      inferInstance
    simpa only [ambientEndpointLeftMateNat, Adjunction.homEquiv_apply, Category.assoc] using hIso
  exact isIso_of_reflects_iso _ (testInclusion X.top)

/-- Its inverse is the chosen endpoint/projection comparison. -/
def coreEndpointProjectionIso
    (Fp : TestCategory Z.top ⥤ TestCategory X.top)
    (αp : Fp ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (a : unitInterval) (F : TestCategory X.top ⥤ TestCategory Z.top)
    (α : F ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e a) :
    F ⋙ Fp ≅ 𝟭 (TestCategory X.top) := by
  haveI : IsIso (coreEndpointLeftMateNat X Z e hH Fp αp a F α) :=
    (NatTrans.isIso_iff_isIso_app _).mpr
      (coreEndpointLeftMateNat_app_isIso X Z e hH Fp αp a F α)
  exact (asIso (coreEndpointLeftMateNat X Z e hH Fp αp a F α)).symm

theorem coreEndpointProjectionIso_unit
    (Fp : TestCategory Z.top ⥤ TestCategory X.top)
    (αp : Fp ⋙ testInclusion X.top ≅ testInclusion Z.top ⋙ ambientProjectionPush X Z e)
    (a : unitInterval) (F : TestCategory X.top ⥤ TestCategory Z.top)
    (α : F ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e a)
    (A : TestCategory X.top) :
    (coreCylinderAdjunction X Z e hH Fp αp).unit.app A ≫
        Fp.map ((coreEndpointEvaluationNat X Z e hH a F α).app A) =
      (coreEndpointProjectionIso X Z e hH Fp αp a F α).inv.app A := by
  rfl

theorem coreBoundaryEvaluation_fst
    (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
    (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)
    (A : TestCategory X.top) :
    coreBoundaryEvaluation X Z e hH F₀ F₁ α₀ α₁ A ≫ biprod.fst =
      (coreEndpointEvaluationNat X Z e hH 0 F₀ α₀).app A := by
  apply (testInclusion Z.top).map_injective
  rw [Functor.map_comp, map_coreEndpointEvaluationNat]
  simp only [coreBoundaryEvaluation, Functor.map_preimage, coreBoundaryObjectIso,
    Iso.trans_inv, biprod.mapIso_inv, Category.assoc]
  have hfst : ((testInclusion Z.top).mapBiprod (F₀.obj A) (F₁.obj A)).inv ≫
      (testInclusion Z.top).map biprod.fst = biprod.fst := by
    apply (cancel_epi ((testInclusion Z.top).mapBiprod (F₀.obj A) (F₁.obj A)).hom).mp
    erw [Iso.hom_inv_id_assoc]
    rw [Functor.mapBiprod_hom, biprod.lift_fst]
  rw [hfst, biprod.map_fst]
  simp only [← Category.assoc, ambientBoundaryEvaluation, biprod.lift_fst]
  rfl

theorem coreBoundaryEvaluation_snd
    (F₀ F₁ : TestCategory X.top ⥤ TestCategory Z.top)
    (α₀ : F₀ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 0)
    (α₁ : F₁ ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ ambientEndpoint X Z e 1)
    (A : TestCategory X.top) :
    coreBoundaryEvaluation X Z e hH F₀ F₁ α₀ α₁ A ≫ biprod.snd =
      (coreEndpointEvaluationNat X Z e hH 1 F₁ α₁).app A := by
  apply (testInclusion Z.top).map_injective
  rw [Functor.map_comp, map_coreEndpointEvaluationNat]
  simp only [coreBoundaryEvaluation, Functor.map_preimage, coreBoundaryObjectIso,
    Iso.trans_inv, biprod.mapIso_inv, Category.assoc]
  have hsnd : ((testInclusion Z.top).mapBiprod (F₀.obj A) (F₁.obj A)).inv ≫
      (testInclusion Z.top).map biprod.snd = biprod.snd := by
    apply (cancel_epi ((testInclusion Z.top).mapBiprod (F₀.obj A) (F₁.obj A)).hom).mp
    erw [Iso.hom_inv_id_assoc]
    rw [Functor.mapBiprod_hom, biprod.lift_snd]
  rw [hsnd, biprod.map_snd]
  simp only [← Category.assoc, ambientBoundaryEvaluation, biprod.lift_snd]
  rfl

end
end Submission.Obl.hs304_compact_cylinder_neutral
