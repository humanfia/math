import Submission.ProjectiveProjectionFormulaFactors
import Submission.ProjectiveTwistBaseChange
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
open CategoryTheory.Limits

namespace Submission.ProjectiveProjectionFormula.Unit

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (M : X.Modules)

local instance (Z : Scheme.{0}) (U : Z.Opens) :
    CommRing (Z.ringCatSheaf.obj.obj (.op U)) := by
  change CommRing (Z.sheaf.obj.obj (.op U))
  infer_instance

noncomputable local instance (Z : Scheme.{0}) (U : Z.Opens) :
    MonoidalCategoryStruct (ModuleCat (Z.ringCatSheaf.obj.obj (.op U))) :=
  ModuleCat.MonoidalCategory.instMonoidalCategoryStruct

noncomputable local instance (Z : Scheme.{0}) (U : Z.Opens) :
    MonoidalCategory (ModuleCat (Z.ringCatSheaf.obj.obj (.op U))) :=
  ModuleCat.monoidalCategory

private abbrev O (Y : Scheme.{0}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

private noncomputable def pullbackUnitIso :
    (Scheme.Modules.pullback f).obj (O Y) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  let h :
      (Scheme.Modules.pullback f).obj (O Y) ⟶
        SheafOfModules.unit X.ringCatSheaf :=
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  letI : IsIso h := by
    dsimp only [h]
    exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      f.toRingCatSheafHom
  exact asIso h

private noncomputable def sourceIso (U : Y.Opens) :
    (((Scheme.Modules.pushforward f).obj M).val.obj (.op U) ⊗
      (O Y).val.obj (.op U)) ≅
      ((Scheme.Modules.pushforward f).obj M).val.obj (.op U) :=
  ρ_ _

private noncomputable def targetIso (U : Y.Opens) :
    (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf
      f M (O Y)).obj (.op U) ≅
      ((Scheme.Modules.pushforward f).obj M).val.obj (.op U) :=
  (ModuleCat.restrictScalars (f.app U).hom).mapIso <|
    (Iso.refl _ ⊗ᵢ
        { hom := (pullbackUnitIso f).hom.val.app (.op (f ⁻¹ᵁ U))
          inv := (pullbackUnitIso f).inv.val.app (.op (f ⁻¹ᵁ U))
          hom_inv_id := congrArg (fun q => q.val.app (.op (f ⁻¹ᵁ U)))
            (pullbackUnitIso f).hom_inv_id
          inv_hom_id := congrArg (fun q => q.val.app (.op (f ⁻¹ᵁ U)))
            (pullbackUnitIso f).inv_hom_id }) ≪≫
      ρ_ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem targetIso_hom_tmul (U : Y.Opens)
    (m : ((Scheme.Modules.pushforward f).obj M).val.obj (.op U))
    (r : ((Scheme.Modules.pullback f).obj (O Y)).val.obj
      (.op (f ⁻¹ᵁ U))) :
    (targetIso f M U).hom.hom.toFun (m ⊗ₜ r) =
      (show X.ringCatSheaf.obj.obj (.op (f ⁻¹ᵁ U)) from ConcreteCategory.hom
          ((pullbackUnitIso f).hom.val.app (.op (f ⁻¹ᵁ U))) r) •
        (show M.val.obj (.op (f ⁻¹ᵁ U)) from m) := by
  change
    (ρ_ (M.val.obj (.op (f ⁻¹ᵁ U)))).hom
        ((𝟙 _ ⊗ₘ
          (pullbackUnitIso f).hom.val.app (.op (f ⁻¹ᵁ U))) (m ⊗ₜ r)) =
      _
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  simp only [CategoryTheory.id_apply]

private theorem sourceIso_hom_tmul (U : Y.Opens)
    (m : ((Scheme.Modules.pushforward f).obj M).val.obj (.op U))
    (r : (O Y).val.obj (.op U)) :
    (sourceIso f M U).hom.hom.toFun (m ⊗ₜ r) =
      (show Y.ringCatSheaf.obj.obj (.op U) from r) • m := by
  exact ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem unit_mate (U : Y.Opens)
    (r : (O Y).val.obj (.op U)) :
    (pullbackUnitIso f).hom.val.app (.op (f ⁻¹ᵁ U))
        ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y))
          U).hom r) =
      f.app U r := by
  have h :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  change
    ConcreteCategory.hom
        (((SheafOfModules.pullbackPushforwardAdjunction
            f.toRingCatSheafHom).unit.app
          (SheafOfModules.unit Y.ringCatSheaf) ≫
        (SheafOfModules.pushforward f.toRingCatSheafHom).map
          (SheafOfModules.pullbackObjUnitToUnit
            f.toRingCatSheafHom)).val.app (.op U)) r =
      f.app U r
  rw [h]
  rfl

set_option maxHeartbeats 3000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorFactorApp_conjugation (U : Y.Opens) :
    Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
        f M (O Y) U ≫
        (targetIso f M U).hom =
      (sourceIso f M U).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m r
  let r' :
      ((Scheme.Modules.pullback f).obj (O Y)).val.obj
        (.op (f ⁻¹ᵁ U)) :=
    (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (O Y))
      U).hom r
  change
    (targetIso f M U).hom.hom.toFun
        (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          f M (O Y) U (m ⊗ₜ r)) =
      (sourceIso f M U).hom.hom.toFun (m ⊗ₜ r)
  calc
    _ = (targetIso f M U).hom.hom.toFun (m ⊗ₜ r') := by
      rw [Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp_tmul]
      rfl
    _ = (show X.ringCatSheaf.obj.obj (.op (f ⁻¹ᵁ U)) from ConcreteCategory.hom
          ((pullbackUnitIso f).hom.val.app (.op (f ⁻¹ᵁ U))) r') •
        (show M.val.obj (.op (f ⁻¹ᵁ U)) from m) :=
      targetIso_hom_tmul f M U m r'
    _ = (show X.ringCatSheaf.obj.obj (.op (f ⁻¹ᵁ U)) from f.app U r) •
        (show M.val.obj (.op (f ⁻¹ᵁ U)) from m) := by
      rw [unit_mate f U r]
    _ = (show Y.ringCatSheaf.obj.obj (.op U) from r) • m := rfl
    _ = (sourceIso f M U).hom.hom.toFun (m ⊗ₜ r) :=
      (sourceIso_hom_tmul f M U m r).symm

theorem tensorFactorApp_bijective (U : Y.Opens) :
    Function.Bijective
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
        f M (O Y) U) := by
  let g :=
    Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
      f M (O Y) U
  let eT := targetIso f M U
  letI : IsIso (g ≫ eT.hom) := by
    rw [tensorFactorApp_conjugation f M U]
    infer_instance
  letI : IsIso g := IsIso.of_isIso_comp_right g eT.hom
  change Function.Bijective g.hom.toFun
  exact (asIso g).toLinearEquiv.bijective

end

end Submission.ProjectiveProjectionFormula.Unit
