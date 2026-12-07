import Submission.ProjectiveTwistBaseChange
import Submission.ProjectiveSerreLocal
import Submission.LocallyBijectiveSheafIso

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormula

noncomputable section

variable {X Y : Scheme.{0}} (i : X ⟶ Y)
variable (M : X.Modules) (O : Y.Modules)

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

noncomputable local instance (Z : Scheme.{0}) :
    MonoidalCategory Z.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := Z.sheaf.obj)

noncomputable def sourceTensor :
    X.Modules :=
  Submission.ProjectiveSerre.tensor M
    ((Scheme.Modules.pullback i).obj O)

noncomputable def targetTensor :
    Y.Modules :=
  Submission.ProjectiveSerre.tensor
    ((Scheme.Modules.pushforward i).obj M) O

noncomputable def projectionTarget :
    Y.Modules :=
  (Scheme.Modules.pushforward i).obj (sourceTensor i M O)

set_option maxHeartbeats 1600000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def projectionApp (U : Y.Opens) :
    (((Scheme.Modules.pushforward i).obj M).val.obj (.op U) ⊗
      O.val.obj (.op U)) ⟶
      ((projectionTarget i M O).val.obj (.op U)) := by
  let L := (Scheme.Modules.pullback i).obj O
  let raw := M.val ⊗ L.val
  let ηT :=
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).unit.app raw
  let ηO := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O
  let V := i ⁻¹ᵁ U
  let φ (m : ((Scheme.Modules.pushforward i).obj M).val.obj (.op U))
      (t : O.val.obj (.op U)) :
      (projectionTarget i M O).val.obj (.op U) := by
    let mX : M.val.obj (.op V) := m
    let tX : L.val.obj (.op V) := ηO.app U t
    let z := ηT.app (.op V) (mX ⊗ₜ tX)
    exact z
  refine ModuleCat.MonoidalCategory.tensorLift φ ?_ ?_ ?_ ?_
  · intro m m' t
    dsimp [φ]
    let ηTV := ηT.app (.op V)
    let ηOU := Scheme.Modules.Hom.app ηO U
    let mX : M.val.obj (.op V) := m
    let mX' : M.val.obj (.op V) := m'
    let tX : L.val.obj (.op V) := ηOU.hom t
    change ηTV.hom ((mX + mX') ⊗ₜ tX) =
      ηTV.hom (mX ⊗ₜ tX) + ηTV.hom (mX' ⊗ₜ tX)
    calc
      ηTV.hom ((mX + mX') ⊗ₜ tX) =
          ηTV.hom (mX ⊗ₜ tX + mX' ⊗ₜ tX) := by
              rw [TensorProduct.add_tmul]
      _ = ηTV.hom (mX ⊗ₜ tX) + ηTV.hom (mX' ⊗ₜ tX) := by
              exact ηTV.hom.map_add _ _
  · intro a m t
    dsimp [φ]
    let ηTV := ηT.app (.op V)
    let ηOU := Scheme.Modules.Hom.app ηO U
    let b : X.sheaf.obj.obj (.op V) :=
      i.app U a
    let mX : M.val.obj (.op V) := m
    let tX : L.val.obj (.op V) := ηOU.hom t
    change ηTV.hom ((b • mX) ⊗ₜ tX) =
      b • ηTV.hom (mX ⊗ₜ tX)
    calc
      ηTV.hom ((b • mX) ⊗ₜ tX) =
          ηTV.hom (b • (mX ⊗ₜ tX)) := by
            rw [TensorProduct.smul_tmul']
      _ = b • ηTV.hom (mX ⊗ₜ tX) := by
            exact ηTV.hom.map_smul b (mX ⊗ₜ tX)
  · intro m t t'
    dsimp [φ]
    let ηTV := ηT.app (.op V)
    let ηOU := Scheme.Modules.Hom.app ηO U
    let mX : M.val.obj (.op V) := m
    let tX : L.val.obj (.op V) := ηOU.hom t
    let tX' : L.val.obj (.op V) := ηOU.hom t'
    change ηTV.hom (mX ⊗ₜ ηOU.hom (t + t')) =
      ηTV.hom (mX ⊗ₜ tX) + ηTV.hom (mX ⊗ₜ tX')
    calc
      ηTV.hom (mX ⊗ₜ ηOU.hom (t + t')) =
          ηTV.hom (mX ⊗ₜ (tX + tX')) := by
            rw [ηOU.hom.map_add]
      _ = ηTV.hom (mX ⊗ₜ tX + mX ⊗ₜ tX') := by
              rw [TensorProduct.tmul_add]
      _ = ηTV.hom (mX ⊗ₜ tX) + ηTV.hom (mX ⊗ₜ tX') := by
              exact ηTV.hom.map_add _ _
  · intro a m t
    dsimp [φ]
    let ηTV := ηT.app (.op V)
    let ηOU := Scheme.Modules.Hom.app ηO U
    let b : X.sheaf.obj.obj (.op V) :=
      i.app U a
    let mX : M.val.obj (.op V) := m
    let tX : L.val.obj (.op V) := ηOU.hom t
    have ht :
        ηOU.hom (a • t) = b • tX := by
      exact Scheme.Modules.Hom.app_smul ηO a t
    change ηTV.hom (mX ⊗ₜ ηOU.hom (a • t)) =
      b • ηTV.hom (mX ⊗ₜ tX)
    calc
      ηTV.hom (mX ⊗ₜ ηOU.hom (a • t)) =
          ηTV.hom (mX ⊗ₜ (b • tX)) := by
            rw [ht]
      _ = ηTV.hom (b • (mX ⊗ₜ tX)) := by
            rw [TensorProduct.tmul_smul]
      _ = b • ηTV.hom (mX ⊗ₜ tX) := by
            exact ηTV.hom.map_smul b (mX ⊗ₜ tX)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option synthInstance.maxHeartbeats 200000 in
lemma projectionApp_tmul (U : Y.Opens)
    (m : ((Scheme.Modules.pushforward i).obj M).val.obj (.op U))
    (t : O.val.obj (.op U)) :
    (projectionApp i M O U).hom (m ⊗ₜ t) =
      let V := i ⁻¹ᵁ U
      let L := (Scheme.Modules.pullback i).obj O
      let raw := M.val ⊗ L.val
      let ηT :=
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.obj)).unit.app raw
      let ηO := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O
      let mX : M.val.obj (.op V) := m
      let tX : L.val.obj (.op V) :=
        (Scheme.Modules.Hom.app ηO U).hom t
      (ηT.app (.op V)).hom (mX ⊗ₜ tX) := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def projectionRaw :
    (((Scheme.Modules.pushforward i).obj M).val ⊗ O.val) ⟶
      (projectionTarget i M O).val := by
  refine
    { app := fun U => projectionApp i M O U.unop
      naturality := ?_ }
  intro U V f
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m t
  simp only [ConcreteCategory.comp_apply]
  let mV : PresheafOfModulesOfCommRing.obj ((Scheme.Modules.pushforward i).obj M).val V :=
    ((Scheme.Modules.pushforward i).obj M).val.map f m
  let tV : PresheafOfModulesOfCommRing.obj O.val V := O.val.map f t
  have hsource :
      ((((Scheme.Modules.pushforward i).obj M).val ⊗ O.val).map f).hom
          (m ⊗ₜ t) =
        mV ⊗ₜ tV := by
    exact PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul f m t
  let outer :=
    ConcreteCategory.hom
      ((ModuleCat.restrictScalars
        (Y.ringCatSheaf.obj.map f).hom).map
          (projectionApp i M O V.unop))
  calc
    outer
        (((((Scheme.Modules.pushforward i).obj M).val ⊗ O.val).map f).hom
          (m ⊗ₜ t)) =
      outer (mV ⊗ₜ tV) := congrArg outer hsource
    _ = (projectionApp i M O V.unop).hom (mV ⊗ₜ tV) := rfl
    _ = ((projectionTarget i M O).val.map f).hom
        ((projectionApp i M O U.unop).hom (m ⊗ₜ t)) := by
      rw [projectionApp_tmul, projectionApp_tmul]
      let UY := U.unop
      let VY := V.unop
      let UX := i ⁻¹ᵁ UY
      let VX := i ⁻¹ᵁ VY
      let L := (Scheme.Modules.pullback i).obj O
      let raw := M.val ⊗ L.val
      let F :=
        (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj) ⋙
          SheafOfModules.forget X.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars
            (𝟙 X.ringCatSheaf.obj)).obj raw
      let ηT :=
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.obj)).unit.app raw
      let ηO := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O
      let k : (.op UX : X.Opensᵒᵖ) ⟶ .op VX :=
        ((Opens.map i.base).map f.unop).op
      let mU : PresheafOfModulesOfCommRing.obj M.val (.op UX) := m
      let tU : PresheafOfModulesOfCommRing.obj L.val (.op UX) :=
        (Scheme.Modules.Hom.app ηO UY).hom t
      let mV' : PresheafOfModulesOfCommRing.obj M.val (.op VX) := M.val.map k mU
      let tV' : PresheafOfModulesOfCommRing.obj L.val (.op VX) := L.val.map k tU
      let ηTU := ηT.app (.op UX)
      let ηTV := ηT.app (.op VX)
      change ηTV.hom
          (mV ⊗ₜ ((Scheme.Modules.Hom.app ηO VY).hom tV :
            PresheafOfModulesOfCommRing.obj L.val (.op VX))) =
        (F.map k).hom (ηTU.hom (mU ⊗ₜ tU))
      have ht :
          ((Scheme.Modules.Hom.app ηO VY).hom tV :
            PresheafOfModulesOfCommRing.obj L.val (.op VX)) = tV' := by
        exact congrArg (fun q => q t)
          (ηO.mapPresheaf.naturality f)
      have hm : mV = mV' := by
        exact congrArg (fun q => q m)
          (Scheme.Modules.pushforward_obj_presheaf_map i f.unop)
      rw [hm, ht]
      have hraw :
          raw.map k (mU ⊗ₜ tU) = mV' ⊗ₜ tV' := by
        exact PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul k mU tU
      rw [← hraw]
      exact congrArg (fun q => q (mU ⊗ₜ tU))
        (ηT.naturality k)

noncomputable def projectionHom :
    targetTensor i M O ⟶ projectionTarget i M O := by
  letI : MonoidalCategory Y.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := Y.sheaf.obj)
  let raw := ((Scheme.Modules.pushforward i).obj M).val ⊗ O.val
  let adj :=
    PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)
  exact (adj.homEquiv raw (projectionTarget i M O)).symm
    (projectionRaw i M O)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectionHom_unit :
    letI : MonoidalCategory Y.PresheafOfModules :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := Y.sheaf.obj)
    let raw := ((Scheme.Modules.pushforward i).obj M).val ⊗ O.val
    let adj :=
      PresheafOfModules.sheafificationAdjunction
        (𝟙 Y.ringCatSheaf.obj)
    adj.unit.app raw ≫ (projectionHom i M O).val =
      projectionRaw i M O := by
  letI : MonoidalCategory Y.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := Y.sheaf.obj)
  let raw := ((Scheme.Modules.pushforward i).obj M).val ⊗ O.val
  let adj :=
    PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)
  have h :=
    (adj.homEquiv raw (projectionTarget i M O)).apply_symm_apply
      (projectionRaw i M O)
  rw [Adjunction.homEquiv_unit] at h
  change adj.unit.app raw ≫
      (SheafOfModules.forget Y.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars
          (𝟙 Y.ringCatSheaf.obj)).map
        ((adj.homEquiv raw (projectionTarget i M O)).symm
          (projectionRaw i M O)) =
      projectionRaw i M O
  exact h

end

end Submission.ProjectiveProjectionFormula
