import Submission.ProjectiveProjectionFormulaLocal
import Submission.ClosedPushforwardLocallyBijective

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormulaFactors

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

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

noncomputable def pullbackTensorPresheaf :
    X.PresheafOfModules :=
  M.val ⊗ ((Scheme.Modules.pullback i).obj O).val

noncomputable def pushedPullbackTensorPresheaf :
    Y.PresheafOfModules :=
  (PresheafOfModules.pushforward i.toRingCatSheafHom.hom).obj
    (pullbackTensorPresheaf i M O)

noncomputable def sheafificationFactor :
    pushedPullbackTensorPresheaf i M O ⟶
      (Submission.ProjectiveProjectionFormula.projectionTarget i M O).val :=
  (PresheafOfModules.pushforward i.toRingCatSheafHom.hom).map
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).unit.app
        (pullbackTensorPresheaf i M O))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sheafificationFactor_app (U : Y.Opens)
    (z : (pushedPullbackTensorPresheaf i M O).obj (.op U)) :
    (sheafificationFactor i M O).app (.op U) z =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.obj)).unit.app
          (pullbackTensorPresheaf i M O)).app
            (.op (i ⁻¹ᵁ U)) z := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
noncomputable def tensorFactorApp (U : Y.Opens) :
    (((Scheme.Modules.pushforward i).obj M).val.obj (.op U) ⊗
      O.val.obj (.op U)) ⟶
      (pushedPullbackTensorPresheaf i M O).obj (.op U) := by
  let V := i ⁻¹ᵁ U
  let L := (Scheme.Modules.pullback i).obj O
  let ηO := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O
  let φ (m : ((Scheme.Modules.pushforward i).obj M).val.obj (.op U))
      (t : O.val.obj (.op U)) :
      (pushedPullbackTensorPresheaf i M O).obj (.op U) := by
    let mX : M.val.obj (.op V) := m
    let tX : L.val.obj (.op V) :=
      (Scheme.Modules.Hom.app ηO U).hom t
    exact (show (pullbackTensorPresheaf i M O).obj (.op V) from
      mX ⊗ₜ tX)
  refine ModuleCat.MonoidalCategory.tensorLift φ ?_ ?_ ?_ ?_
  · intro m m' t
    let mX : M.val.obj (.op V) := m
    let mX' : M.val.obj (.op V) := m'
    let tX : L.val.obj (.op V) :=
      (Scheme.Modules.Hom.app ηO U).hom t
    let cast :
        (pullbackTensorPresheaf i M O).obj (.op V) →
          (pushedPullbackTensorPresheaf i M O).obj (.op U) :=
      fun z => z
    calc
      φ (m + m') t = cast ((mX + mX') ⊗ₜ tX) := rfl
      _ = cast (mX ⊗ₜ tX + mX' ⊗ₜ tX) := by
        apply congrArg cast
        rw [TensorProduct.add_tmul]
      _ = φ m t + φ m' t := rfl
  · intro a m t
    let b : X.sheaf.obj.obj (.op V) :=
      i.app U a
    let mX : M.val.obj (.op V) := m
    let tX : L.val.obj (.op V) :=
      (Scheme.Modules.Hom.app ηO U).hom t
    let cast :
        (pullbackTensorPresheaf i M O).obj (.op V) →
          (pushedPullbackTensorPresheaf i M O).obj (.op U) :=
      fun z => z
    calc
      φ (a • m) t = cast ((b • mX) ⊗ₜ tX) := rfl
      _ = cast (b • (mX ⊗ₜ tX)) := by
        apply congrArg cast
        rw [TensorProduct.smul_tmul']
      _ = a • φ m t := rfl
  · intro m t t'
    let mX : M.val.obj (.op V) := m
    let ηOU := Scheme.Modules.Hom.app ηO U
    let tX : L.val.obj (.op V) :=
      ηOU.hom t
    let tX' : L.val.obj (.op V) :=
      ηOU.hom t'
    let cast :
        (pullbackTensorPresheaf i M O).obj (.op V) →
          (pushedPullbackTensorPresheaf i M O).obj (.op U) :=
      fun z => z
    calc
      φ m (t + t') = cast (mX ⊗ₜ ηOU.hom (t + t')) := rfl
      _ = cast (mX ⊗ₜ (tX + tX')) := by
        apply congrArg (fun z => cast (mX ⊗ₜ z))
        exact ηOU.hom.map_add t t'
      _ = cast (mX ⊗ₜ tX + mX ⊗ₜ tX') := by
        apply congrArg cast
        rw [TensorProduct.tmul_add]
      _ = φ m t + φ m t' := rfl
  · intro a m t
    let b : X.sheaf.obj.obj (.op V) :=
      i.app U a
    let mX : M.val.obj (.op V) := m
    let ηOU := Scheme.Modules.Hom.app ηO U
    let tX : L.val.obj (.op V) :=
      ηOU.hom t
    have ht : ηOU.hom (a • t) = b • tX :=
      Scheme.Modules.Hom.app_smul ηO a t
    let cast :
        (pullbackTensorPresheaf i M O).obj (.op V) →
          (pushedPullbackTensorPresheaf i M O).obj (.op U) :=
      fun z => z
    calc
      φ m (a • t) = cast (mX ⊗ₜ ηOU.hom (a • t)) := rfl
      _ = cast (mX ⊗ₜ (b • tX)) := by rw [ht]
      _ = cast (b • (mX ⊗ₜ tX)) := by
        apply congrArg cast
        rw [TensorProduct.tmul_smul]
      _ = a • φ m t := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma tensorFactorApp_tmul (U : Y.Opens)
    (m : ((Scheme.Modules.pushforward i).obj M).val.obj (.op U))
    (t : O.val.obj (.op U)) :
    (tensorFactorApp i M O U).hom (m ⊗ₜ t) =
      (show (pushedPullbackTensorPresheaf i M O).obj (.op U) from
        (show (pullbackTensorPresheaf i M O).obj
            (.op (i ⁻¹ᵁ U)) from
          (m : M.val.obj (.op (i ⁻¹ᵁ U))) ⊗ₜ
            (Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O)
              U).hom t)) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def tensorFactor :
    ((Scheme.Modules.pushforward i).obj M).val ⊗ O.val ⟶
      pushedPullbackTensorPresheaf i M O := by
  let ηO := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O
  refine
    { app := fun U => tensorFactorApp i M O U.unop
      naturality := ?_ }
  intro U V f
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m t
  let k : (.op (i ⁻¹ᵁ U.unop) : X.Opensᵒᵖ) ⟶
      .op (i ⁻¹ᵁ V.unop) :=
    ((Opens.map i.base).map f.unop).op
  let mU : M.val.obj (.op (i ⁻¹ᵁ U.unop)) := m
  let tU : ((Scheme.Modules.pullback i).obj O).val.obj
      (.op (i ⁻¹ᵁ U.unop)) :=
    (Scheme.Modules.Hom.app ηO U.unop).hom t
  have hm :
      (((Scheme.Modules.pushforward i).obj M).val.map f m :
          M.val.obj (.op (i ⁻¹ᵁ V.unop))) =
        M.val.map k mU := rfl
  have ht :
      (Scheme.Modules.Hom.app ηO V.unop).hom (O.val.map f t) =
        ((Scheme.Modules.pullback i).obj O).val.map k tU := by
    exact congrArg (fun h => h t) (ηO.mapPresheaf.naturality f)
  let mV : ((Scheme.Modules.pushforward i).obj M).val.obj V :=
    ((Scheme.Modules.pushforward i).obj M).val.map f m
  let tV : O.val.obj V := O.val.map f t
  let mK : M.val.obj (.op (i ⁻¹ᵁ V.unop)) :=
    M.val.map k mU
  let tK : ((Scheme.Modules.pullback i).obj O).val.obj
      (.op (i ⁻¹ᵁ V.unop)) :=
    ((Scheme.Modules.pullback i).obj O).val.map k tU
  have hsource :
      ((((Scheme.Modules.pushforward i).obj M).val ⊗ O.val).map f).hom
          (m ⊗ₜ t) =
        (show
          (((Scheme.Modules.pushforward i).obj M).val ⊗ O.val).obj V from
          mV ⊗ₜ tV) := by
    rfl
  have htarget :
      (pushedPullbackTensorPresheaf i M O).map f
          (show (pushedPullbackTensorPresheaf i M O).obj U from
            (show (pullbackTensorPresheaf i M O).obj
                (.op (i ⁻¹ᵁ U.unop)) from
              mU ⊗ₜ tU)) =
        (show (pushedPullbackTensorPresheaf i M O).obj V from
            (show (pullbackTensorPresheaf i M O).obj
              (.op (i ⁻¹ᵁ V.unop)) from
            mK ⊗ₜ tK)) := by
    rfl
  have hmt :
      (show (pullbackTensorPresheaf i M O).obj
          (.op (i ⁻¹ᵁ V.unop)) from
        (mV : M.val.obj (.op (i ⁻¹ᵁ V.unop))) ⊗ₜ
          (Scheme.Modules.Hom.app ηO V.unop).hom tV) =
      (show (pullbackTensorPresheaf i M O).obj
          (.op (i ⁻¹ᵁ V.unop)) from
        mK ⊗ₜ tK) := by
    let μ :
        M.val.obj (.op (i ⁻¹ᵁ V.unop)) →
          ((Scheme.Modules.pullback i).obj O).val.obj
            (.op (i ⁻¹ᵁ V.unop)) →
          (pullbackTensorPresheaf i M O).obj
            (.op (i ⁻¹ᵁ V.unop)) :=
      fun a b => a ⊗ₜ b
    exact congrArg₂ μ hm ht
  calc
    (tensorFactorApp i M O V.unop).hom
        (((((Scheme.Modules.pushforward i).obj M).val ⊗ O.val).map f).hom
          (m ⊗ₜ t)) =
      (tensorFactorApp i M O V.unop).hom (mV ⊗ₜ tV) :=
        congrArg (tensorFactorApp i M O V.unop).hom hsource
    _ = (show (pushedPullbackTensorPresheaf i M O).obj V from
          (show (pullbackTensorPresheaf i M O).obj
              (.op (i ⁻¹ᵁ V.unop)) from
            (mV : M.val.obj (.op (i ⁻¹ᵁ V.unop))) ⊗ₜ
              (Scheme.Modules.Hom.app ηO V.unop).hom tV)) :=
        tensorFactorApp_tmul i M O V.unop mV tV
    _ = (show (pushedPullbackTensorPresheaf i M O).obj V from
          (show (pullbackTensorPresheaf i M O).obj
              (.op (i ⁻¹ᵁ V.unop)) from
            mK ⊗ₜ tK)) :=
        congrArg
          (fun z : (pullbackTensorPresheaf i M O).obj
              (.op (i ⁻¹ᵁ V.unop)) =>
            (show (pushedPullbackTensorPresheaf i M O).obj V from z))
          hmt
    _ = (pushedPullbackTensorPresheaf i M O).map f
          (show (pushedPullbackTensorPresheaf i M O).obj U from
            (show (pullbackTensorPresheaf i M O).obj
                (.op (i ⁻¹ᵁ U.unop)) from
              mU ⊗ₜ tU)) := htarget.symm
    _ = (pushedPullbackTensorPresheaf i M O).map f
          ((tensorFactorApp i M O U.unop).hom (m ⊗ₜ t)) := by
        rw [tensorFactorApp_tmul]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectionRaw_factorization :
    tensorFactor i M O ≫ sheafificationFactor i M O =
      Submission.ProjectiveProjectionFormula.projectionRaw i M O := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m t
  calc
    ((tensorFactor i M O ≫ sheafificationFactor i M O).app U).hom
        (m ⊗ₜ t) =
      (sheafificationFactor i M O).app U
        ((tensorFactorApp i M O U.unop).hom (m ⊗ₜ t)) := rfl
    _ = (sheafificationFactor i M O).app U
        (show (pushedPullbackTensorPresheaf i M O).obj U from
          (show (pullbackTensorPresheaf i M O).obj
              (.op (i ⁻¹ᵁ U.unop)) from
            (m : M.val.obj (.op (i ⁻¹ᵁ U.unop))) ⊗ₜ
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O)
                U.unop).hom t)) := by
      rw [tensorFactorApp_tmul]
    _ = (Submission.ProjectiveProjectionFormula.projectionApp
        i M O U.unop).hom (m ⊗ₜ t) := by
      rw [Submission.ProjectiveProjectionFormula.projectionApp_tmul]
      exact sheafificationFactor_app i M O U.unop _
    _ = ((Submission.ProjectiveProjectionFormula.projectionRaw
        i M O).app U).hom (m ⊗ₜ t) := rfl

private theorem tensorSubsingleton_of_left {R A B : Type*}
    [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Subsingleton A] :
    Subsingleton (TensorProduct R A B) := by
  constructor
  intro x y
  suffices hzero : ∀ z : TensorProduct R A B, z = 0 by
    rw [hzero x, hzero y]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b =>
      rw [show a = 0 from Subsingleton.elim _ _]
      exact TensorProduct.zero_tmul A b
  | add x y hx hy =>
      rw [hx, hy, add_zero]

theorem sheafificationFactor_isLocallyInjective [IsClosedImmersion i] :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology Y)
      (sheafificationFactor i M O) := by
  let η := (PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).unit.app
        (pullbackTensorPresheaf i M O)
  haveI hη : PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology X) η := by
    change Presheaf.IsLocallyInjective
      (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj
          (pullbackTensorPresheaf i M O)))
    infer_instance
  letI : Subsingleton (M.val.obj (.op (⊥ : X.Opens))) := by
    change Subsingleton (M.sheaf.obj.obj (.op (⊥ : X.Opens)))
    exact AddCommGrpCat.subsingleton_of_isZero
      M.sheaf.isTerminalOfEmpty.isZero
  letI : Subsingleton
      ((pullbackTensorPresheaf i M O).obj (.op (⊥ : X.Opens))) := by
    change Subsingleton
      (TensorProduct
        (X.sheaf.obj.obj (.op (⊥ : X.Opens)))
        (M.val.obj (.op (⊥ : X.Opens)))
        (((Scheme.Modules.pullback i).obj O).val.obj
          (.op (⊥ : X.Opens))))
    exact tensorSubsingleton_of_left
  letI : Subsingleton
      ((((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj
        (pullbackTensorPresheaf i M O))).obj (.op (⊥ : X.Opens))) := by
    change Subsingleton
      ((pullbackTensorPresheaf i M O).obj (.op (⊥ : X.Opens)))
    infer_instance
  letI : Subsingleton
      ((((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj
        ((𝟭 (PresheafOfModules X.ringCatSheaf.obj)).obj
          (pullbackTensorPresheaf i M O)))).obj
            (.op (⊥ : X.Opens))) := by
    change Subsingleton
      ((pullbackTensorPresheaf i M O).obj (.op (⊥ : X.Opens)))
    infer_instance
  change Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y)
    ((TopCat.Presheaf.pushforward AddCommGrpCat i.base).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map η))
  apply
    Submission.ClosedPushforwardLocallyBijective.pushforward_isLocallyInjective
      i.base i.isClosedEmbedding

theorem sheafificationFactor_isLocallySurjective [IsClosedImmersion i] :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology Y)
      (sheafificationFactor i M O) := by
  let e : X.ringCatSheaf.obj ⟶ X.ringCatSheaf.obj := 𝟙 _
  let η := (PresheafOfModules.sheafificationAdjunction e).unit.app
    (pullbackTensorPresheaf i M O)
  haveI hη : PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology X) η := by
    change Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj
          (pullbackTensorPresheaf i M O)))
    infer_instance
  let S :=
    (PresheafOfModules.sheafification e).obj
      (pullbackTensorPresheaf i M O)
  letI : Subsingleton (S.val.obj (.op (⊥ : X.Opens))) := by
    let Sad : TopCat.Sheaf AddCommGrpCat X :=
      ⟨S.val.presheaf, S.isSheaf⟩
    change Subsingleton (Sad.obj.obj (.op (⊥ : X.Opens)))
    exact AddCommGrpCat.subsingleton_of_isZero
      Sad.isTerminalOfEmpty.isZero
  letI : Subsingleton
      ((((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj
        S.val)).obj (.op (⊥ : X.Opens))) := by
    change Subsingleton (S.val.obj (.op (⊥ : X.Opens)))
    infer_instance
  let T := (PresheafOfModules.restrictScalars e).obj S.val
  letI : Subsingleton
      ((((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj T)).obj
        (.op (⊥ : X.Opens))) := by
    change Subsingleton (S.val.obj (.op (⊥ : X.Opens)))
    infer_instance
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules X.ringCatSheaf.obj :=
    PresheafOfModules.sheafification e ⋙
      SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars e
  let C := F.obj (pullbackTensorPresheaf i M O)
  letI : Subsingleton
      ((((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj C)).obj
        (.op (⊥ : X.Opens))) := by
    change Subsingleton (S.val.obj (.op (⊥ : X.Opens)))
    infer_instance
  change Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y)
    ((TopCat.Presheaf.pushforward AddCommGrpCat i.base).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map η))
  apply
    Submission.ClosedPushforwardLocallyBijective.pushforward_isLocallySurjective
      i.base i.isClosedEmbedding

end

end Submission.ProjectiveProjectionFormulaFactors
