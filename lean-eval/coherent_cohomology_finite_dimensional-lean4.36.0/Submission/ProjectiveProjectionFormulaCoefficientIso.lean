import Submission.ProjectiveProjectionFormulaFactors

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite

namespace Submission.ProjectiveProjectionFormula.CoefficientIso

noncomputable section

variable {X Y : Scheme.{0}} (i : X ⟶ Y) (M : X.Modules)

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

noncomputable def pullbackComponentIso {O O' : Y.Modules}
    (e : O ≅ O') (U : Y.Opens) :
    ((Scheme.Modules.pullback i).obj O).val.obj (.op (i ⁻¹ᵁ U)) ≅
      ((Scheme.Modules.pullback i).obj O').val.obj (.op (i ⁻¹ᵁ U)) where
  hom := ((Scheme.Modules.pullback i).map e.hom).val.app (.op (i ⁻¹ᵁ U))
  inv := ((Scheme.Modules.pullback i).map e.inv).val.app (.op (i ⁻¹ᵁ U))
  hom_inv_id :=
    congrArg (fun q => q.val.app (.op (i ⁻¹ᵁ U)))
      ((Scheme.Modules.pullback i).mapIso e).hom_inv_id
  inv_hom_id :=
    congrArg (fun q => q.val.app (.op (i ⁻¹ᵁ U)))
      ((Scheme.Modules.pullback i).mapIso e).inv_hom_id

noncomputable def sourceIso {O O' : Y.Modules}
    (e : O ≅ O') (U : Y.Opens) :
    (((Scheme.Modules.pushforward i).obj M).val.obj (.op U) ⊗
      O.val.obj (.op U)) ≅
      (((Scheme.Modules.pushforward i).obj M).val.obj (.op U) ⊗
        O'.val.obj (.op U)) :=
  Iso.refl _ ⊗ᵢ
    { hom := e.hom.val.app (.op U)
      inv := e.inv.val.app (.op U)
      hom_inv_id := congrArg (fun q => q.val.app (.op U)) e.hom_inv_id
      inv_hom_id := congrArg (fun q => q.val.app (.op U)) e.inv_hom_id }

noncomputable def targetIso {O O' : Y.Modules}
    (e : O ≅ O') (U : Y.Opens) :
    (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf
      i M O).obj (.op U) ≅
      (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf
        i M O').obj (.op U) :=
  (ModuleCat.restrictScalars (i.app U).hom).mapIso <|
    Iso.refl _ ⊗ᵢ pullbackComponentIso i e U

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sourceIso_hom_tmul {O O' : Y.Modules}
    (e : O ≅ O') (U : Y.Opens)
    (m : ((Scheme.Modules.pushforward i).obj M).val.obj (.op U))
    (t : O.val.obj (.op U)) :
    (sourceIso i M e U).hom.hom.toFun (m ⊗ₜ t) =
      m ⊗ₜ (e.hom.val.app (.op U)).hom t := by
  change
    ((𝟙 _ ⊗ₘ e.hom.val.app (.op U)) (m ⊗ₜ t)) =
      m ⊗ₜ (e.hom.val.app (.op U)).hom t
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma targetIso_hom_tmul {O O' : Y.Modules}
    (e : O ≅ O') (U : Y.Opens)
    (m : ((Scheme.Modules.pushforward i).obj M).val.obj (.op U))
    (t : ((Scheme.Modules.pullback i).obj O).val.obj
      (.op (i ⁻¹ᵁ U))) :
    (targetIso i M e U).hom.hom.toFun (m ⊗ₜ t) =
      (show M.val.obj (.op (i ⁻¹ᵁ U)) from m) ⊗ₜ
        (((Scheme.Modules.pullback i).map e.hom).val.app
          (.op (i ⁻¹ᵁ U))).hom t := by
  change
    ((𝟙 _ ⊗ₘ
      ((Scheme.Modules.pullback i).map e.hom).val.app
        (.op (i ⁻¹ᵁ U)))
      ((show M.val.obj (.op (i ⁻¹ᵁ U)) from m) ⊗ₜ t)) =
      (show M.val.obj (.op (i ⁻¹ᵁ U)) from m) ⊗ₜ
        (((Scheme.Modules.pullback i).map e.hom).val.app
          (.op (i ⁻¹ᵁ U))).hom t
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem square {O O' : Y.Modules} (e : O ≅ O') (U : Y.Opens) :
    (sourceIso i M e U).hom ≫
        Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          i M O' U =
      Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          i M O U ≫
        (targetIso i M e U).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m t
  let η := Scheme.Modules.pullbackPushforwardAdjunction i
  let ηO := η.unit.app O
  let ηO' := η.unit.app O'
  let tX :
      ((Scheme.Modules.pullback i).obj O).val.obj (.op (i ⁻¹ᵁ U)) :=
    (Scheme.Modules.Hom.app ηO U).hom t
  let mX : M.val.obj (.op (i ⁻¹ᵁ U)) := m
  let et : O'.val.obj (.op U) := (e.hom.val.app (.op U)).hom t
  let etX :
      ((Scheme.Modules.pullback i).obj O').val.obj (.op (i ⁻¹ᵁ U)) :=
    (Scheme.Modules.Hom.app ηO' U).hom et
  let mapped :
      ((Scheme.Modules.pullback i).obj O').val.obj (.op (i ⁻¹ᵁ U)) :=
    (((Scheme.Modules.pullback i).map e.hom).val.app
      (.op (i ⁻¹ᵁ U))).hom tX
  have hη := η.unit.naturality e.hom
  have hηU :
      etX = mapped := by
    have hηU' :=
      congrArg (fun q => (Scheme.Modules.Hom.app q U).hom t) hη
    change etX = mapped at hηU'
    exact hηU'
  calc
    ((Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
      i M O' U).hom
        ((sourceIso i M e U).hom.hom.toFun (m ⊗ₜ t))) =
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
        i M O' U).hom (m ⊗ₜ et) := by
        rw [sourceIso_hom_tmul]
    _ = (show
        (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf i M O').obj (.op U) from
        (show
          (Submission.ProjectiveProjectionFormulaFactors.pullbackTensorPresheaf i M O').obj
              (.op (i ⁻¹ᵁ U)) from
          mX ⊗ₜ etX)) := by
        rw [Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp_tmul]
    _ = (show
        (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf i M O').obj (.op U) from
        (show
          (Submission.ProjectiveProjectionFormulaFactors.pullbackTensorPresheaf i M O').obj
              (.op (i ⁻¹ᵁ U)) from
          mX ⊗ₜ mapped)) := by
        exact congrArg
          (fun z =>
            (show
              (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf i M O').obj (.op U) from
              (show
                (Submission.ProjectiveProjectionFormulaFactors.pullbackTensorPresheaf i M O').obj
                    (.op (i ⁻¹ᵁ U)) from
                mX ⊗ₜ z)))
          hηU
    _ = (targetIso i M e U).hom.hom.toFun
        (show
          (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf i M O).obj (.op U) from
          (show
            (Submission.ProjectiveProjectionFormulaFactors.pullbackTensorPresheaf i M O).obj
              (.op (i ⁻¹ᵁ U)) from
            mX ⊗ₜ tX)) := by
        have htarget := targetIso_hom_tmul i M e U m tX
        change
          (targetIso i M e U).hom.hom.toFun
              (show
                (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf
                  i M O).obj (.op U) from
                (show
                  (Submission.ProjectiveProjectionFormulaFactors.pullbackTensorPresheaf
                    i M O).obj (.op (i ⁻¹ᵁ U)) from
                  mX ⊗ₜ tX)) =
            (show
              (Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf
                i M O').obj (.op U) from
              (show
                (Submission.ProjectiveProjectionFormulaFactors.pullbackTensorPresheaf
                  i M O').obj (.op (i ⁻¹ᵁ U)) from
                mX ⊗ₜ mapped)) at htarget
        exact htarget.symm
    _ = (targetIso i M e U).hom.hom.toFun
        ((Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          i M O U).hom (m ⊗ₜ t)) := by
        rw [Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp_tmul]

theorem tensorFactorApp_bijective_iff {O O' : Y.Modules}
    (e : O ≅ O') (U : Y.Opens) :
    Function.Bijective
        (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          i M O U) ↔
      Function.Bijective
        (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          i M O' U) := by
  let f :=
    Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
      i M O U
  let g :=
    Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
      i M O' U
  let s := sourceIso i M e U
  let t := targetIso i M e U
  have hsq : s.hom ≫ g = f ≫ t.hom := square i M e U
  have hfun :
      (fun x => g.hom.toFun (s.hom.hom.toFun x)) =
        fun x => t.hom.hom.toFun (f.hom.toFun x) := by
    funext x
    exact congrArg (fun q => q.hom.toFun x) hsq
  constructor
  · intro hf
    have htf :
        Function.Bijective
          (fun x => t.hom.hom.toFun (f.hom.toFun x)) :=
      Function.Bijective.comp t.toLinearEquiv.bijective hf
    have hgs :
        Function.Bijective
          (fun x => g.hom.toFun (s.hom.hom.toFun x)) := by
      rw [hfun]
      exact htf
    exact (Function.Bijective.of_comp_iff g.hom.toFun
      s.toLinearEquiv.bijective).mp hgs
  · intro hg
    have hgs :
        Function.Bijective
          (fun x => g.hom.toFun (s.hom.hom.toFun x)) :=
      Function.Bijective.comp hg s.toLinearEquiv.bijective
    have htf :
        Function.Bijective
          (fun x => t.hom.hom.toFun (f.hom.toFun x)) := by
      rw [← hfun]
      exact hgs
    exact (Function.Bijective.of_comp_iff'
      t.toLinearEquiv.bijective f.hom.toFun).mp htf

end

end Submission.ProjectiveProjectionFormula.CoefficientIso
