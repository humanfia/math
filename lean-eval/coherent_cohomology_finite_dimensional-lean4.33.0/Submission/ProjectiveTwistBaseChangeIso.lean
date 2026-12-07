import Submission.ProjectiveProjectionFormulaLocalTransfer
import Submission.ProjectiveTwistBaseChange
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Sites.LocalProperties

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.ProjectiveTwistBaseChangeIso

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (d : ℤ) (j : Fin (N + 1))

private theorem unitHom_ext_top
    {S : Scheme.{0}} {M : S.Modules}
    {f g : SheafOfModules.unit S.ringCatSheaf ⟶ M}
    (h :
      (ConcreteCategory.hom (f.val.app (.op ⊤)))
          (1 : Γ(S, ⊤)) =
        (ConcreteCategory.hom (g.val.app (.op ⊤)))
          (1 : Γ(S, ⊤))) :
    f = g := by
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro V
  let k : (.op (⊤ : S.Opens)) ⟶ V := (homOfLE le_top).op
  rw [← PresheafOfModules.sections_property (M.unitHomEquiv f) k,
    ← PresheafOfModules.sections_property (M.unitHomEquiv g) k]
  simp only [SheafOfModules.unitHomEquiv_apply_coe]
  congr 1

private abbrev U :=
  Submission.ProjectiveSpace.standardOpen R N j

private abbrev P :=
  i ⁻¹ᵁ U R N j

private abbrev chart :
    (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j

private abbrev O :
    (Submission.ProjectiveSpace.scheme R N).Modules :=
  Submission.ProjectiveSpace.twist R N d

noncomputable def restrictedToPushforward
    (M : X.Modules)
    (t : O R N d ⟶ (Scheme.Modules.pushforward i).obj M) :
    (O R N d).restrict (U R N j).ι ⟶
      (Scheme.Modules.pushforward (chart R N i j)).obj
        (M.restrict (P R N i j).ι) :=
  (Scheme.Modules.restrictFunctor (U R N j).ι).map t ≫
    (Submission.ModuleBeckChevalley.pushforwardRestrictIso
      i (U R N j)).hom.app M

noncomputable def localAdjoint
    (M : X.Modules)
    (t : O R N d ⟶ (Scheme.Modules.pushforward i).obj M) :
    (Scheme.Modules.pullback (chart R N i j)).obj
        ((O R N d).restrict (U R N j).ι) ⟶
      M.restrict (P R N i j).ι :=
  ((Scheme.Modules.pullbackPushforwardAdjunction
    (chart R N i j)).homEquiv _ _).symm
      (restrictedToPushforward R N i d j M t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localAdjoint_eq
    (M : X.Modules)
    (t : O R N d ⟶ (Scheme.Modules.pushforward i).obj M) :
    (Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
        R N i d j).hom ≫
        (Scheme.Modules.restrictFunctor (P R N i j).ι).map
          (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm t) =
      localAdjoint R N i d j M t := by
  let adjI := Scheme.Modules.pullbackPushforwardAdjunction i
  let adjC :=
    Scheme.Modules.pullbackPushforwardAdjunction (chart R N i j)
  let e :=
    Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
      R N i d j
  let b :=
    (Submission.ModuleBeckChevalley.pushforwardRestrictIso
      i (U R N j)).hom
  let h := (adjI.homEquiv (O R N d) M).symm t
  apply (adjC.homEquiv _ _).injective
  dsimp only [localAdjoint]
  rw [Equiv.apply_symm_apply]
  change
    adjC.homEquiv _ _
        (e.hom ≫
          (Scheme.Modules.restrictFunctor (P R N i j).ι).map h) =
      restrictedToPushforward R N i d j M t
  rw [adjC.homEquiv_naturality_right]
  have he :
      adjC.homEquiv _ _ e.hom =
        (Scheme.Modules.restrictFunctor (U R N j).ι).map
            (adjI.unit.app (O R N d)) ≫
          b.app ((Scheme.Modules.pullback i).obj (O R N d)) := by
    change
      adjC.unit.app ((O R N d).restrict (U R N j).ι) ≫
          (Scheme.Modules.pushforward (chart R N i j)).map e.hom =
        (Scheme.Modules.restrictFunctor (U R N j).ι).map
            (adjI.unit.app (O R N d)) ≫
          b.app ((Scheme.Modules.pullback i).obj (O R N d))
    have hu :=
      Submission.ProjectiveProjectionFormula.LocalTransfer.pullbackRestrict_unit
        R N i d j
    apply (cancel_mono
      ((Scheme.Modules.pushforward (chart R N i j)).map e.inv)).1
    rw [Category.assoc, ← Functor.map_comp]
    simp only [Iso.hom_inv_id]
    exact hu.symm
  rw [he]
  change
    ((Scheme.Modules.restrictFunctor (U R N j).ι).map
          (adjI.unit.app (O R N d)) ≫
        b.app ((Scheme.Modules.pullback i).obj (O R N d))) ≫
      (Scheme.Modules.pushforward (chart R N i j)).map
        ((Scheme.Modules.restrictFunctor (P R N i j).ι).map h) =
    (Scheme.Modules.restrictFunctor (U R N j).ι).map t ≫ b.app M
  have hb :
      b.app ((Scheme.Modules.pullback i).obj (O R N d)) ≫
          (Scheme.Modules.pushforward (chart R N i j)).map
            ((Scheme.Modules.restrictFunctor (P R N i j).ι).map h) =
        (Scheme.Modules.restrictFunctor (U R N j).ι).map
            ((Scheme.Modules.pushforward i).map h) ≫
          b.app M := by
    exact (b.naturality h).symm
  rw [Category.assoc, hb]
  rw [← Category.assoc, ← Functor.map_comp]
  have ht :
      adjI.unit.app (O R N d) ≫
          (Scheme.Modules.pushforward i).map h = t := by
    change adjI.homEquiv (O R N d) M h = t
    exact Equiv.apply_symm_apply _ t
  rw [ht]

namespace Projective

variable (A : Type) [CommRing A] [Algebra R A]

private abbrev globalMap :
    Submission.ProjectiveSpace.scheme A N ⟶
      Submission.ProjectiveSpace.scheme R N :=
  Submission.ProjectiveTwistBaseChange.projectiveMap R A N

private abbrev sourceOpen :=
  Submission.ProjectiveSpace.standardOpen R N j

private abbrev targetOpen :=
  Submission.ProjectiveSpace.standardOpen A N j

private abbrev preimageOpen :=
  globalMap (R := R) (A := A) (N := N) ⁻¹ᵁ
    sourceOpen (R := R) (N := N) (j := j)

noncomputable def preimageIso :
    (preimageOpen (R := R) (A := A) (N := N) (j := j) : Scheme) ≅
      (targetOpen (A := A) (N := N) (j := j) : Scheme) :=
  (Submission.ProjectiveSpace.scheme A N).isoOfEq
    (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
      N (algebraMap R A) j)

@[reassoc]
lemma preimageIso_hom_ι :
    (preimageIso (R := R) (A := A) (N := N) (j := j)).hom ≫
        (targetOpen (A := A) (N := N) (j := j)).ι =
      (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι := by
  exact Scheme.isoOfEq_hom_ι
    (Submission.ProjectiveSpace.scheme A N)
    (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
      N (algebraMap R A) j)

noncomputable def targetPullbackRestrictIso (d : ℤ) :
    (Scheme.Modules.pullback
      (preimageIso (R := R) (A := A) (N := N) (j := j)).hom).obj
        ((Submission.ProjectiveSpace.twist A N d).restrict
          (targetOpen (A := A) (N := N) (j := j)).ι) ≅
      (Submission.ProjectiveSpace.twist A N d).restrict
        (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι :=
  (Scheme.Modules.pullback
      (preimageIso (R := R) (A := A) (N := N) (j := j)).hom).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (targetOpen (A := A) (N := N) (j := j)).ι).app
          (Submission.ProjectiveSpace.twist A N d)) ≪≫
    (Scheme.Modules.pullbackComp
      (preimageIso (R := R) (A := A) (N := N) (j := j)).hom
      (targetOpen (A := A) (N := N) (j := j)).ι).app
        (Submission.ProjectiveSpace.twist A N d) ≪≫
    (Scheme.Modules.pullbackCongr
      (preimageIso_hom_ι (R := R) (A := A) (N := N) (j := j))).app
        (Submission.ProjectiveSpace.twist A N d) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback
      (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).symm.app
        (Submission.ProjectiveSpace.twist A N d)

private noncomputable def transportedTargetFreeIso
    (U : (Submission.ProjectiveSpace.scheme A N).Opens)
    (hU : U = targetOpen (A := A) (N := N) (j := j))
    (d : ℤ) :
    SheafOfModules.free PUnit ≅
      (Submission.ProjectiveSpace.twist A N d).restrict
        U.ι := by
  subst U
  exact Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso A N d j

noncomputable def targetFreeIso (d : ℤ) :
    SheafOfModules.free PUnit ≅
      (Submission.ProjectiveSpace.twist A N d).restrict
        (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι :=
  transportedTargetFreeIso (A := A) (N := N) (j := j)
    (preimageOpen (R := R) (A := A) (N := N) (j := j))
    (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
      N (algebraMap R A) j) d

private noncomputable def transportedTargetTopSectionsIso
    (U : (Submission.ProjectiveSpace.scheme A N).Opens)
    (hU : U = targetOpen (A := A) (N := N) (j := j))
    (d : ℤ) :
    (forget₂
      (ModuleCat ((U : Scheme).ringCatSheaf.obj.obj (.op ⊤)))
        AddCommGrpCat).obj
        (((Submission.ProjectiveSpace.twist A N d).restrict U.ι).val.obj
          (.op ⊤)) ≅
      (forget₂
        (ModuleCat ((Submission.ProjectiveSpace.scheme A N).ringCatSheaf.obj.obj
          (.op (targetOpen (A := A) (N := N) (j := j))))) AddCommGrpCat).obj
        ((Submission.ProjectiveSpace.twist A N d).val.obj
          (.op (targetOpen (A := A) (N := N) (j := j)))) := by
  exact
    (Submission.ProjectiveSpace.twist A N d).restrictAppIso U.ι ⊤ ≪≫
      (Submission.ProjectiveSpace.twist A N d).presheaf.mapIso
        (eqToIso (U.ι_image_top.trans hU).symm).op

noncomputable def targetTopSectionsIso (d : ℤ) :
    (forget₂
      (ModuleCat ((preimageOpen (R := R) (A := A) (N := N) (j := j) :
        Scheme).ringCatSheaf.obj.obj (.op ⊤))) AddCommGrpCat).obj
        (((Submission.ProjectiveSpace.twist A N d).restrict
          (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).val.obj
            (.op ⊤)) ≅
      (forget₂
        (ModuleCat ((Submission.ProjectiveSpace.scheme A N).ringCatSheaf.obj.obj
          (.op (targetOpen (A := A) (N := N) (j := j))))) AddCommGrpCat).obj
        ((Submission.ProjectiveSpace.twist A N d).val.obj
          (.op (targetOpen (A := A) (N := N) (j := j)))) :=
  transportedTargetTopSectionsIso (A := A) (N := N) (j := j)
    (preimageOpen (R := R) (A := A) (N := N) (j := j))
    (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
      N (algebraMap R A) j) d

private theorem transportedTargetFreeIso_top_generator
    (U : (Submission.ProjectiveSpace.scheme A N).Opens)
    (hU : U = targetOpen (A := A) (N := N) (j := j))
    (d : ℤ) :
    (transportedTargetTopSectionsIso (A := A) (N := N) (j := j) U hU d).hom
        ((transportedTargetFreeIso (A := A) (N := N) (j := j) U hU d).hom.val.app
          (.op ⊤)
          ((SheafOfModules.ιFree PUnit.unit).val.app (.op ⊤)
            (1 : Γ((U : Scheme), ⊤)))) =
      Submission.ProjectiveTwist.generatorSection
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        d (Submission.ProjectiveSpace.coordinate A N j)
        (Submission.ProjectiveSpace.coordinate_mem A N j)
        (le_refl _) := by
  subst U
  convert
    Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso_top_generator
      A N d j using 1
  all_goals
    simp only [transportedTargetTopSectionsIso, transportedTargetFreeIso]
    rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem targetFreeIso_top_generator (d : ℤ) :
    (targetTopSectionsIso (R := R) (A := A) (N := N) (j := j) d).hom
        ((targetFreeIso (R := R) (A := A) (N := N) (j := j) d).hom.val.app
          (.op ⊤)
          ((SheafOfModules.ιFree PUnit.unit).val.app (.op ⊤)
            (1 : Γ((preimageOpen
              (R := R) (A := A) (N := N) (j := j) : Scheme), ⊤)))) =
      Submission.ProjectiveTwist.generatorSection
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        d (Submission.ProjectiveSpace.coordinate A N j)
        (Submission.ProjectiveSpace.coordinate_mem A N j)
        (le_refl _) := by
  exact transportedTargetFreeIso_top_generator (A := A) (N := N) (j := j)
    (preimageOpen (R := R) (A := A) (N := N) (j := j))
    (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
      N (algebraMap R A) j) d

private abbrev chart :
    (preimageOpen (R := R) (A := A) (N := N) (j := j) : Scheme) ⟶
      (sourceOpen (R := R) (N := N) (j := j) : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap
    R N (globalMap (R := R) (A := A) (N := N)) j

noncomputable def localFreeHom (d : ℤ) :
    SheafOfModules.free PUnit ⟶
      (Submission.ProjectiveSpace.twist A N d).restrict
        (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι :=
  (Submission.ProjectiveTwistBaseChange.pullbackFreeIso
      (chart (R := R) (A := A) (N := N) (j := j))).inv ≫
    (Scheme.Modules.pullback
      (chart (R := R) (A := A) (N := N) (j := j))).map
      (Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
        R N d j).hom ≫
    localAdjoint R N (globalMap (R := R) (A := A) (N := N)) d j
      (Submission.ProjectiveSpace.twist A N d)
      (Submission.ProjectiveTwistBaseChange.toPushforward R A N d)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localFreeHom_eq (d : ℤ) :
    localFreeHom (R := R) (A := A) (N := N) (j := j) d =
      (Submission.ProjectiveProjectionFormulaLocal.pullbackTwistRestrictFreeIso
          R N (globalMap (R := R) (A := A) (N := N)) d j).hom ≫
        (Scheme.Modules.restrictFunctor
          (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).map
            (Submission.ProjectiveTwistBaseChange.hom R A N d) := by
  rw [localFreeHom]
  rw [← localAdjoint_eq R N
    (globalMap (R := R) (A := A) (N := N)) d j
    (Submission.ProjectiveSpace.twist A N d)
    (Submission.ProjectiveTwistBaseChange.toPushforward R A N d)]
  rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem pushforward_localFreeHom_generator (d : ℤ) :
    SheafOfModules.pushforwardSections
        (chart (R := R) (A := A) (N := N) (j := j)).toRingCatSheafHom
        (((Submission.ProjectiveSpace.twist A N d).restrict
            (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).freeHomEquiv
          (localFreeHom (R := R) (A := A) (N := N) (j := j) d)
          PUnit.unit) =
      ((Scheme.Modules.pushforward
          (chart (R := R) (A := A) (N := N) (j := j))).obj
        ((Submission.ProjectiveSpace.twist A N d).restrict
          (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι)).unitHomEquiv
        (SheafOfModules.ιFree PUnit.unit ≫
          (Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
            R N d j).hom ≫
          restrictedToPushforward R N
            (globalMap (R := R) (A := A) (N := N)) d j
            (Submission.ProjectiveSpace.twist A N d)
            (Submission.ProjectiveTwistBaseChange.toPushforward R A N d)) := by
  exact
    Submission.ProjectiveTwistBaseChange.pushforward_freeGenerator_pullbackAdjunction
      (chart (R := R) (A := A) (N := N) (j := j))
      (Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso R N d j).hom
      (restrictedToPushforward R N
        (globalMap (R := R) (A := A) (N := N)) d j
        (Submission.ProjectiveSpace.twist A N d)
        (Submission.ProjectiveTwistBaseChange.toPushforward R A N d))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localFreeHom_eq_targetFreeIso (d : ℤ) :
    localFreeHom (R := R) (A := A) (N := N) (j := j) d =
      (targetFreeIso (R := R) (A := A) (N := N) (j := j) d).hom := by
  let e := targetFreeIso (R := R) (A := A) (N := N) (j := j) d
  apply (cancel_mono e.inv).1
  rw [e.hom_inv_id]
  apply
    (SheafOfModules.free PUnit).freeHomEquiv.injective
  funext u
  cases u
  rw [SheafOfModules.freeHomEquiv_comp_apply]
  apply
    (SheafOfModules.bijective_pushforwardSections
      (chart (R := R) (A := A) (N := N) (j := j)).toRingCatSheafHom
      (SheafOfModules.free PUnit)).1
  change
    SheafOfModules.sectionsMap
        ((Scheme.Modules.pushforward
          (chart (R := R) (A := A) (N := N) (j := j))).map e.inv)
        (SheafOfModules.pushforwardSections
          (chart (R := R) (A := A) (N := N) (j := j)).toRingCatSheafHom
          (((Submission.ProjectiveSpace.twist A N d).restrict
              (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).freeHomEquiv
            (localFreeHom (R := R) (A := A) (N := N) (j := j) d)
            PUnit.unit)) =
      SheafOfModules.pushforwardSections
        (chart (R := R) (A := A) (N := N) (j := j)).toRingCatSheafHom
        ((SheafOfModules.free PUnit).unitHomEquiv
          (SheafOfModules.ιFree PUnit.unit))
  rw [pushforward_localFreeHom_generator
    (R := R) (A := A) (N := N) (j := j) d]
  rw [← SheafOfModules.unitHomEquiv_comp_apply]
  rw [SheafOfModules.pushforwardSections_unitHomEquiv]
  congr 1
  apply unitHom_ext_top
  dsimp only [restrictedToPushforward]
  change
    (ConcreteCategory.hom
      (((Scheme.Modules.pushforward
        (chart (R := R) (A := A) (N := N) (j := j))).map e.inv).val.app
          (.op ⊤)))
      ((ConcreteCategory.hom
        (((Submission.ModuleBeckChevalley.pushforwardRestrictIso
          (globalMap (R := R) (A := A) (N := N))
          (sourceOpen (R := R) (N := N) (j := j))).hom.app
            (Submission.ProjectiveSpace.twist A N d)).val.app (.op ⊤)))
        ((ConcreteCategory.hom
          (((Scheme.Modules.restrictFunctor
            (sourceOpen (R := R) (N := N) (j := j)).ι).map
              (Submission.ProjectiveTwistBaseChange.toPushforward
                R A N d)).val.app (.op ⊤)))
          ((ConcreteCategory.hom
            ((Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
              R N d j).hom.val.app (.op ⊤)))
            ((ConcreteCategory.hom
              ((SheafOfModules.ιFree PUnit.unit).val.app (.op ⊤)))
                (1 : Γ((sourceOpen
                  (R := R) (N := N) (j := j) : Scheme), ⊤)))))) =
      (ConcreteCategory.hom
        (((Scheme.Modules.pushforward
          (chart (R := R) (A := A) (N := N) (j := j))).map
            (SheafOfModules.ιFree PUnit.unit)).val.app (.op ⊤)))
        ((ConcreteCategory.hom
          ((SheafOfModules.unitToPushforwardObjUnit
            (chart (R := R) (A := A) (N := N) (j := j)).toRingCatSheafHom).val.app
              (.op ⊤)))
            (1 : Γ((sourceOpen
              (R := R) (N := N) (j := j) : Scheme), ⊤)))
  change
    (ConcreteCategory.hom
      (e.inv.val.app (.op
        ((chart (R := R) (A := A) (N := N) (j := j)) ⁻¹ᵁ ⊤)))) _ =
      (ConcreteCategory.hom
        ((SheafOfModules.ιFree PUnit.unit).val.app (.op
          ((chart (R := R) (A := A) (N := N) (j := j)) ⁻¹ᵁ ⊤))))
        _
  simp only [TopologicalSpace.Opens.map_top]
  rw [SheafOfModules.unitToPushforwardObjUnit_val_app_apply]
  have hone :
      (ConcreteCategory.hom
        ((chart (R := R) (A := A) (N := N) (j := j)).toRingCatSheafHom.hom.app
          (.op ⊤)))
        (1 : Γ((sourceOpen (R := R) (N := N) (j := j) : Scheme), ⊤)) =
      (1 : Γ((preimageOpen
        (R := R) (A := A) (N := N) (j := j) : Scheme), ⊤)) :=
    map_one _
  rw [hone]
  have heinj :
      Function.Injective
        (ConcreteCategory.hom (e.hom.val.app (.op ⊤))) := by
    apply Function.LeftInverse.injective
    intro x
    change
      (ConcreteCategory.hom (e.inv.val.app (.op ⊤)))
          ((ConcreteCategory.hom (e.hom.val.app (.op ⊤))) x) = x
    rw [← ConcreteCategory.comp_apply]
    have hcomp :
        e.hom.val.app (.op ⊤) ≫ e.inv.val.app (.op ⊤) = 𝟙 _ :=
      congrArg (fun q => q.val.app (.op ⊤)) e.hom_inv_id
    rw [hcomp, ConcreteCategory.id_apply]
  apply heinj
  rw [← ConcreteCategory.comp_apply]
  have hcomp :
      e.inv.val.app (.op ⊤) ≫ e.hom.val.app (.op ⊤) = 𝟙 _ :=
    congrArg (fun q => q.val.app (.op ⊤)) e.inv_hom_id
  rw [hcomp, ConcreteCategory.id_apply]
  let t := targetTopSectionsIso (R := R) (A := A) (N := N) (j := j) d
  apply (Function.LeftInverse.injective t.hom_inv_id_apply)
  rw [targetFreeIso_top_generator (R := R) (A := A) (N := N) (j := j) d]
  let s :=
    (ConcreteCategory.hom
      (((Scheme.Modules.restrictFunctor
        (sourceOpen (R := R) (N := N) (j := j)).ι).map
          (Submission.ProjectiveTwistBaseChange.toPushforward
            R A N d)).val.app (.op ⊤)))
      ((ConcreteCategory.hom
        ((Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
          R N d j).hom.val.app (.op ⊤)))
        ((ConcreteCategory.hom
          ((SheafOfModules.ιFree PUnit.unit).val.app (.op ⊤)))
            (1 : Γ((sourceOpen
              (R := R) (N := N) (j := j) : Scheme), ⊤))))
  have hbc :
      (ConcreteCategory.hom
        (((Submission.ModuleBeckChevalley.pushforwardRestrictIso
          (globalMap (R := R) (A := A) (N := N))
          (sourceOpen (R := R) (N := N) (j := j))).hom.app
            (Submission.ProjectiveSpace.twist A N d)).val.app (.op ⊤))) s =
        (ConcreteCategory.hom
          (Submission.ModuleBeckChevalley.componentAddIso
            (globalMap (R := R) (A := A) (N := N))
            (sourceOpen (R := R) (N := N) (j := j))
            (Submission.ProjectiveSpace.twist A N d) ⊤).hom) s := by
    exact ConcreteCategory.congr_hom
      (Submission.ModuleBeckChevalley.pushforwardRestrictIso_hom_app
        (globalMap (R := R) (A := A) (N := N))
        (sourceOpen (R := R) (N := N) (j := j))
        (Submission.ProjectiveSpace.twist A N d) ⊤) s
  change (ConcreteCategory.hom t.hom) _ = _
  rw [hbc]
  dsimp [t, targetTopSectionsIso, transportedTargetTopSectionsIso,
    Submission.ModuleBeckChevalley.componentAddIso, s,
    Scheme.Modules.restrictAppIso]
  have hmap :
      Submission.ProjectiveSpace.mapTwistSectionsOn
        (Submission.ProjectiveTwistBaseChange.gradedMap R A N)
        (Submission.ProjectiveSpace.irrelevant_le_coefficientGradedMap R N A)
        d
        (sourceOpen (R := R) (N := N) (j := j))
        (targetOpen (A := A) (N := N) (j := j))
        (by
          intro p hp
          change p ∈ globalMap (R := R) (A := A) (N := N) ⁻¹ᵁ
            sourceOpen (R := R) (N := N) (j := j)
          rw [Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
            N (algebraMap R A) j]
          exact hp)
        ((Submission.ProjectiveTwistBaseChange.twistRestrictTopSectionsIso
          R N d j).hom
          ((Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
            R N d j).hom.val.app (.op ⊤)
            ((SheafOfModules.ιFree PUnit.unit).val.app (.op ⊤)
              (1 : Γ((sourceOpen
                (R := R) (N := N) (j := j) : Scheme), ⊤))))) =
        Submission.ProjectiveTwist.generatorSection
          (Submission.ProjectiveSpace.homogeneousPieces A N)
          d (Submission.ProjectiveSpace.coordinate A N j)
          (Submission.ProjectiveSpace.coordinate_mem A N j)
          (le_refl _) := by
    rw [Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso_top_generator
      R N d j]
    exact
      Submission.ProjectiveTwistBaseChange.mapTwistSectionsOn_generator_standardOpen
        R A N d j
  convert hmap using 1 <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem restrictedHom_isIso (d : ℤ) :
    IsIso
      ((Scheme.Modules.restrictFunctor
        (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).map
          (Submission.ProjectiveTwistBaseChange.hom R A N d)) := by
  let a :=
    (Submission.ProjectiveProjectionFormulaLocal.pullbackTwistRestrictFreeIso
      R N (globalMap (R := R) (A := A) (N := N)) d j).hom
  let r :=
    (Scheme.Modules.restrictFunctor
      (preimageOpen (R := R) (A := A) (N := N) (j := j)).ι).map
        (Submission.ProjectiveTwistBaseChange.hom R A N d)
  haveI : IsIso (a ≫ r) := by
    rw [show a ≫ r =
        localFreeHom (R := R) (A := A) (N := N) (j := j) d from
      (localFreeHom_eq (R := R) (A := A) (N := N) (j := j) d).symm]
    rw [localFreeHom_eq_targetFreeIso
      (R := R) (A := A) (N := N) (j := j) d]
    infer_instance
  exact IsIso.of_isIso_comp_left a r

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem hom_isIso (d : ℤ) :
    IsIso (Submission.ProjectiveTwistBaseChange.hom R A N d) := by
  let X := Submission.ProjectiveSpace.scheme A N
  let f := globalMap (R := R) (A := A) (N := N)
  let φ := Submission.ProjectiveTwistBaseChange.hom R A N d
  letI :
      (SheafOfModules.toSheaf X.ringCatSheaf).ReflectsIsomorphisms :=
    { reflects := by
        intro M N g hg
        rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
        intro U
        haveI : IsIso
            ((forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).map
              (g.val.app (.op U))) := by
          change IsIso
            (((SheafOfModules.toSheaf X.ringCatSheaf).map g).hom.app (.op U))
          infer_instance
        change IsIso
          ((forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).map
            (g.val.app (.op U)))
        infer_instance }
  rw [← isIso_iff_of_reflects_iso φ
    (SheafOfModules.toSheaf X.ringCatSheaf)]
  let W : Fin (N + 1) → X.Opens :=
    fun k => f ⁻¹ᵁ Submission.ProjectiveSpace.standardOpen R N k
  have hW : (Opens.grothendieckTopology X).CoversTop W := by
    rw [Opens.coversTop_iff]
    exact TopologicalSpace.IsOpenCover.mk
      (f.iSup_preimage_eq_top
        (Submission.ProjectiveSpace.iSup_standardOpen R N))
  apply Sheaf.isIso_of_coversTop hW
  intro k
  haveI hr :
      IsIso ((Scheme.Modules.restrictFunctor (W k).ι).map φ) := by
    exact restrictedHom_isIso
      (R := R) (A := A) (N := N) (j := k) d
  let E := Scheme.Modules.overEquiv (W k)
  let q := (SheafOfModules.overFunctor X.ringCatSheaf (W k)).map φ
  haveI hEq : IsIso (E.functor.map q) := by
    change IsIso
      (((SheafOfModules.overFunctor X.ringCatSheaf (W k) ⋙
        E.functor).map φ))
    exact (NatIso.isIso_map_iff
      (Scheme.Modules.overFunctorEquiv (W k)) φ).mpr inferInstance
  haveI hq : IsIso q :=
    isIso_of_reflects_iso q E.functor
  change IsIso
    ((SheafOfModules.toSheaf (X.ringCatSheaf.over (W k))).map q)
  infer_instance

noncomputable def baseChangeIso (d : ℤ) :
    (Scheme.Modules.pullback
      (Submission.ProjectiveTwistBaseChange.projectiveMap R A N)).obj
        (Submission.ProjectiveSpace.twist R N d) ≅
      Submission.ProjectiveSpace.twist A N d := by
  letI := hom_isIso (R := R) (A := A) (N := N) d
  exact asIso (Submission.ProjectiveTwistBaseChange.hom R A N d)

end Projective

end

end Submission.ProjectiveTwistBaseChangeIso
