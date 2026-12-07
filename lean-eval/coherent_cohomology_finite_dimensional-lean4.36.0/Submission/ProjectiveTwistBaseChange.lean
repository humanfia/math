import Submission.ProjectiveBaseChange
import Submission.ProjectiveCoherence
import Submission.ModuleBeckChevalley
import Submission.TwistMapDescent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProjectiveTwistBaseChange

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open AlgebraicGeometry.ProjectiveSpectrum
open HomogeneousIdeal

variable (R A : Type) [CommRing R] [CommRing A]
variable [Algebra R A] (N : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

private noncomputable instance opensMap_preservesTerminal
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    PreservesLimit (Functor.empty.{0} Y.Opens) (Opens.map f.base) :=
  preservesTerminal_of_iso (Opens.map f.base)
    ((Opens.map f.base).mapIso
      (terminalIsTerminal.uniqueUpToIso isTerminalTop) ≪≫
      eqToIso (Opens.map_top f.base) ≪≫
      isTerminalTop.uniqueUpToIso terminalIsTerminal)

set_option maxHeartbeats 1000000 in
noncomputable def pullbackFreeIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free PUnit) ≅
      SheafOfModules.free PUnit :=
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom PUnit

noncomputable def overEquivFreeIso
    {X : Scheme.{0}} (U : X.Opens) :
    SheafOfModules.free PUnit ≅
      (Scheme.Modules.overEquiv U).functor.obj
        (SheafOfModules.free PUnit) :=
  SheafOfModules.mapFreeIso
    (Scheme.Modules.overEquiv U).functor PUnit
    (U.sheafOfModulesEquivOverUnit X.ringCatSheaf).symm

noncomputable def twistRestrictFreeIso
    (d : ℤ) (i : Fin (N + 1)) :
    SheafOfModules.free PUnit ≅
      (Submission.ProjectiveSpace.twist R N d).restrict
        (Submission.ProjectiveSpace.standardOpen R N i).ι :=
  overEquivFreeIso (Submission.ProjectiveSpace.standardOpen R N i) ≪≫
    (Scheme.Modules.overEquiv
      (Submission.ProjectiveSpace.standardOpen R N i)).functor.mapIso
        (Submission.ProjectiveSpace.twistLocalFreeIso R N d i) ≪≫
    (Scheme.Modules.overFunctorEquiv
      (Submission.ProjectiveSpace.standardOpen R N i)).app
        (Submission.ProjectiveSpace.twist R N d)

noncomputable abbrev gradedMap :
    Submission.ProjectiveSpace.homogeneousPieces R N →+*ᵍ
      Submission.ProjectiveSpace.homogeneousPieces A N :=
  Submission.ProjectiveSpace.coefficientGradedMap R N A

noncomputable abbrev projectiveMap :
    Submission.ProjectiveSpace.scheme A N ⟶
      Submission.ProjectiveSpace.scheme R N :=
  Submission.ProjectiveMorphisms.projectiveSpaceMap N
    (algebraMap R A)

noncomputable def chartMap (i : Fin (N + 1)) :
    (Submission.ProjectiveSpace.standardOpen A N i : Scheme) ⟶
      (Submission.ProjectiveSpace.standardOpen R N i : Scheme) :=
  ((Submission.ProjectiveSpace.scheme A N).isoOfEq
      (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
        N (algebraMap R A) i)).inv ≫
    (projectiveMap R A N ∣_
      Submission.ProjectiveSpace.standardOpen R N i)

@[reassoc]
lemma chartMap_ι (i : Fin (N + 1)) :
    chartMap R A N i ≫
        (Submission.ProjectiveSpace.standardOpen R N i).ι =
      (Submission.ProjectiveSpace.standardOpen A N i).ι ≫
        projectiveMap R A N := by
  rw [chartMap, Category.assoc, morphismRestrict_ι]
  simpa only [Category.assoc] using congrArg
    (fun q => q ≫ projectiveMap R A N)
    (Scheme.isoOfEq_inv_ι
      (Submission.ProjectiveSpace.scheme A N)
      (Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
        N (algebraMap R A) i))

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def pullbackTwistRestrictFreeIso
    (d : ℤ) (i : Fin (N + 1)) :
    SheafOfModules.free PUnit ≅
      ((Scheme.Modules.pullback (projectiveMap R A N)).obj
        (Submission.ProjectiveSpace.twist R N d)).restrict
          (Submission.ProjectiveSpace.standardOpen A N i).ι :=
  (pullbackFreeIso (chartMap R A N i)).symm ≪≫
    (Scheme.Modules.pullback (chartMap R A N i)).mapIso
      (twistRestrictFreeIso R N d i) ≪≫
    (Scheme.Modules.pullback (chartMap R A N i)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (Submission.ProjectiveSpace.standardOpen R N i).ι).app
          (Submission.ProjectiveSpace.twist R N d)) ≪≫
    (Scheme.Modules.pullbackComp
      (chartMap R A N i)
      (Submission.ProjectiveSpace.standardOpen R N i).ι).app
        (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.pullbackCongr (chartMap_ι R A N i)).app
      (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.pullbackComp
      (Submission.ProjectiveSpace.standardOpen A N i).ι
      (projectiveMap R A N)).symm.app
        (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback
      (Submission.ProjectiveSpace.standardOpen A N i).ι).symm.app
        ((Scheme.Modules.pullback (projectiveMap R A N)).obj
          (Submission.ProjectiveSpace.twist R N d))

noncomputable def pullbackRestrictIso
    (d : ℤ) (i : Fin (N + 1)) :
    (Scheme.Modules.pullback (chartMap R A N i)).obj
        ((Submission.ProjectiveSpace.twist R N d).restrict
          (Submission.ProjectiveSpace.standardOpen R N i).ι) ≅
      ((Scheme.Modules.pullback (projectiveMap R A N)).obj
        (Submission.ProjectiveSpace.twist R N d)).restrict
          (Submission.ProjectiveSpace.standardOpen A N i).ι :=
  (Scheme.Modules.pullback (chartMap R A N i)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (Submission.ProjectiveSpace.standardOpen R N i).ι).app
          (Submission.ProjectiveSpace.twist R N d)) ≪≫
    (Scheme.Modules.pullbackComp
      (chartMap R A N i)
      (Submission.ProjectiveSpace.standardOpen R N i).ι).app
        (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.pullbackCongr (chartMap_ι R A N i)).app
      (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.pullbackComp
      (Submission.ProjectiveSpace.standardOpen A N i).ι
      (projectiveMap R A N)).symm.app
        (Submission.ProjectiveSpace.twist R N d) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback
      (Submission.ProjectiveSpace.standardOpen A N i).ι).symm.app
        ((Scheme.Modules.pullback (projectiveMap R A N)).obj
          (Submission.ProjectiveSpace.twist R N d))

noncomputable def chartIso
    (d : ℤ) (i : Fin (N + 1)) :
    (Scheme.Modules.pullback (chartMap R A N i)).obj
        ((Submission.ProjectiveSpace.twist R N d).restrict
          (Submission.ProjectiveSpace.standardOpen R N i).ι) ≅
      (Submission.ProjectiveSpace.twist A N d).restrict
        (Submission.ProjectiveSpace.standardOpen A N i).ι :=
  (Scheme.Modules.pullback (chartMap R A N i)).mapIso
      (twistRestrictFreeIso R N d i).symm ≪≫
    pullbackFreeIso (chartMap R A N i) ≪≫
    twistRestrictFreeIso A N d i

/-- On every standard affine chart, coefficient base change carries
`O(d)` to the corresponding projective twist over the new coefficient ring. -/
noncomputable def twistChartBaseChangeIso
    (d : ℤ) (i : Fin (N + 1)) :
    (Scheme.Modules.pullback (chartMap R A N i)).obj
        ((Submission.ProjectiveSpace.twist R N d).restrict
          (Submission.ProjectiveSpace.standardOpen R N i).ι) ≅
      (Submission.ProjectiveSpace.twist A N d).restrict
        (Submission.ProjectiveSpace.standardOpen A N i).ι :=
  chartIso R A N d i

noncomputable def sectionsMap (d : ℤ)
    (U : (Submission.ProjectiveSpace.scheme R N).Opens) :
    Γ(Submission.ProjectiveSpace.twist R N d, U) →+
      Γ(Submission.ProjectiveSpace.twist A N d,
        projectiveMap R A N ⁻¹ᵁ U) :=
  Submission.ProjectiveSpace.mapTwistSectionsOn
    (gradedMap R A N)
    (Submission.ProjectiveSpace.irrelevant_le_coefficientGradedMap R N A)
    d U (projectiveMap R A N ⁻¹ᵁ U)
    (fun _ hp => hp)

noncomputable def toPushforward (d : ℤ) :
    Submission.ProjectiveSpace.twist R N d ⟶
      (Scheme.Modules.pushforward (projectiveMap R A N)).obj
        (Submission.ProjectiveSpace.twist A N d) where
  val :=
    { app := fun U => ModuleCat.homMk
        (AddCommGrpCat.ofHom (sectionsMap R A N d U.unop))
        (fun a => by
          ext s
          exact (Submission.ProjectiveSpace.mapTwistSectionsOn_smul
            (gradedMap R A N)
            (Submission.ProjectiveSpace.irrelevant_le_coefficientGradedMap
              R N A)
            d U.unop (projectiveMap R A N ⁻¹ᵁ U.unop)
            (fun _ hp => hp) a s).symm)
      naturality := by
        intro U V k
        ext s
        apply Subtype.ext
        funext p
        rfl }

/-- The canonical coefficient-base-change morphism for projective twists. -/
noncomputable def hom (d : ℤ) :
    (Scheme.Modules.pullback (projectiveMap R A N)).obj
        (Submission.ProjectiveSpace.twist R N d) ⟶
      Submission.ProjectiveSpace.twist A N d :=
  ((Scheme.Modules.pullbackPushforwardAdjunction
    (projectiveMap R A N)).homEquiv _ _).symm (toPushforward R A N d)

noncomputable def restrictedHom (d : ℤ) (i : Fin (N + 1)) :
    ((Scheme.Modules.pullback (projectiveMap R A N)).obj
      (Submission.ProjectiveSpace.twist R N d)).restrict
        (Submission.ProjectiveSpace.standardOpen A N i).ι ⟶
      (Submission.ProjectiveSpace.twist A N d).restrict
        (Submission.ProjectiveSpace.standardOpen A N i).ι :=
  (Scheme.Modules.restrictFunctor
    (Submission.ProjectiveSpace.standardOpen A N i).ι).map
      (hom R A N d)

noncomputable def freeChartHom (d : ℤ) (i : Fin (N + 1)) :
    SheafOfModules.free PUnit ⟶
      (Submission.ProjectiveSpace.twist A N d).restrict
        (Submission.ProjectiveSpace.standardOpen A N i).ι :=
  (pullbackTwistRestrictFreeIso R A N d i).hom ≫
    restrictedHom R A N d i

noncomputable def freeChartSection (d : ℤ) (i : Fin (N + 1)) :
    ((Submission.ProjectiveSpace.twist A N d).restrict
      (Submission.ProjectiveSpace.standardOpen A N i).ι).sections :=
  ((Submission.ProjectiveSpace.twist A N d).restrict
    (Submission.ProjectiveSpace.standardOpen A N i).ι).freeHomEquiv
      (freeChartHom R A N d i) PUnit.unit

noncomputable def targetChartSection (d : ℤ) (i : Fin (N + 1)) :
    ((Submission.ProjectiveSpace.twist A N d).restrict
      (Submission.ProjectiveSpace.standardOpen A N i).ι).sections :=
  ((Submission.ProjectiveSpace.twist A N d).restrict
    (Submission.ProjectiveSpace.standardOpen A N i).ι).freeHomEquiv
      (twistRestrictFreeIso A N d i).hom PUnit.unit

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistLocalFreeIso_generator
    (d : ℤ) (i : Fin (N + 1)) :
    ((Submission.ProjectiveSpace.twist A N d).over
      (Submission.ProjectiveSpace.standardOpen A N i)).freeHomEquiv
        (Submission.ProjectiveSpace.twistLocalFreeIso A N d i).hom
        PUnit.unit =
      Submission.ProjectiveSpace.sectionOver A N
        (Submission.ProjectiveSpace.twist A N d)
        (Submission.ProjectiveTwist.generatorSection
          (Submission.ProjectiveSpace.homogeneousPieces A N)
          d (Submission.ProjectiveSpace.coordinate A N i)
          (Submission.ProjectiveSpace.coordinate_mem A N i)
          (le_refl _)) := by
  dsimp [Submission.ProjectiveSpace.twistLocalFreeIso]
  rw [SheafOfModules.freeHomEquiv_comp_apply]
  let RU := SheafOfModules.unit
    ((Submission.ProjectiveSpace.scheme A N).ringCatSheaf.over
      (Submission.ProjectiveSpace.standardOpen A N i))
  let eU := Limits.coproductUniqueIso (fun _ : PUnit => RU)
  have hfree :
      RU.freeHomEquiv eU.hom PUnit.unit =
        RU.unitHomEquiv (𝟙 RU) := by
    change RU.unitHomEquiv
        (SheafOfModules.ιFree PUnit.unit ≫ eU.hom) =
      RU.unitHomEquiv (𝟙 RU)
    apply congrArg RU.unitHomEquiv
    change Limits.Sigma.ι (fun _ : PUnit => RU) PUnit.unit ≫ eU.hom = 𝟙 RU
    simpa only [eqToHom_refl] using
      (Limits.ι_coproductUniqueIso_hom
        (fun _ : PUnit => RU) PUnit.unit)
  change
    SheafOfModules.sectionsMap
        ((SheafOfModules.overFunctor
              (Submission.ProjectiveSpace.scheme A N).ringCatSheaf
              (Submission.ProjectiveSpace.standardOpen A N i)).map
            (Submission.ProjectiveTwist.zeroSheafIso
              (Submission.ProjectiveSpace.homogeneousPieces A N)).inv ≫
          (Submission.ProjectiveTwist.trivializeOverIso
            (Submission.ProjectiveSpace.homogeneousPieces A N)
            d (Submission.ProjectiveSpace.coordinate A N i)
            (Submission.ProjectiveSpace.coordinate_mem A N i)).inv)
        (RU.freeHomEquiv eU.hom PUnit.unit) = _
  rw [hfree]
  apply (Function.LeftInverse.injective
    (fun t =>
      Submission.ProjectiveSpace.sectionOver_sectionFromOver
        A N (Submission.ProjectiveSpace.twist A N d) t))
  change _ =
    Submission.ProjectiveTwist.generatorSection
      (Submission.ProjectiveSpace.homogeneousPieces A N)
      d (Submission.ProjectiveSpace.coordinate A N i)
      (Submission.ProjectiveSpace.coordinate_mem A N i)
      (le_refl _)
  apply Subtype.ext
  funext x
  change
    ((Submission.ProjectiveTwist.trivializeFromZero
      (Submission.ProjectiveSpace.homogeneousPieces A N)
      d (Submission.ProjectiveSpace.coordinate A N i)
      (Submission.ProjectiveSpace.coordinate_mem A N i)
      (le_refl _)).toFun
        (Submission.ProjectiveTwist.structureToZero
          (Submission.ProjectiveSpace.homogeneousPieces A N)
          (.op (Submission.ProjectiveSpace.standardOpen A N i))
          (1 : (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf
            (Submission.ProjectiveSpace.homogeneousPieces A N)).obj.obj
              (.op (Submission.ProjectiveSpace.standardOpen A N i))))).1 x =
      Submission.ProjectiveTwist.generatorValue
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        d (Submission.ProjectiveSpace.coordinate A N i)
        (le_refl _) x
  rw [Submission.ProjectiveTwist.trivializeFromZero_apply]
  have hone :
      ((Submission.ProjectiveTwist.structureToZero
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        (.op (Submission.ProjectiveSpace.standardOpen A N i)))
          (1 : (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf
            (Submission.ProjectiveSpace.homogeneousPieces A N)).obj.obj
              (.op (Submission.ProjectiveSpace.standardOpen A N i)))).1 x = 1 := by
    change HomogeneousLocalization.val
      ((1 : (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf
        (Submission.ProjectiveSpace.homogeneousPieces A N)).obj.obj
          (.op (Submission.ProjectiveSpace.standardOpen A N i))).1 x) = 1
    rw [show
      ((1 : (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf
        (Submission.ProjectiveSpace.homogeneousPieces A N)).obj.obj
          (.op (Submission.ProjectiveSpace.standardOpen A N i))).1 x) = 1 by rfl,
      HomogeneousLocalization.val_one]
  rw [hone]
  change 1 *
      Submission.ProjectiveTwist.generatorValue
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        d (Submission.ProjectiveSpace.coordinate A N i)
        (le_refl _) x = _
  rw [one_mul]

noncomputable def twistRestrictTopSectionsIso
    (d : ℤ) (i : Fin (N + 1)) :
    (forget₂
      (ModuleCat ((Submission.ProjectiveSpace.standardOpen R N i : Scheme).ringCatSheaf.obj.obj
        (.op ⊤))) AddCommGrpCat).obj
        (((Submission.ProjectiveSpace.twist R N d).restrict
          (Submission.ProjectiveSpace.standardOpen R N i).ι).val.obj (.op ⊤)) ≅
      (forget₂
        (ModuleCat ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj
          (.op (Submission.ProjectiveSpace.standardOpen R N i)))) AddCommGrpCat).obj
        ((Submission.ProjectiveSpace.twist R N d).val.obj
          (.op (Submission.ProjectiveSpace.standardOpen R N i))) :=
  (Submission.ProjectiveSpace.twist R N d).restrictAppIso
      (Submission.ProjectiveSpace.standardOpen R N i).ι ⊤ ≪≫
    (Submission.ProjectiveSpace.twist R N d).presheaf.mapIso
      (eqToIso
        (Submission.ProjectiveSpace.standardOpen R N i).ι_image_top.symm).op

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistRestrictFreeIso_top_generator
    (d : ℤ) (i : Fin (N + 1)) :
    (twistRestrictTopSectionsIso R N d i).hom
        ((twistRestrictFreeIso R N d i).hom.val.app (.op ⊤)
          ((SheafOfModules.ιFree PUnit.unit).val.app (.op ⊤)
            (1 : Γ((Submission.ProjectiveSpace.standardOpen R N i : Scheme), ⊤)))) =
      Submission.ProjectiveTwist.generatorSection
        (Submission.ProjectiveSpace.homogeneousPieces R N)
        d (Submission.ProjectiveSpace.coordinate R N i)
        (Submission.ProjectiveSpace.coordinate_mem R N i)
        (le_refl _) := by
  have h := congrArg
    (Submission.ProjectiveSpace.sectionFromOver R N
      (Submission.ProjectiveSpace.twist R N d))
    (twistLocalFreeIso_generator R N d i)
  convert h using 1
  all_goals try rfl
  let U := Submission.ProjectiveSpace.standardOpen R N i
  let F := (Scheme.Modules.overEquiv U).functor
  let η := (U.sheafOfModulesEquivOverUnit
    (Submission.ProjectiveSpace.scheme R N).ringCatSheaf).symm
  have hfree :
      SheafOfModules.ιFree PUnit.unit ≫
          (overEquivFreeIso U).hom =
        η.hom ≫ F.map (SheafOfModules.ιFree PUnit.unit) := by
    exact SheafOfModules.ιFree_mapFreeIso_hom F PUnit η PUnit.unit
  have hmor :
      SheafOfModules.ιFree PUnit.unit ≫
          (twistRestrictFreeIso R N d i).hom =
        η.hom ≫
          F.map (SheafOfModules.ιFree PUnit.unit ≫
            (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom) ≫
          (Scheme.Modules.overFunctorEquiv U).hom.app
            (Submission.ProjectiveSpace.twist R N d) := by
    rw [twistRestrictFreeIso]
    change
      (SheafOfModules.ιFree PUnit.unit ≫ (overEquivFreeIso U).hom) ≫
          F.map (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom ≫
          (Scheme.Modules.overFunctorEquiv U).hom.app
            (Submission.ProjectiveSpace.twist R N d) = _
    rw [hfree]
    let b := (Scheme.Modules.overFunctorEquiv U).hom.app
      (Submission.ProjectiveSpace.twist R N d)
    calc
      (η.hom ≫ F.map (SheafOfModules.ιFree PUnit.unit)) ≫
          F.map (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom ≫ b =
          η.hom ≫
            (F.map (SheafOfModules.ιFree PUnit.unit) ≫
              F.map (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom) ≫ b := by
        simp only [Category.assoc]
      _ = η.hom ≫
          F.map (SheafOfModules.ιFree PUnit.unit ≫
            (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom) ≫ b :=
        congrArg (fun z => η.hom ≫ z ≫ b)
          (F.map_comp (SheafOfModules.ιFree PUnit.unit)
            (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom).symm
  change
    (twistRestrictTopSectionsIso R N d i).hom
        ((SheafOfModules.ιFree PUnit.unit ≫
          (twistRestrictFreeIso R N d i).hom).val.app (.op ⊤)
            (1 : Γ((U : Scheme), ⊤))) = _
  rw [hmor]
  let q :=
    SheafOfModules.ιFree PUnit.unit ≫
      (Submission.ProjectiveSpace.twistLocalFreeIso R N d i).hom
  let Vtop : Over U := U.overEquivalence.inverse.obj ⊤
  let T : Over U := Over.mk (𝟙 U)
  let β : T ⟶ Vtop := Over.homMk
    (eqToHom (by
      change U = U.ι ''ᵁ ⊤
      exact U.ι_image_top.symm))
  change
    ((Submission.ProjectiveSpace.twist R N d).over U).val.map β.op
        (q.val.app (.op Vtop)
          (1 : ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.over U).obj.obj
            (.op Vtop))) =
      q.val.app (.op T)
        (1 : ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.over U).obj.obj
          (.op T))
  have hn := ConcreteCategory.congr_hom (q.val.naturality β.op)
    (1 : ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.over U).obj.obj
      (.op Vtop))
  simpa only [ConcreteCategory.comp_apply, SheafOfModules.unit,
    PresheafOfModules.unit_map_one,
    ModuleCat.restrictScalars.map_apply] using hn.symm

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem mapTwistSectionsOn_generator_standardOpen
    (d : ℤ) (i : Fin (N + 1)) :
    Submission.ProjectiveSpace.mapTwistSectionsOn
        (gradedMap R A N)
        (Submission.ProjectiveSpace.irrelevant_le_coefficientGradedMap R N A)
        d
        (Submission.ProjectiveSpace.standardOpen R N i)
        (Submission.ProjectiveSpace.standardOpen A N i)
        (by
          intro p hp
          change p ∈ projectiveMap R A N ⁻¹ᵁ
            Submission.ProjectiveSpace.standardOpen R N i
          rw [Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
            N (algebraMap R A) i]
          exact hp)
        (Submission.ProjectiveTwist.generatorSection
          (Submission.ProjectiveSpace.homogeneousPieces R N)
          d (Submission.ProjectiveSpace.coordinate R N i)
          (Submission.ProjectiveSpace.coordinate_mem R N i)
          (le_refl _)) =
      Submission.ProjectiveTwist.generatorSection
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        d (Submission.ProjectiveSpace.coordinate A N i)
        (Submission.ProjectiveSpace.coordinate_mem A N i)
        (le_refl _) := by
  let f := gradedMap R A N
  let hf :=
    Submission.ProjectiveSpace.irrelevant_le_coefficientGradedMap R N A
  let U := Submission.ProjectiveSpace.standardOpen R N i
  let V := Submission.ProjectiveSpace.standardOpen A N i
  let hUV : V ≤ projectiveMap R A N ⁻¹ᵁ U := by
    rw [show projectiveMap R A N ⁻¹ᵁ U = V from
      Submission.ProjectiveBaseChange.projectiveSpaceMap_preimage_standardOpen
        N (algebraMap R A) i]
  have hcoord :
      f (Submission.ProjectiveSpace.coordinate R N i) =
        Submission.ProjectiveSpace.coordinate A N i := by
    rw [← Submission.ProjectiveBaseChange.coordinateProduct_singleton
        (R := R) N i,
      Submission.ProjectiveSpace.coefficientGradedMap_coordinateProduct,
      Submission.ProjectiveBaseChange.coordinateProduct_singleton]
  apply Subtype.ext
  funext p
  change
    Submission.ProjectiveSpace.mapTwistSectionsFun f hf U V hUV
        (fun x => Submission.ProjectiveTwist.generatorValue
          (Submission.ProjectiveSpace.homogeneousPieces R N)
          d (Submission.ProjectiveSpace.coordinate R N i)
          (le_refl _) x) p =
      Submission.ProjectiveTwist.generatorValue
        (Submission.ProjectiveSpace.homogeneousPieces A N)
        d (Submission.ProjectiveSpace.coordinate A N i)
        (le_refl _) p
  simp [Submission.ProjectiveSpace.mapTwistSectionsFun,
    Submission.ProjectiveTwist.generatorValue,
    Submission.ProjectiveTwist.basicOpenPower, hcoord]
  congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma ιFree_comp_pullbackFreeIso_inv
    {S T : Scheme.{0}} (f : S ⟶ T) :
    SheafOfModules.ιFree PUnit.unit ≫
        (pullbackFreeIso f).inv =
      (asIso (SheafOfModules.pullbackObjUnitToUnit
        f.toRingCatSheafHom)).inv ≫
        (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit) := by
  let eF := pullbackFreeIso f
  let eU := asIso (SheafOfModules.pullbackObjUnitToUnit
    f.toRingCatSheafHom)
  have h :
      (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit) ≫ eF.hom =
        eU.hom ≫ SheafOfModules.ιFree PUnit.unit :=
    SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
      f.toRingCatSheafHom PUnit.unit
  apply (eF.comp_inv_eq).2
  rw [Category.assoc]
  apply (eU.eq_inv_comp).2
  exact h.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem pushforward_freeGenerator_pullbackAdjunction
    {S T : Scheme.{0}} (f : S ⟶ T)
    {M : T.Modules} {P : S.Modules}
    (a : SheafOfModules.free PUnit ⟶ M)
    (t : M ⟶ (Scheme.Modules.pushforward f).obj P) :
    SheafOfModules.pushforwardSections f.toRingCatSheafHom
        (P.freeHomEquiv
          ((pullbackFreeIso f).inv ≫
            (Scheme.Modules.pullback f).map a ≫
            ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm t)
          PUnit.unit) =
      ((Scheme.Modules.pushforward f).obj P).unitHomEquiv
        (SheafOfModules.ιFree PUnit.unit ≫ a ≫ t) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let eF := pullbackFreeIso f
  let eU := asIso (SheafOfModules.pullbackObjUnitToUnit
    f.toRingCatSheafHom)
  let h := (adj.homEquiv M P).symm t
  have hinside :
      SheafOfModules.ιFree PUnit.unit ≫ eF.inv ≫
          (Scheme.Modules.pullback f).map a ≫ h =
        eU.inv ≫
          (Scheme.Modules.pullback f).map
            (SheafOfModules.ιFree PUnit.unit ≫ a) ≫ h := by
    have hgen := ιFree_comp_pullbackFreeIso_inv f
    calc
      _ = (SheafOfModules.ιFree PUnit.unit ≫ eF.inv) ≫
          (Scheme.Modules.pullback f).map a ≫ h := rfl
      _ = (eU.inv ≫ (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit)) ≫
          (Scheme.Modules.pullback f).map a ≫ h :=
        congrArg (fun q => q ≫
          (Scheme.Modules.pullback f).map a ≫ h) hgen
      _ = eU.inv ≫
          (Scheme.Modules.pullback f).map
            (SheafOfModules.ιFree PUnit.unit ≫ a) ≫ h := by
        rw [Functor.map_comp]
        simp only [Category.assoc]
  change
    SheafOfModules.pushforwardSections f.toRingCatSheafHom
        (P.unitHomEquiv
          (SheafOfModules.ιFree PUnit.unit ≫ eF.inv ≫
            (Scheme.Modules.pullback f).map a ≫ h)) =
      ((Scheme.Modules.pushforward f).obj P).unitHomEquiv
        (SheafOfModules.ιFree PUnit.unit ≫ a ≫ t)
  rw [SheafOfModules.pushforwardSections_unitHomEquiv]
  change
    ((Scheme.Modules.pushforward f).obj P).unitHomEquiv
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward f).map
            (SheafOfModules.ιFree PUnit.unit ≫ eF.inv ≫
              (Scheme.Modules.pullback f).map a ≫ h)) =
      ((Scheme.Modules.pushforward f).obj P).unitHomEquiv
        (SheafOfModules.ιFree PUnit.unit ≫ a ≫ t)
  rw [EmbeddingLike.apply_eq_iff_eq]
  rw [hinside]
  rw [←
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  change
    (adj.homEquiv _ _ eU.hom) ≫
      (Scheme.Modules.pushforward f).map
        (eU.inv ≫
          (Scheme.Modules.pullback f).map
            (SheafOfModules.ιFree PUnit.unit ≫ a) ≫ h) =
    SheafOfModules.ιFree PUnit.unit ≫ a ≫ t
  rw [← adj.homEquiv_naturality_right]
  simp only [Iso.hom_inv_id_assoc]
  rw [adj.homEquiv_naturality_left]
  change
    (SheafOfModules.ιFree PUnit.unit ≫ a) ≫
        adj.homEquiv M P h =
      SheafOfModules.ιFree PUnit.unit ≫ a ≫ t
  rw [Equiv.apply_symm_apply]
  exact Category.assoc _ _ _

end

end Submission.ProjectiveTwistBaseChange
