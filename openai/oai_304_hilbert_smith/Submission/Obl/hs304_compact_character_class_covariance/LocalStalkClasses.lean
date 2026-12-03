import Submission.Obl.hs304_compact_character_class_covariance.LocalDerivedCycles

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304ProperSheaves
open Submission.Obl.hs304_verdier_sphere_line

noncomputable section

local instance stalkClassChoice (X : TopCat.{0}) : HasDerivedCategory.{1} (RealSheaf X) :=
  derivedChoice X
local instance stalkClassRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance stalkClassRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive := cycleRestrictionAdditive U
local instance stalkClassRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesHomology := cycleRestrictionExact U

/-- The actual local derived class, expressed using the exact restriction
comparison on cohomology sheaves. -/
def localConstantClassHom (X : TopCat.{0}) (U : Opens X) (q : ℤ)
    (A : DerivedCategory.Plus (RealSheaf X))
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
        (lcSheaf (TopCat.of U)) ⟶
      (coefficientRestriction ℝ U).rightDerivedFunctorPlus.obj A) :
    lcSheaf (TopCat.of U) ⟶ (coefficientRestriction ℝ U).obj
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj A) :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q
      (lcSheaf (TopCat.of U))).inv ≫
    (cochainPlusHomologyFactors (RealSheaf (TopCat.of U)) q).inv.app
      (cycleSinglePlus (TopCat.of U) q) ≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q).map g ≫
    (exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.app A

theorem localConstantClassHom_naturality (X : TopCat.{0}) (U : Opens X) (q : ℤ)
    {A B : DerivedCategory.Plus (RealSheaf X)}
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
        (lcSheaf (TopCat.of U)) ⟶
      (coefficientRestriction ℝ U).rightDerivedFunctorPlus.obj A) (t : A ⟶ B) :
    localConstantClassHom X U q B
        (g ≫ (coefficientRestriction ℝ U).rightDerivedFunctorPlus.map t) =
      localConstantClassHom X U q A g ≫
        (coefficientRestriction ℝ U).map
          ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map t) := by
  dsimp only [localConstantClassHom]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  have h := (exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.naturality t
  change (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q).map
        ((coefficientRestriction ℝ U).rightDerivedFunctorPlus.map t) ≫
      (exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.app B =
    (exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.app A ≫
      (coefficientRestriction ℝ U).map
        ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map t) at h
  rw [h]

theorem localConstantClassHom_cycle (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ)
    (s : (K.obj.cycles q).obj.obj (op U)) :
    localConstantClassHom X U q (DerivedCategory.Plus.Q.obj K)
        (localDerivedCycleMap X U K q s) =
      localDerivedCycleClassHom X U K q s ≫
        (coefficientRestriction ℝ U).map
          ((cochainPlusHomologyFactors (RealSheaf X) q).inv.app K) := by
  dsimp only [localConstantClassHom, localDerivedCycleClassHom, localDerivedHomologyQIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [exactDerivedHomologyNatIso_hom_app_Q]
  rfl

/-- Taking the local constant unit commutes with every map of the global
cohomology sheaf. -/
theorem localClassValue_naturality (X : TopCat.{0}) (U : Opens X)
    {F G : RealSheaf X} (f : F ⟶ G)
    (g : lcSheaf (TopCat.of U) ⟶ (coefficientRestriction ℝ U).obj F) :
    (openRestrictionSectionsIso X U G).hom
        (evalOne (g ≫ (coefficientRestriction ℝ U).map f)) =
      f.hom.app (op U) ((openRestrictionSectionsIso X U F).hom (evalOne g)) := by
  rw [evalOne_comp]
  exact congrArg (fun a => a (evalOne g)) (openRestrictionSectionsIso_naturality X U f)

/-- Every stalk class of any actual bounded-below derived object is
represented by an actual local derived map from the constant single. -/
theorem cohomology_stalk_local_constant_class (X : TopCat.{0})
    (A : DerivedCategory.Plus (RealSheaf X)) (q : ℤ) (y : X)
    (x : sheafStalk X ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj A) y) :
    ∃ (U : Opens X) (hy : y ∈ U)
      (g : (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
        (lcSheaf (TopCat.of U)) ⟶
        (coefficientRestriction ℝ U).rightDerivedFunctorPlus.obj A),
      TopCat.Presheaf.germ
        ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj A).obj U y hy
        ((openRestrictionSectionsIso X U _).hom
          (evalOne (localConstantClassHom X U q A g))) = x := by
  letI : (DerivedCategory.Plus.Q (C := RealSheaf X)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso (RealSheaf X))
  let K := (DerivedCategory.Plus.Q (C := RealSheaf X)).objPreimage A
  let e : DerivedCategory.Plus.Q.obj K ≅ A := DerivedCategory.Plus.Q.objObjPreimageIso A
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf X) q
  let c : K.obj.homology q ≅ H.obj A :=
    ((cochainPlusHomologyFactors (RealSheaf X) q).app K).symm ≪≫ H.mapIso e
  let S := Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
  let x' := (S.mapIso c).inv x
  obtain ⟨U, hy, s, hs⟩ := homology_stalk_locally_derived_cycle X K q y x'
  refine ⟨U, hy, localDerivedCycleMap X U K q s ≫
    (coefficientRestriction ℝ U).rightDerivedFunctorPlus.map e.hom, ?_⟩
  rw [localConstantClassHom_naturality, localConstantClassHom_cycle]
  rw [Category.assoc, ← Functor.map_comp]
  change TopCat.Presheaf.germ (H.obj A).obj U y hy
    ((openRestrictionSectionsIso X U (H.obj A)).hom
      (evalOne (localDerivedCycleClassHom X U K q s ≫
        (coefficientRestriction ℝ U).map c.hom))) = x
  rw [localClassValue_naturality, ← TopCat.Presheaf.stalkFunctor_map_germ_apply, hs]
  exact congrArg (fun a => a x) (S.mapIso c).inv_hom_id

end
end Submission.Obl.hs304_compact_character_class_covariance
