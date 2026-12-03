import Submission.Obl.hs304_compact_character_class_covariance.LocalCycleMaps
import Submission.Lib.HS304ProperSheaves.ExactDerivedHomologyNatIso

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

local instance derivedCycleChoice (X : TopCat.{0}) : HasDerivedCategory.{1} (RealSheaf X) :=
  derivedChoice X
local instance derivedCycleRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance derivedCycleRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive := cycleRestrictionAdditive U
local instance derivedCycleRestrictionZero {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesZeroMorphisms := cycleRestrictionZero U
local instance derivedCycleRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesHomology := cycleRestrictionExact U

def cycleSinglePlus (X : TopCat.{0}) (q : ℤ) : CochainComplex.Plus (RealSheaf X) :=
  ⟨(CochainComplex.singleFunctor (RealSheaf X) q).obj (lcSheaf X), q, inferInstance⟩

def localCycleMapPlus (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ)
    (s : (K.obj.cycles q).obj.obj (op U)) :
    cycleSinglePlus (TopCat.of U) q ⟶ (coefficientRestriction ℝ U).mapCochainComplexPlus.obj K :=
  ObjectProperty.homMk (localCycleMap X U K.obj q s)

/-- The cycle map in the actual derived category, followed by the specified
exact-restriction unit. -/
def localDerivedCycleMap (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ)
    (s : (K.obj.cycles q).obj.obj (op U)) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
        (lcSheaf (TopCat.of U)) ⟶
      (coefficientRestriction ℝ U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) := by
  change DerivedCategory.Plus.Q.obj (cycleSinglePlus (TopCat.of U) q) ⟶ _
  exact DerivedCategory.Plus.Q.map (localCycleMapPlus X U K q s) ≫
    (coefficientRestriction ℝ U).rightDerivedFunctorPlusUnit.app K

/-- The exact, cochain-pinned homology comparison at a localized complex. -/
def localDerivedHomologyQIso (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q).obj
        ((coefficientRestriction ℝ U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) ≅
      (coefficientRestriction ℝ U).obj (K.obj.homology q) :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q).mapIso
      ((exactDerivedFactors (coefficientRestriction ℝ U)).app K).symm ≪≫
    (cochainPlusHomologyFactors (RealSheaf (TopCat.of U)) q).app
      ((coefficientRestriction ℝ U).mapCochainComplexPlus.obj K) ≪≫
    localRestrictionHomologyIso X U K.obj q

/-- The cohomology map of the actual local derived cycle, expressed on its
constant source and the original complex's cohomology sheaf. -/
def localDerivedCycleClassHom (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ)
    (s : (K.obj.cycles q).obj.obj (op U)) :
    lcSheaf (TopCat.of U) ⟶ (coefficientRestriction ℝ U).obj (K.obj.homology q) :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q
      (lcSheaf (TopCat.of U))).inv ≫
    (cochainPlusHomologyFactors (RealSheaf (TopCat.of U)) q).inv.app
      (cycleSinglePlus (TopCat.of U) q) ≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q).map
      (localDerivedCycleMap X U K q s) ≫
    (localDerivedHomologyQIso X U K q).hom

theorem localDerivedCycleClassHom_eq (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ)
    (s : (K.obj.cycles q).obj.obj (op U)) :
    localDerivedCycleClassHom X U K q s =
      localCyclesHom X U K.obj q s ≫ (coefficientRestriction ℝ U).map (K.obj.homologyπ q) := by
  let R := coefficientRestriction ℝ U
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q
  let L := cycleSinglePlus (TopCat.of U) q
  let g := localCycleMapPlus X U K q s
  let W := (exactDerivedFactors R).app K
  let P := cochainPlusHomologyFactors (RealSheaf (TopCat.of U)) q
  have hu : H.map W.hom ≫ H.map W.inv = 𝟙 _ := by
    rw [← H.map_comp, W.hom_inv_id, H.map_id]
  have hn := P.hom.naturality g
  change H.map (DerivedCategory.Plus.Q.map g) ≫ P.hom.app (R.mapCochainComplexPlus.obj K) =
    P.hom.app L ≫ HomologicalComplex.homologyMap g.hom q at hn
  change (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q
      (lcSheaf (TopCat.of U))).inv ≫ P.inv.app L ≫
      H.map (DerivedCategory.Plus.Q.map g ≫ W.hom) ≫ H.map W.inv ≫
      P.hom.app (R.mapCochainComplexPlus.obj K) ≫
      (localRestrictionHomologyIso X U K.obj q).hom = _
  rw [H.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hn]
  simp only [Iso.inv_hom_id_app_assoc]
  exact localCycleMap_homology X U K.obj q s

theorem localDerivedCycleMap_unit_class (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ)
    (s : (K.obj.cycles q).obj.obj (op U)) :
    (openRestrictionSectionsIso X U (K.obj.homology q)).hom
      (evalOne (localDerivedCycleClassHom X U K q s)) =
      (K.obj.homologyπ q).hom.app (op U) s := by
  rw [localDerivedCycleClassHom_eq]
  simpa only [localCycleMap_homology] using localCycleMap_unit_class X U K.obj q s

/-- Every actual cohomology-stalk class is the unit value of one of these
local derived morphisms from the constant single. -/
theorem homology_stalk_locally_derived_cycle (X : TopCat.{0})
    (K : CochainComplex.Plus (RealSheaf X)) (q : ℤ) (y : X)
    (x : sheafStalk X (K.obj.homology q) y) :
    ∃ (U : Opens X) (hy : y ∈ U) (s : (K.obj.cycles q).obj.obj (op U)),
      TopCat.Presheaf.germ (K.obj.homology q).obj U y hy
        ((openRestrictionSectionsIso X U (K.obj.homology q)).hom
          (evalOne (localDerivedCycleClassHom X U K q s))) = x := by
  obtain ⟨U, hy, s, hs⟩ := homology_stalk_locally_cycles X K.obj q y x
  refine ⟨U, hy, s, ?_⟩
  rw [localDerivedCycleMap_unit_class]
  exact hs

end
end Submission.Obl.hs304_compact_character_class_covariance
