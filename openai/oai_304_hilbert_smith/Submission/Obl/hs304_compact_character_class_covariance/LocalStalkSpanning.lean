import Submission.Obl.hs304_compact_character_class_covariance.RestrictionStalks

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304ProperSheaves
open Submission.Obl.hs304_verdier_sphere_line
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance stalkSpanningChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance stalkSpanningRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance stalkSpanningAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive := cycleRestrictionAdditive U
local instance stalkSpanningExact {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesHomology := cycleRestrictionExact U

/-- Local maps from a constant single span every actual cohomology
stalk, through the natural restriction comparison. The source vector may
vary, which permits arbitrary adjunction and constant-object comparisons. -/
theorem cohomology_stalk_local_single_spans (X : TopCat.{0})
    (A : DerivedCategory.Plus (RealSheaf X)) (q : ℤ) (y : X)
    (x : sheafStalk X ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj A) y) :
    ∃ (U : Opens X) (hy : y ∈ U)
      (g : (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
        (lcSheaf (TopCat.of U)) ⟶
        (coefficientRestriction ℝ U).rightDerivedFunctorPlus.obj A)
      (w : (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (⟨y, hy⟩ : U)).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
            (lcSheaf (TopCat.of U)))),
      (derivedOpenCohomologyStalkIso X U ⟨y, hy⟩ q).hom.app A
        (((DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
          Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (⟨y, hy⟩ : U)).map g) w) = x := by
  obtain ⟨U, hy, g, hg⟩ := cohomology_stalk_local_constant_class X A q y x
  let S := Submission.Lib.HS304SheafCharacters.sheafStalk
    (K := ℝ) (X := TopCat.of U) (⟨y, hy⟩ : U)
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q
  let a := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q
      (lcSheaf (TopCat.of U))).inv ≫
    (cochainPlusHomologyFactors (RealSheaf (TopCat.of U)) q).inv.app
      (cycleSinglePlus (TopCat.of U) q)
  let u := TopCat.Presheaf.germ (lcSheaf (TopCat.of U)).obj ⊤
    (⟨y, hy⟩ : U) trivial (lcOne (TopCat.of U))
  refine ⟨U, hy, g, S.map a u, ?_⟩
  rw [derivedOpenCohomologyStalkIso_hom]
  change (openRestrictionStalkIso X U _ ⟨y, hy⟩).inv
    ((S.map ((exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.app A))
      ((S.map (H.map g)) ((S.map a) u))) = x
  change (openRestrictionStalkIso X U _ ⟨y, hy⟩).inv
    ((S.map a ≫ S.map (H.map g) ≫
      S.map ((exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.app A)) u) = x
  erw [← S.map_comp, ← S.map_comp]
  change (openRestrictionStalkIso X U _ ⟨y, hy⟩).inv
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (⟨y, hy⟩ : U)).map
      (localConstantClassHom X U q A g).hom u) = x
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have ht := congrArg (fun f => f (evalOne (localConstantClassHom X U q A g)))
    (openRestrictionStalkIso_top_germ X U
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj A) y hy)
  exact ht.symm.trans hg

end
end Submission.Obl.hs304_compact_character_class_covariance
