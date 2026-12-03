-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 8a5b282e (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/PushUnitComposition.lean.
-- Only the namespace was renamed into this obligation's namespace; the copied
-- CanonicalCoefficientNaturality was replaced by its accepted lib module (x1212).
import Submission.Lib.HS304OpenCoefficientTransport.CanonicalCoefficientNaturality
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304OpenCoefficientTransport
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (R : Type) [Ring R] {X Y Z : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
  [HasDerivedCategory.{1} (CoeffSheaf R Z)]

/-- The ordinary composition comparison is the identity, so the prescribed
derived composition comparison has the stated actual component. -/
theorem derivedPushforwardCompIso_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : DerivedSheaves (R := R) X) :
    (derivedPushforwardCompIso R f g).hom.app A =
      (derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)).hom.app A := by
  have he : (derivedPlusNatIso (pushforwardCompIso R f g).symm).hom =
      𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlus) := by
    change NatTrans.rightDerivedFunctorPlus (𝟙 (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙
      TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)) = 𝟙 _
    exact NatTrans.rightDerivedFunctorPlus_id
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)
  change (derivedPlusNatIso (pushforwardCompIso R f g).symm).hom.app A ≫ _ = _
  rw [he, NatTrans.id_app]
  erw [Category.id_comp]

omit [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
  [HasDerivedCategory.{1} (CoeffSheaf R Z)] in
/-- The literal one-term cochain comparisons compose. -/
theorem degreeZeroPushComparison_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : CoeffSheaf R X) :
    (degreeZeroPushComparison R (f ≫ g) A).inv =
      (degreeZeroPushComparison R g
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A)).inv ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).mapCochainComplexPlus.map
        (degreeZeroPushComparison R f A).inv := by
  apply (CochainComplex.Plus.ι (CoeffSheaf R Z)).map_injective
  simp only [degreeZeroPushComparison, Functor.preimageIso_inv, Functor.map_preimage,
    Functor.map_comp]
  change _ = _ ≫
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      ((CochainComplex.Plus.ι (CoeffSheaf R Y)).map
        (degreeZeroPushComparison R f A).inv)
  simp only [degreeZeroPushComparison, Functor.preimageIso_inv, Functor.map_preimage]
  exact HomologicalComplex.singleMapHomologicalComplex_comp_inv_app
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g) (ComplexShape.up ℤ) 0 A

/-- The prescribed degree-zero units respect the actual derived
composition comparison, for arbitrary continuous maps. -/
theorem canonicalDegreeZeroPushUnit_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : CoeffSheaf R X) :
    canonicalDegreeZeroPushUnit R (f ≫ g) A ≫
        (derivedPushforwardCompIso R f g).hom.app
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj A) =
      canonicalDegreeZeroPushUnit R g
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) ≫
        (derivedPushforward (R := R) g).map (canonicalDegreeZeroPushUnit R f A) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
  let G := TopCat.Sheaf.pushforward (ModuleCat.{0} R) g
  let K := degreeZeroPlusObject R X A
  let KY := degreeZeroPlusObject R Y (F.obj A)
  let eF := degreeZeroPushComparison R f A
  let eG := degreeZeroPushComparison R g (F.obj A)
  have hunit := derivedCompositionIso_hom_fac_cochain F G K
  have hn := G.rightDerivedFunctorPlusUnit.naturality eF.inv
  change DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map eF.inv) ≫
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) =
    G.rightDerivedFunctorPlusUnit.app KY ≫
      G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map eF.inv) at hn
  rw [derivedPushforwardCompIso_hom_app R f g]
  simp only [canonicalDegreeZeroPushUnit, degreeZeroComparison_inv_eq_id,
    degreeZeroComparison_hom_eq_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [Category.comp_id, Category.comp_id, Category.comp_id]
  simp only [Category.assoc]
  change DerivedCategory.Plus.Q.map (degreeZeroPushComparison R (f ≫ g) A).inv ≫
      ((F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (derivedCompositionIso F G).hom.app (DerivedCategory.Plus.Q.obj K)) =
    DerivedCategory.Plus.Q.map eG.inv ≫ G.rightDerivedFunctorPlusUnit.app KY ≫
      G.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map eF.inv ≫ F.rightDerivedFunctorPlusUnit.app K)
  rw [hunit, degreeZeroPushComparison_comp_inv R f g A, Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]

/-- The literal coefficient-one derived maps compose through the fixed
derived pushforward comparison. -/
theorem canonicalConstantDerivedPush_comp (B : ModuleCat.{0} R)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    canonicalConstantDerivedPush R B (f ≫ g) ≫
        (derivedPushforwardCompIso R f g).hom.app
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
            (constantModuleSheaf R B X)) =
      canonicalConstantDerivedPush R B g ≫
        (derivedPushforward (R := R) g).map (canonicalConstantDerivedPush R B f) := by
  let S := DerivedCategory.Plus.singleFunctor (CoeffSheaf R Z) 0
  simp only [canonicalConstantDerivedPush, constantModulePush_comp, Functor.map_comp,
    Category.assoc]
  rw [canonicalDegreeZeroPushUnit_comp R f g (constantModuleSheaf R B X)]
  erw [reassoc_of% (canonicalDegreeZeroPushUnit_naturality R g (constantModulePush R B f))]

/-- The inverse-comparison form of the unit composition formula, matching
the orientation used in the fixed orbit comparison. -/
theorem canonicalDegreeZeroPushUnit_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : CoeffSheaf R X) :
    canonicalDegreeZeroPushUnit R g
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) ≫
        (derivedPushforward (R := R) g).map (canonicalDegreeZeroPushUnit R f A) ≫
        (derivedPushforwardCompIso R f g).inv.app
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj A) =
      canonicalDegreeZeroPushUnit R (f ≫ g) A := by
  have h := congrArg (fun v => v ≫ (derivedPushforwardCompIso R f g).inv.app
    ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj A))
    (canonicalDegreeZeroPushUnit_comp R f g A)
  simp only [Category.assoc, Iso.hom_inv_id_app] at h
  erw [Category.comp_id] at h
  exact h.symm

/-- The two actual coefficient-one maps followed by the inverse canonical
composition comparison give the coefficient-one map of the composite. -/
theorem canonicalConstantDerivedPush_comp_inv (B : ModuleCat.{0} R)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    canonicalConstantDerivedPush R B g ≫
        (derivedPushforward (R := R) g).map (canonicalConstantDerivedPush R B f) ≫
        (derivedPushforwardCompIso R f g).inv.app
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
            (constantModuleSheaf R B X)) =
      canonicalConstantDerivedPush R B (f ≫ g) := by
  have h := congrArg (fun v => v ≫ (derivedPushforwardCompIso R f g).inv.app
    ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj (constantModuleSheaf R B X)))
    (canonicalConstantDerivedPush_comp R B f g)
  simp only [Category.assoc, Iso.hom_inv_id_app] at h
  erw [Category.comp_id] at h
  exact h.symm

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
