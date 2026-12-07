-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/CanonicalCoefficientNaturality.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/CanonicalCoefficientNaturality.lean.
-- The two degree-zero comparison identities are adapted from same-tree
-- o004/x0111 c25cd06, CanonicalSingleComparison.lean. The single-complex
-- naturality argument follows our attributed ExactSingleNaturality.lean.
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (R : Type) [Ring R]

theorem degreeZeroComparison_hom_eq_id (X : TopCat.{0})
    [HasDerivedCategory.{1} (CoeffSheaf R X)] (A : CoeffSheaf R X) :
    (degreeZeroComparison R X A).hom = 𝟙 _ := by
  apply (DerivedCategory.Plus.ι (C := CoeffSheaf R X)).map_injective
  simp only [degreeZeroComparison, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_id]
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

theorem degreeZeroComparison_inv_eq_id (X : TopCat.{0})
    [HasDerivedCategory.{1} (CoeffSheaf R X)] (A : CoeffSheaf R X) :
    (degreeZeroComparison R X A).inv = 𝟙 _ := by
  change (degreeZeroComparison R X A).inv =
    𝟙 (DerivedCategory.Plus.Q.obj (degreeZeroPlusObject R X A))
  simpa only [degreeZeroComparison_hom_eq_id, Category.id_comp] using
    (degreeZeroComparison R X A).hom_inv_id

variable {X Y : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]

/-- The literal derived push unit is natural for every sheaf map, with no
exactness assumption on the ordinary pushforward. -/
theorem canonicalDegreeZeroPushUnit_naturality (q : X ⟶ Y)
    {A B : CoeffSheaf R X} (m : A ⟶ B) :
    canonicalDegreeZeroPushUnit R q A ≫
        (derivedPushforward (R := R) q).map
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).map m) =
      (DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map m) ≫
        canonicalDegreeZeroPushUnit R q B := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} R) q
  let KX := degreeZeroPlusObject R X A
  let KY := degreeZeroPlusObject R X B
  let LX := degreeZeroPlusObject R Y (F.obj A)
  let LY := degreeZeroPlusObject R Y (F.obj B)
  let fK : KX ⟶ KY := ObjectProperty.homMk
    ((HomologicalComplex.single (CoeffSheaf R X) (ComplexShape.up ℤ) 0).map m)
  let fL : LX ⟶ LY := ObjectProperty.homMk
    ((HomologicalComplex.single (CoeffSheaf R Y) (ComplexShape.up ℤ) 0).map (F.map m))
  let eX := degreeZeroPushComparison R q A
  let eY := degreeZeroPushComparison R q B
  have he : eX.inv ≫ F.mapCochainComplexPlus.map fK = fL ≫ eY.inv := by
    apply (CochainComplex.Plus.ι (CoeffSheaf R Y)).map_injective
    change ((CochainComplex.Plus.ι (CoeffSheaf R Y)).mapIso eX).inv ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.single (CoeffSheaf R X) (ComplexShape.up ℤ) 0).map m) =
      (HomologicalComplex.single (CoeffSheaf R Y) (ComplexShape.up ℤ) 0).map (F.map m) ≫
        ((CochainComplex.Plus.ι (CoeffSheaf R Y)).mapIso eY).inv
    simp only [eX, eY, degreeZeroPushComparison, Functor.mapIso_inv,
      Functor.preimageIso_inv, Functor.map_preimage]
    exact (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.naturality m |>.symm
  have hu := F.rightDerivedFunctorPlusUnit.naturality fK
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map fK) ≫
      F.rightDerivedFunctorPlusUnit.app KY =
    F.rightDerivedFunctorPlusUnit.app KX ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map fK) at hu
  simp only [canonicalDegreeZeroPushUnit, degreeZeroComparison_inv_eq_id,
    degreeZeroComparison_hom_eq_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Category.comp_id, Category.comp_id]
  change (DerivedCategory.Plus.Q.map eX.inv ≫ F.rightDerivedFunctorPlusUnit.app KX) ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map fK) =
    DerivedCategory.Plus.Q.map fL ≫
      (DerivedCategory.Plus.Q.map eY.inv ≫ F.rightDerivedFunctorPlusUnit.app KY)
  rw [Category.assoc, ← hu, ← Category.assoc, ← Functor.map_comp, he, Functor.map_comp,
    Category.assoc]

omit [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)] in
/-- The canonical coefficient-one ordinary push map is natural in the
coefficient module. -/
theorem constantModulePush_naturality {A B : ModuleCat.{0} R} (q : X ⟶ Y) (m : A ⟶ B) :
    (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).map m ≫
        constantModulePush R B q =
      constantModulePush R A q ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map m) := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology Y) _ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj (constantModuleSheaf R B X)).property
  change constantModuleUnit R A Y ≫
      (((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).map m).hom ≫
        (constantModulePush R B q).hom) =
    constantModuleUnit R A Y ≫ ((constantModulePush R A q).hom ≫
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map m)).hom)
  have hunit : constantModuleUnit R A Y ≫
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).map m).hom =
    (Functor.const (Opens Y)ᵒᵖ).map m ≫ constantModuleUnit R B Y :=
    (toSheafify_naturality (Opens.grothendieckTopology Y)
      ((Functor.const (Opens Y)ᵒᵖ).map m)).symm
  rw [← Category.assoc, hunit, Category.assoc, constantModulePush_unit,
    ← Category.assoc, constantModulePush_unit]
  apply NatTrans.ext
  funext U
  exact congr_app (toSheafify_naturality (Opens.grothendieckTopology X)
    ((Functor.const (Opens X)ᵒᵖ).map m)) _

/-- The actual total-derived coefficient map has the same coefficient
naturality, including its fixed derived unit. -/
theorem canonicalConstantDerivedPush_naturality {A B : ModuleCat.{0} R}
    (q : X ⟶ Y) (m : A ⟶ B) :
    (DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).map
        ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).map m) ≫
      canonicalConstantDerivedPush R B q =
    canonicalConstantDerivedPush R A q ≫
      (derivedPushforward (R := R) q).map
        ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).map
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map m)) := by
  let S := DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0
  rw [canonicalConstantDerivedPush, ← Category.assoc, ← S.map_comp,
    constantModulePush_naturality, S.map_comp, Category.assoc,
    ← canonicalDegreeZeroPushUnit_naturality R q, ← Category.assoc]
  rfl

end
end Submission.Obl.hs304_native_character_projectors_of_generator
