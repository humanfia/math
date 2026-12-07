import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- A degree-zero object has no negative cohomology after total right derivation. -/
theorem derivedSingle_negative {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (A : C) (r : ℤ) (hr : r < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D r).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))) := by
  let I := injectiveResolution A
  let M := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  have hzero : IsZero (M.X r) :=
    F.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 r hr)
  exact ((M.sc r).isZero_homology_of_isZero_X₂ hzero).of_iso
    (Submission.Obl.hs304_compact_source_bounded.derivedSingleHomologyIso F A I r)

local instance derivedChoiceHere (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushforwardAdditiveHere {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- Negative direct-image cohomology of the actual real constant complex vanishes. -/
theorem derivedPush_realConstant_negative {X Y : TopCat.{0}} (f : X ⟶ Y)
    (r : ℤ) (hr : r < 0) :
    IsZero (cohomologySheaf Y ((derivedPush f).obj (realConstantComplex X)) r) :=
  derivedSingle_negative (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f)
    (realConstant X) r hr

local instance openPullbackAdditiveHere {X : TopCat.{0}} (U : TopologicalSpace.Opens X) :
    (U.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).Additive where
  map_add := by intros; rfl

/-- The negative-degree comparison, including the actual restriction and zero coefficient. -/
def negativeRestrictedIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    (U : TopologicalSpace.Opens Y) (r : ℤ) (hr : r < 0) :
    ((U.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).obj
      (cohomologySheaf Y ((derivedPush f).obj (realConstantComplex X)) r)) ≅
      (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{0} ℝ)).obj
        (ModuleCat.of ℝ (Fin 0 → ℝ)) :=
  ((U.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).map_isZero
      (derivedPush_realConstant_negative f r hr)).iso
    ((constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{0} ℝ)).map_isZero
      (ModuleCat.isZero_iff_subsingleton.mpr inferInstance))

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
