-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/DerivedHom.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/DerivedHom.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.BasicDegrees
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.SupportedSections
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero
open scoped Classical

noncomputable section

local instance derivedHomChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance derivedHomSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance derivedHomAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance derivedHomHasExt (X : TopCat.{0}) : HasExt.{0} (RealSheaf X) :=
  hasExt_of_enoughInjectives _
local instance derivedHomPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance derivedHomPointT2 : T2Space TestSpace.point.top := by
  change T2Space ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance derivedHomPointCompact : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton

/-- The literal point-derived constant is the skyscraper single on any Hausdorff space. -/
def pointSourceSingleIso (X : TopCat.{0}) [T2Space X] (z : X) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) :=
  singletonDerivedConstantPushIso TestSpace.point.top X ⟨0, rfl⟩ z 0

/-- The fully faithful bounded-below inclusion identifies the shifted single Hom with Ext,
including the fixed real module structures. -/
def plusSingleHomExtLinearEquiv (X : TopCat.{0}) (A B : RealSheaf X) (n : ℕ) :
    ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj B)⟦(n : ℤ)⟧) ≃ₗ[ℝ]
        Ext.{0} A B n := by
  let J : Ambient X ⥤ DerivedCategory (RealSheaf X) := DerivedCategory.Plus.ι
  let a := (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app A
  let b := (J.commShiftIso (n : ℤ)).app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj B) ≪≫
    (shiftFunctor (DerivedCategory (RealSheaf X)) (n : ℤ)).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app B)
  let e : ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj B)⟦(n : ℤ)⟧) ≃ₗ[ℝ]
        (J.obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A) ⟶
          J.obj (((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj B)⟦(n : ℤ)⟧)) :=
    LinearEquiv.ofBijective (J.mapLinearMap ℝ)
      (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  exact e ≪≫ₗ Linear.homCongr ℝ a b ≪≫ₗ (Ext.homLinearEquiv (R := ℝ)).symm

/-- Actual derived point costalks in nonnegative degree are real-linear Ext modules. -/
def pointCostalkExtLinearEquiv (X : TopCat.{0}) [T2Space X] (z : X) (n : ℕ) :
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦(n : ℤ)⟧) ≃ₗ[ℝ]
        Ext.{0} ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) (realConstant X) n :=
  Linear.homCongr ℝ (pointSourceSingleIso X z) (Iso.refl _) ≪≫ₗ
    plusSingleHomExtLinearEquiv X _ _ n

/-- Map the skyscraper Hom/supported-section natural isomorphism through a complex
and then through its actual module-category cohomology. -/
def pointHomologyCoyonedaIso (X : TopCat.{0}) (z : X)
    (I : CochainComplex (RealSheaf X) ℤ) (r : ℤ) :
    ((((linearCoyoneda ℝ (RealSheaf X)).obj
      (op ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).homology r ≅
    (((pointSupportFunctor z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology r :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℤ) r).mapIso
    ((NatIso.mapHomologicalComplex (pointSupportCoyonedaIso z) (ComplexShape.up ℤ)).app I)

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
