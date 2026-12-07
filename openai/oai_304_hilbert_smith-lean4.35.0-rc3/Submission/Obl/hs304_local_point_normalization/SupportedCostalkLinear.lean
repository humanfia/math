-- The Ext comparison upgrades the internal o202/x0735 construction (9bf9865,
-- ExtComparison.lean); the accepted singleton calculation is imported from o203.
import Submission.Obl.hs304_local_point_normalization.SupportedSectionLinear
import Submission.Obl.hs304_local_point_normalization.InjectiveExtLinear
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization.SupportedHom

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance costalkDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance costalkSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance costalkAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance costalkSupportAdditive (X : TopCat.{0}) [T1Space X] (z : X) :
    (supportedSectionFunctor X z).Additive := supportedSectionFunctor_additive X z
local instance costalkVectorDerivedChoice : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _

private def fullyFaithfulHomLinearEquiv
    {R : Type*} [Semiring R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] (A B : C) :
    (A ⟶ B) ≃ₗ[R] (F.obj A ⟶ F.obj B) where
  toEquiv := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
  map_add' _ _ := F.map_add
  map_smul' r f := F.map_smul r f

/-- The actual derived point image is the single complex of its
ordinary image; this uses the accepted singleton direct-image calculation. -/
def pointPushSingleIso (X : TopCat.{0}) [T2Space X] (z : X) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (pointSheaf X z) := by
  letI : Subsingleton TestSpace.point.top := by
    change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
    infer_instance
  letI : CompactSpace TestSpace.point.top := by
    change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
    exact isCompact_iff_compactSpace.mp isCompact_singleton
  letI : T2Space TestSpace.point.top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 TestSpace.point
  let e := Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonConstantPushIso
    TestSpace.point.top X pointZero z
  exact Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonDerivedConstantPushIso
      TestSpace.point.top X pointZero z 0 ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso e.symm

/-- Literal nonnegative-degree point costalk Hom is linearly equivalent
to Ext from the actual ordinary point image. -/
def pointCostalkExtLinearEquiv (X : TopCat.{0}) [T2Space X] [HasExt (RealSheaf X)]
    (z : X) (k : ℕ) :
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦(k : ℤ)⟧) ≃ₗ[ℝ]
      Abelian.Ext (pointSheaf X z) (realConstant X) k := by
  let A := (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (pointSheaf X z)
  let B := (realConstantComplex X)⟦(k : ℤ)⟧
  let e₀ := pointPushSingleIso X z
  let e₁ := (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app (pointSheaf X z)
  let e₂ := (DerivedCategory.Plus.ι.commShiftIso (k : ℤ)).app (realConstantComplex X) ≪≫
    (shiftFunctor _ (k : ℤ)).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app (realConstant X))
  exact (Linear.homCongr ℝ e₀ (Iso.refl _)).trans
    ((fullyFaithfulHomLinearEquiv (R := ℝ) DerivedCategory.Plus.ι A B).trans
      ((Linear.homCongr ℝ e₁ e₂).trans (Abelian.Ext.homLinearEquiv (R := ℝ)).symm))

/-- Positive Ext is the actual homology module of supported sections in
an injective resolution indexed by the natural numbers. -/
def pointExtSupportedHomologyLinearEquiv (X : TopCat.{0}) [T1Space X]
    [HasExt (RealSheaf X)] (z : X) (Y : RealSheaf X) (I : InjectiveResolution Y) (p : ℕ) :
    Abelian.Ext (pointSheaf X z) Y (p + 1) ≃ₗ[ℝ]
      (((supportedSectionFunctor X z).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).homology (p + 1) := by
  let e := (NatIso.mapHomologicalComplex (pointHomSupportedSectionNatIso X z)
    (ComplexShape.up ℕ)).app I.cocomplex
  exact (InjectiveHomology.extLinearEquivHomology (R := ℝ) I p).trans
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℕ)
      (p + 1)).mapIso e).toLinearEquiv)

/-- Positive literal costalk Hom is the actual homology module of the
complex of supported sections in an integer-indexed injective resolution. -/
def pointCostalkSupportedHomologyLinearEquiv (X : TopCat.{0}) [T2Space X]
    (z : X) (I : InjectiveResolution (realConstant X)) (p : ℕ) :
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦((p + 1 : ℕ) : ℤ)⟧) ≃ₗ[ℝ]
      (((supportedSectionFunctor X z).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        I.cochainComplex).homology (p + 1 : ℤ) := by
  letI : HasExt (RealSheaf X) := hasExt_of_hasDerivedCategory (RealSheaf X)
  exact (pointCostalkExtLinearEquiv X z (p + 1)).trans
      ((pointExtSupportedHomologyLinearEquiv X z (realConstant X) I p).trans
        (mappedResolutionPositiveHomologyIso (supportedSectionFunctor X z) _ I p).toLinearEquiv.symm)

end

end Submission.Obl.hs304_local_point_normalization.SupportedHom
