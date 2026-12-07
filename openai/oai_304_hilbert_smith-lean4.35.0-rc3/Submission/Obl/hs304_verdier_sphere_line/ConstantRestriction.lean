import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Obl.hs304_verdier_sphere_line.DerivedRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance constantRestrictionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

/-- Termwise restriction of a one-term complex is the one-term restriction. -/
def restrictionMapSingleIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (A : RealSheaf X.top) :
    (openSheafRestriction i hi).mapCochainComplexPlus.obj (singlePlusObject X.top A) ≅
      singlePlusObject U.top ((openSheafRestriction i hi).obj A) :=
  (CochainComplex.Plus.ι (RealSheaf U.top)).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (openSheafRestriction i hi) (ComplexShape.up ℤ) 0).app A)

/-- Every pinned derived restriction acts on single sheaves by ordinary restriction. -/
def restrictionSingleIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi) (A : RealSheaf X.top) :
    R.functor.obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).obj A) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).obj
        ((openSheafRestriction i hi).obj A) :=
  R.functor.mapIso (singlePlusComparison X.top A).symm ≪≫
    (R.comparison.app (singlePlusObject X.top A)).symm ≪≫
    DerivedCategory.Plus.Q.mapIso (restrictionMapSingleIso i hi A) ≪≫
    singlePlusComparison U.top ((openSheafRestriction i hi).obj A)

/-- The ordinary constant restriction, through the actual locally constant model. -/
def sheafConstantRestrictionIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).obj (realConstant X.top) ≅ realConstant U.top :=
  (openSheafRestriction i hi).mapIso (realConstantIsoLC X.top) ≪≫
    pullbackLC (ι := TopCat.ofHom i) hi ≪≫ (realConstantIsoLC U.top).symm

/-- Pinned derived open restriction takes the actual constant complex to the actual constant. -/
def restrictionConstantIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (R : OpenRestriction X U i hi) :
    R.functor.obj (realConstantComplex X.top) ≅ realConstantComplex U.top :=
  restrictionSingleIso i hi R (realConstant X.top) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0).mapIso
      (sheafConstantRestrictionIso i hi)

end

end Submission.Obl.hs304_verdier_sphere_line
