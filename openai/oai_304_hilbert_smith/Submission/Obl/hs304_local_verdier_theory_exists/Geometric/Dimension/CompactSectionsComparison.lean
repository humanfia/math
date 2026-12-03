-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/CompactSectionsComparison.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Basic
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedComparisons
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.CompactBase
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ExactDerivedHomology

/-! On a compact base, actual derived compact sections compute ordinary sheaf cohomology. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

local instance compactCohomologyChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance compactCohomologyAdditive {X : TopCat.{0}} (U : Opens X) :
    (compactSectionsFunctor (R := ℝ) U).Additive := compactSectionsFunctor_additive U

variable (X : TopCat.{0}) [CompactSpace X]

/-- The comparison on ordinary sections uses the actual germ at the point. -/
def compactGlobalPointNatIso :
    compactSectionsFunctor (R := ℝ) (⊤ : Opens X) ≅
      TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X) ⋙ ptStalk :=
  compactOpenSectionsNatIso ⊤ isCompact_univ ≪≫
    Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X))
      (subsingletonGlobalSectionsStalkNatIso (K := ℝ) (Z := pt) PUnit.unit)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- This is an isomorphism of the actual chosen right-derived functors. -/
def compactGlobalDerivedIso :
    compactDerivedSections (R := ℝ) (⊤ : Opens X) ≅
      derivedPush (toPt X) ⋙ ptStalk.rightDerivedFunctorPlus :=
  derivedPlusNatIso (compactGlobalPointNatIso X) ≪≫
    derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X)) ptStalk

/-- The compact-ambient cohomology used in the Mayer–Vietoris calculations
is the cohomology of actual derived compact sections. -/
def compactGlobalCohomologyIso (F : RealSheaf X) (q : ℤ) :
    compactDerivedSectionCohomology (⊤ : Opens X)
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F) q ≅
      (H q X).obj F :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q).mapIso
      ((compactGlobalDerivedIso X).app _) ≪≫
    (exactDerivedHomologyObjIso ptStalk ((RΓ X).obj F) q).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
