-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/DerivedComparisons.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Derived
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Proper
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304DerivedSheaves.DerivedComposition
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304TestTopology.OpenExtension

/-! Proper images and open restriction for the actual derived compact-section functor. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {R : Type} [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (ModuleCat.{0} R)]

local instance compactComparisonAdditive {Z : TopCat.{0}} (U : Opens Z) :
    (compactSectionsFunctor (R := R) U).Additive := compactSectionsFunctor_additive U

local instance openComparisonAdditive (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} R)).Additive := ⟨rfl⟩

/-- Deriving the actual open-section comparison is valid because open
restriction preserves injective sheaves. -/
def compactDerivedOpenRestrictionIso (i : X ⟶ Y) (hi : IsOpenEmbedding i) (U : Opens X) :
    compactDerivedSections (R := R) (hi.functor.obj U) ≅
      (hi.sheafPullback (ModuleCat.{0} R)).rightDerivedFunctorPlus ⋙
        compactDerivedSections U := by
  letI := openRestriction_preservesInjectiveObjects R i hi
  exact derivedPlusNatIso (openRestrictionCompactSectionsNatIso i hi U).symm ≪≫
    derivedCompositionIso (hi.sheafPullback (ModuleCat.{0} R)) (compactSectionsFunctor U)

/-- On a sheaf in degree zero this comparison uses its actual restriction. -/
def compactDerivedOpenSingleIso (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (U : Opens X) (F : Y.Sheaf (ModuleCat.{0} R)) :
    (compactDerivedSections (R := R) (hi.functor.obj U)).obj
        ((DerivedCategory.Plus.singleFunctor (Y.Sheaf (ModuleCat.{0} R)) 0).obj F) ≅
      (compactDerivedSections U).obj
        ((DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).obj
          ((hi.sheafPullback (ModuleCat.{0} R)).obj F)) := by
  letI := openRestriction_exact R i hi
  exact (compactDerivedOpenRestrictionIso i hi U).app _ ≪≫
    (compactDerivedSections U).mapIso
      (exactDerivedSingleIso (hi.sheafPullback (ModuleCat.{0} R)) 0 F)

variable [T2Space X] [T2Space Y]

/-- Proper direct image carries the same actual derived compact sections
as the inverse-image open. -/
def compactDerivedProperIso (f : X ⟶ Y) (hf : IsProperMap f) (V : Opens Y) :
    compactDerivedSections (R := R) ((Opens.map f).obj V) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus ⋙
        compactDerivedSections V :=
  derivedPlusNatIso (properCompactSectionsNatIso f hf V).symm ≪≫
    derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
      (compactSectionsFunctor V)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
