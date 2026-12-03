-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.OpenBaseChange
import Submission.Lib.HS304TestTopology.OpenExtension
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304DerivedSheaves.DerivedComposition

namespace Submission.Lib.HS304TestTopology

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped Submission.Lib.HS304DerivedSheaves

noncomputable abbrev topologicalRestriction (R : Type) [Ring R]
    {Y : TopCat.{0}} (U : TopologicalSpace.Opens Y) :
    Y.Sheaf (ModuleCat.{0} R) ⥤ (TopCat.of U).Sheaf (ModuleCat.{0} R) :=
  coefficientRestriction R U

local instance topologicalRestriction_additive (R : Type) [Ring R]
    {Y : TopCat.{0}} (U : TopologicalSpace.Opens Y) :
    (topologicalRestriction R U).Additive where
  map_add := by intros; rfl

local instance topologicalRestriction_injectives (R : Type) [Ring R]
    {Y : TopCat.{0}} (U : TopologicalSpace.Opens Y) :
    (topologicalRestriction R U).PreservesInjectiveObjects :=
  openRestriction_preservesInjectiveObjects R (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Restriction to the source preimage, with its precise source category. -/
noncomputable abbrev sourcePreimageRestriction (R : Type) [Ring R] {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : TopologicalSpace.Opens Y) :
    X.Sheaf (ModuleCat.{0} R) ⥤ (TopCat.of (q ⁻¹' (U : Set Y))).Sheaf (ModuleCat.{0} R) :=
  coefficientRestriction R ((TopologicalSpace.Opens.map q).obj U)

local instance sourcePreimageRestriction_additive (R : Type) [Ring R] {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : TopologicalSpace.Opens Y) :
    (sourcePreimageRestriction R q U).Additive where
  map_add := by intros; rfl

local instance sourcePreimageRestriction_injectives (R : Type) [Ring R] {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : TopologicalSpace.Opens Y) :
    (sourcePreimageRestriction R q U).PreservesInjectiveObjects :=
  openRestriction_preservesInjectiveObjects R
    (openInclusion ((TopologicalSpace.Opens.map q).obj U))
    (openInclusion_isOpenEmbedding ((TopologicalSpace.Opens.map q).obj U))

/-- Actual bounded-below derived open base change for module sheaves.
The functors on both sides are Mathlib's chosen right-derived functors.
There is no properness or cohomological-dimension hypothesis on the map. -/
def derivedPushforwardOpenRestrictionIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : TopologicalSpace.Opens Y)
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory ((TopCat.of (q ⁻¹' (U : Set Y))).Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory ((TopCat.of U).Sheaf (ModuleCat.{0} R))] :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).rightDerivedFunctorPlus ⋙
        (topologicalRestriction R U).rightDerivedFunctorPlus ≅
      (sourcePreimageRestriction R q U).rightDerivedFunctorPlus ⋙
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection q U)).rightDerivedFunctorPlus := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} R) q
  let G := topologicalRestriction R U
  let H := sourcePreimageRestriction R q U
  let K := TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection q U)
  letI : (F ⋙ G).Additive := ⟨by intros; rfl⟩
  letI : (H ⋙ K).Additive := ⟨by intros; rfl⟩
  exact (Submission.Lib.HS304DerivedSheaves.derivedCompositionIso F G).symm ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso (pushforwardOpenRestrictionIso R q U) ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedCompositionIso H K

/-- The chosen derived restriction agrees canonically with restriction on
every actual bounded-below complex, by the actual derived-functor unit. -/
theorem coefficientRestriction_derivedUnit_isIso (R : Type) [Ring R]
    {Y : TopCat.{0}} (U : TopologicalSpace.Opens Y)
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory ((TopCat.of U).Sheaf (ModuleCat.{0} R))]
    (K : CochainComplex.Plus (Y.Sheaf (ModuleCat.{0} R))) :
    IsIso ((topologicalRestriction R U).rightDerivedFunctorPlusUnit.app K) := by
  letI : (topologicalRestriction R U).PreservesHomology :=
    openRestriction_exact R (openInclusion U) (openInclusion_isOpenEmbedding U)
  exact Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact _ K

end

end Submission.Lib.HS304TestTopology
