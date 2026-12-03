-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/OpenRestrictedPush.lean.
import Submission.Lib.HS304OpenCoefficientTransport.RestrictedDerivedUnit
import Submission.Lib.HS304OpenCoefficientTransport.ExactSingleNaturality
import Submission.Lib.HS304OpenCoefficientTransport.OpenConstantNormalization
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304OpenCoefficientTransport

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Exactness transfers across a specified natural isomorphism. -/
theorem preservesHomology_of_iso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [F.PreservesHomology]
    (e : F ≅ G) : G.PreservesHomology where
  preservesKernels X Y f := by
    letI := Functor.PreservesHomology.preservesKernel F f
    exact preservesLimit_of_natIso _ e
  preservesCokernels X Y f := by
    letI := Functor.PreservesHomology.preservesCokernel F f
    exact preservesColimit_of_natIso _ e

/-- Exact additive functors have an exact composite. -/
theorem preservesHomology_comp
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  exact (hS.map F).map G

local instance openRestricted_additive (R : Type) [Ring R] {X : TopCat.{0}}
    (V : TopologicalSpace.Opens X) : (coefficientRestriction R V).Additive :=
  ⟨by intros; rfl⟩

local instance openRestricted_topologicalAdditive (R : Type) [Ring R] {X : TopCat.{0}}
    (V : TopologicalSpace.Opens X) : (topologicalRestriction R V).Additive :=
  ⟨by intros; rfl⟩

local instance openRestricted_compositeAdditive (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (V : TopologicalSpace.Opens Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙ coefficientRestriction R V).Additive :=
  ⟨by intros; rfl⟩

/-- Direct image followed by restriction is exact when the restricted
projection is a homeomorphism. -/
theorem openRestrictedPushforward_exact (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (V : TopologicalSpace.Opens Y) [IsIso (restrictedProjection f V)] :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙ coefficientRestriction R V).PreservesHomology := by
  let F := coefficientRestriction R ((TopologicalSpace.Opens.map f).obj V)
  let G := TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection f V)
  letI : G.Additive := ⟨by intros; rfl⟩
  letI : F.Additive := ⟨by intros; rfl⟩
  letI : (coefficientRestriction R V).Additive := ⟨by intros; rfl⟩
  letI : F.PreservesHomology := openRestriction_exact R
    (openInclusion ((TopologicalSpace.Opens.map f).obj V))
    (openInclusion_isOpenEmbedding ((TopologicalSpace.Opens.map f).obj V))
  letI : G.PreservesHomology := moduleSheafPushforward_exact_of_iso R (asIso (restrictedProjection f V))
  letI := preservesHomology_comp F G
  exact preservesHomology_of_iso (pushforwardOpenRestrictionIso R f V).symm

/-- The actual degree-zero push unit is invertible after restricting over
a region where the source projection is a homeomorphism. -/
theorem openRestrictedPushUnit_isIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (V : TopologicalSpace.Opens Y)
    [HasDerivedCategory.{1} (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory.{1} (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory.{1} ((TopCat.of V).Sheaf (ModuleCat.{0} R))]
    [IsIso (restrictedProjection f V)] (A : X.Sheaf (ModuleCat.{0} R)) :
    IsIso ((topologicalRestriction R V).rightDerivedFunctorPlus.map
      (canonicalDegreeZeroPushUnit.{1, 1} R f A)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
  let G := topologicalRestriction R V
  letI : G.Additive := ⟨by intros; rfl⟩
  letI : G.PreservesHomology := openRestriction_exact R
    (openInclusion V) (openInclusion_isOpenEmbedding V)
  letI : (F ⋙ G).PreservesHomology := openRestrictedPushforward_exact R f V
  haveI := restrictedDerivedUnit_isIso F G (degreeZeroPlusObject R X A)
  dsimp only [canonicalDegreeZeroPushUnit]
  simp only [Functor.map_comp]
  infer_instance

/-- The actual normalized constant-coefficient derived unit is invertible
over any open region with a homeomorphic restricted source. -/
theorem openRestrictedConstantDerivedPush_isIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (V : TopologicalSpace.Opens Y)
    [HasDerivedCategory.{1} (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory.{1} (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory.{1} ((TopCat.of V).Sheaf (ModuleCat.{0} R))]
    [IsIso (restrictedProjection f V)] (A : ModuleCat.{0} R) :
    IsIso ((topologicalRestriction R V).rightDerivedFunctorPlus.map
      (canonicalConstantDerivedPush.{1, 1} R A f)) := by
  let G := topologicalRestriction R V
  letI : G.Additive := ⟨by intros; rfl⟩
  letI : G.PreservesHomology := openRestriction_exact R
    (openInclusion V) (openInclusion_isOpenEmbedding V)
  haveI : IsIso (G.map (constantModulePush R A f)) :=
    constantModulePush_openRestriction_isIso R A f V
  haveI := exactDerivedMap_single_isIso G 0 (constantModulePush R A f)
  haveI := openRestrictedPushUnit_isIso R f V (constantModuleSheaf R A X)
  dsimp only [canonicalConstantDerivedPush]
  rw [Functor.map_comp]
  infer_instance

end
end Submission.Lib.HS304OpenCoefficientTransport
