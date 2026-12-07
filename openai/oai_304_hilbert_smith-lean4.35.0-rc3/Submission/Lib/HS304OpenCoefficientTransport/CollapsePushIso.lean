-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/CollapsePushIso.lean.
import Submission.Lib.HS304OpenCoefficientTransport.CollapseComparison
import Submission.Lib.HS304OpenCoefficientTransport.CollapseTopology
import Submission.Lib.HS304OpenCoefficientTransport.OpenRestrictedPush
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304OpenCoefficientTransport

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance collapsePushDerivedChoice (Z : TopCat.{0}) :
    HasDerivedCategory.{1} (CoeffSheaf ℝ Z) :=
  Submission.Lib.HS304SheafWitt.derivedChoice Z
local instance collapsePushRestrictionAdditive {Z : TopCat.{0}} (V : Opens Z) :
    (topologicalRestriction ℝ V).Additive := ⟨by intros; rfl⟩
local instance collapsePushSourceRestrictionAdditive {P X : TopCat.{0}}
    (f : P ⟶ X) (V : Opens X) :
    (sourcePreimageRestriction ℝ f V).Additive := ⟨by intros; rfl⟩
local instance collapsePushOpenModuleAdditive {U X : TopCat.{0}}
    (i : U ⟶ X) (hi : Topology.IsOpenEmbedding i) :
    (openModuleRestriction ℝ i hi).Additive := ⟨by intros; rfl⟩

/-- Open base change carries invertibility on the source preimage to
invertibility after direct image and restriction on the target. -/
theorem push_restricted_map_isIso {P X : TopCat.{0}} (f : P ⟶ X) (V : Opens X)
    {A B : DerivedSheaves (R := ℝ) P} (a : A ⟶ B)
    [IsIso ((topologicalRestriction ℝ ((Opens.map f).obj V)).rightDerivedFunctorPlus.map a)] :
    IsIso ((topologicalRestriction ℝ V).rightDerivedFunctorPlus.map
      ((derivedPushforward (R := ℝ) f).map a)) := by
  let e := derivedPushforwardOpenRestrictionIso ℝ f V
  haveI : IsIso (((sourcePreimageRestriction ℝ f V).rightDerivedFunctorPlus ⋙
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection f V)).rightDerivedFunctorPlus).map a) := by
    change IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection f V)).rightDerivedFunctorPlus.map
      ((topologicalRestriction ℝ ((Opens.map f).obj V)).rightDerivedFunctorPlus.map a))
    infer_instance
  exact (NatIso.isIso_map_iff e a).mpr inferInstance

/-- The specified coefficient-one collapse comparison is invertible after
restriction when the collapse is a homeomorphism over the source preimage. -/
theorem openCollapseCoefficientMap_isIso {S P X : TopCat.{0}}
    (c : S ⟶ P) (f : P ⟶ X) (V : Opens X)
    [IsIso (restrictedProjection c ((Opens.map f).obj V))] :
    IsIso ((topologicalRestriction ℝ V).rightDerivedFunctorPlus.map (collapseCoefficientMap c f)) := by
  haveI := openRestrictedConstantDerivedPush_isIso ℝ c ((Opens.map f).obj V)
    Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
  haveI := push_restricted_map_isIso f V
    (canonicalConstantDerivedPush ℝ Submission.Lib.HS304SheafCharacters.realComplexPlaneModule c)
  dsimp only [collapseCoefficientMap]
  rw [Functor.map_comp]
  infer_instance

/-- The same actual comparison using the accepted derived inverse image. -/
theorem puncturedCollapseCoefficientMap_isIso {S P X : TopCat.{0}}
    (c : S ⟶ P) (f : P ⟶ X) (V : Opens X)
    [IsIso (restrictedProjection c ((Opens.map f).obj V))] :
    IsIso (puncturedCollapseCoefficientMap c f (openInclusion V)) := by
  haveI : IsIso ((openModuleRestriction ℝ (openInclusion V)
      (openInclusion_isOpenEmbedding V)).rightDerivedFunctorPlus.map
        (collapseCoefficientMap c f)) := openCollapseCoefficientMap_isIso c f V
  exact (NatIso.isIso_map_iff
    (derivedOpenRestrictionPullbackIso ℝ (openInclusion V) (openInclusion_isOpenEmbedding V))
    (collapseCoefficientMap c f)).mp inferInstance

/-- Apply the collapse equations themselves to the canonical punctured
comparison; no isomorphism premise remains. -/
theorem collapse_puncturedCoefficientMap_isIso {E : Type} [TopologicalSpace E]
    {S X : TopCat.{0}} (e : OnePoint E ≃ₜ S) (W : Set E)
    (c : C(S, OnePoint W))
    (hinside : ∀ w : W, c (e (OnePoint.some w.val)) = OnePoint.some w)
    (houtside : ∀ x : E, x ∉ W → c (e (OnePoint.some x)) = OnePoint.infty)
    (hinfty : c (e OnePoint.infty) = OnePoint.infty)
    (f : TopCat.of (OnePoint W) ⟶ X) (V : Opens X)
    (hV : f OnePoint.infty ∉ V) :
    IsIso (puncturedCollapseCoefficientMap (TopCat.ofHom c) f (openInclusion V)) := by
  haveI : IsIso (restrictedProjection (TopCat.ofHom c) ((Opens.map f).obj V)) :=
    collapse_restrictedProjection_isIso e W c hinside houtside hinfty ((Opens.map f).obj V) hV
  exact puncturedCollapseCoefficientMap_isIso (TopCat.ofHom c) f V

end
end Submission.Lib.HS304OpenCoefficientTransport
