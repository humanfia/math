import Submission.Obl.hs304_compact_character_class_covariance.RoofPush
import Submission.Lib.HS304CompactSourceFunctors.OpenComparisons
import Submission.Lib.HS304CharacterGeometry.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance openFactorDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openFactorSourceRestriction {X Y : TopCat.{0}} (g : X ⟶ Y) (O : Opens Y) :
    (sourcePreimageRestriction ℝ g O).Additive where
  map_add := by intros; rfl
local instance openFactorTargetRestriction {Y : TopCat.{0}} (O : Opens Y) :
    (topologicalRestriction ℝ O).Additive where
  map_add := by intros; rfl

/-- Factor a literal open inclusion through any open embedding covering it. -/
def openRangeLift (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (O : Opens X.top) (hO : (O : Set X.top) ⊆ Set.range k) :
    C((openSpace X O).top, N.top) := by
  classical
  let f : (openSpace X O).top → N.top := fun x => Classical.choose (hO x.property)
  have hf (x : (openSpace X O).top) : k (f x) = x.val := Classical.choose_spec (hO x.property)
  refine ⟨f, hk.isEmbedding.continuous_iff.mpr ?_⟩
  have heq : k ∘ f = Subtype.val := funext hf
  rw [heq]
  exact continuous_subtype_val

theorem openRangeLift_comp (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (O : Opens X.top) (hO : (O : Set X.top) ⊆ Set.range k) :
    k.comp (openRangeLift X N k hk O hO) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C((openSpace X O).top, X.top)) := by
  ext x
  exact Classical.choose_spec (hO x.property)

theorem openRangeLift_isOpenEmbedding (X N : TestSpace) (k : C(N.top, X.top))
    (hk : IsOpenEmbedding k) (O : Opens X.top) (hO : (O : Set X.top) ⊆ Set.range k) :
    IsOpenEmbedding (openRangeLift X N k hk O hO) := by
  apply hk.of_comp
  change IsOpenEmbedding (k.comp (openRangeLift X N k hk O hO))
  rw [openRangeLift_comp X N k hk O hO]
  exact O.isOpen.isOpenEmbedding_subtypeVal

/-- The accepted composition comparison for actual derived restriction,
with the endpoints in the germ-calculus presentation. -/
def derivedRestrictionCompIso (X N W : TestSpace)
    (k : C(N.top, X.top)) (l : C(W.top, N.top))
    (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l) :
    derivedRestriction (TopCat.ofHom k) hk ⋙ derivedRestriction (TopCat.ofHom l) hl ≅
      derivedRestriction (TopCat.ofHom (k.comp l)) (hk.comp hl) :=
  ambientOpenRestrictionComposition X N W k l hk hl (hk.comp hl)

def openRangeRestrictionIso (X N : TestSpace) (k : C(N.top, X.top))
    (hk : IsOpenEmbedding k) (O : Opens X.top) (hO : (O : Set X.top) ⊆ Set.range k) :
    derivedRestriction (TopCat.ofHom k) hk ⋙
      derivedRestriction (TopCat.ofHom (openRangeLift X N k hk O hO))
        (openRangeLift_isOpenEmbedding X N k hk O hO) ≅ restrictTo O := by
  have e := derivedRestrictionCompIso X N (openSpace X O) k
    (openRangeLift X N k hk O hO) hk (openRangeLift_isOpenEmbedding X N k hk O hO)
  simpa only [openRangeLift_comp, restrictTo, topologicalRestriction, coefficientRestriction,
    derivedRestriction, restrictionSh, openInclusion] using e

/-- Restriction of direct image to a target open factors through ANY source
open embedding that contains its entire source preimage. Only naturality of
this factorization is needed to carry global model expressions. -/
def pushRestrictionFactorIso (X Y N : TestSpace) (g : C(X.top, Y.top))
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k) (O : Opens Y.top)
    (hO : g ⁻¹' (O : Set Y.top) ⊆ Set.range k) :
    derivedPush (TopCat.ofHom g) ⋙ restrictTo O ≅
      derivedRestriction (TopCat.ofHom k) hk ⋙
        (derivedRestriction
          (TopCat.ofHom (openRangeLift X N k hk ((Opens.map (TopCat.ofHom g)).obj O) hO))
          (openRangeLift_isOpenEmbedding X N k hk ((Opens.map (TopCat.ofHom g)).obj O) hO) ⋙
            derivedPush (restrictedProjection (TopCat.ofHom g) O)) := by
  let P := (Opens.map (TopCat.ofHom g)).obj O
  let l := openRangeLift X N k hk P hO
  let hl := openRangeLift_isOpenEmbedding X N k hk P hO
  have e : (sourcePreimageRestriction ℝ (TopCat.ofHom g) O).rightDerivedFunctorPlus ≅
      derivedRestriction (TopCat.ofHom k) hk ⋙ derivedRestriction (TopCat.ofHom l) hl := by
    have e := (derivedRestrictionCompIso X N (openSpace X P) k l hk hl).symm
    simpa only [l, openRangeLift_comp, sourcePreimageRestriction, coefficientRestriction,
      derivedRestriction, restrictionSh, openInclusion] using e
  exact derivedPushforwardOpenRestrictionIso ℝ (TopCat.ofHom g) O ≪≫
    Functor.isoWhiskerRight e (derivedPush (restrictedProjection (TopCat.ofHom g) O)) ≪≫
    Functor.associator _ _ _

end
end Submission.Obl.hs304_compact_character_class_covariance
