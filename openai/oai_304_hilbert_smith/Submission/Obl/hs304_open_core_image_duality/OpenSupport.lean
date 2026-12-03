-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/OpenSupport.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.DualSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openSupportChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openSupportModules : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

-- Adapted from this LOT tree, o004, session x0605, commit 3a2c572,
-- Submission/Obl/hs304_local_exclusion/TestOpenEmbedding.lean,
-- testInducingFullyFaithful, using the accepted fixed TestPush carrier.
def actualTestEmbeddingFullyFaithful {U X : TopCat.{0}}
    (i : U ⟶ X) (hi : Topology.IsEmbedding i) : (testPush i).FullyFaithful := by
  have h := (Functor.FullyFaithful.ofFullyFaithful (testInclusion U)).comp
    (AmbientSupport.Embeddings.derivedInducingFullyFaithful ℝ i hi.isInducing)
  change (testPush i ⋙ testInclusion X).FullyFaithful at h
  exact h.ofCompFaithful

variable {X U : TestSpace} (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
  (R : OpenRestriction X U i hi)

/-- The actual open counit holds for any cochain-pinned choice of restriction. -/
def openRestrictionCounitIso :
    derivedPush (TopCat.ofHom i) ⋙ R.functor ≅ 𝟭 (Ambient U.top) :=
  isoWhiskerLeft _ (openRestrictionPullbackComparison i hi R) ≪≫
    AmbientSupport.Embeddings.derivedInducingImageIso ℝ (TopCat.ofHom i)
      hi.isEmbedding.isInducing

/-- Any chosen open restriction is bijective on Hom into a compact-supported target. -/
theorem openRestriction_map_bijective (M N : Ambient X.top)
    (S : Set X.top) (hS : IsCompact S) (hSi : S ⊆ Set.range i)
    (hN : ∀ x : X.top, x ∉ S → ∀ n : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top N n) x)) :
    Function.Bijective (R.functor.map : (M ⟶ N) → _) := by
  haveI : T2Space X.top := testSpace_t2 X
  exact map_bijective_of_natIso (openRestrictionPullbackComparison i hi R) M N
    (supportedEmbedding_pullback_map_bijective (K := ℝ)
      (TopCat.ofHom i) hi.isEmbedding M N S hS hSi hN)

/-- Restriction off a support bound vanishes for the arbitrary supplied restriction. -/
theorem openRestriction_isZero_of_support (A : Ambient X.top) (S : Set X.top)
    (hdisj : ∀ u : U.top, i u ∉ S)
    (hA : ∀ x : X.top, x ∉ S → ∀ n : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top A n) x)) :
    IsZero (R.functor.obj A) :=
  (pullback_isZero_of_support (K := ℝ) (TopCat.ofHom i) A S hdisj hA).of_iso
    ((openRestrictionPullbackComparison i hi R).app A)

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))
  (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

include ce in
/-- The given local restriction is fully faithful on incoming core morphisms
whose target has compact support in the open image. -/
theorem localRestriction_core_map_bijective (A B : TestCategory X.top)
    (S : Set X.top) (hS : IsCompact S) (hSi : S ⊆ Set.range i)
    (hB : ∀ x : X.top, x ∉ S → ∀ n : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top B.obj n) x)) :
    Function.Bijective
      (((e X).functor ⋙ (M.restrict X U i hi).functor).map : (A ⟶ B) → _) := by
  haveI : T2Space X.top := testSpace_t2 X
  let F := (e X).functor ⋙ (M.restrict X U i hi).functor
  let c := coreRestrictionUnderlying M D e ce X U i hi
  have hr := openRestriction_map_bijective i hi (M.ambientRestriction X U i hi)
    A.obj B.obj S hS hSi hB
  have hright : Function.Bijective
      ((testInclusion X.top ⋙ (M.ambientRestriction X U i hi).functor).map : (A ⟶ B) → _) :=
    hr.comp ((testObjects X.top).fullyFaithfulι.map_bijective A B)
  have hleft := map_bijective_of_natIso c A B hright
  exact (Function.Bijective.of_comp_iff'
    ((L U).objects.fullyFaithfulι.map_bijective (F.obj A) (F.obj B)) F.map).mp hleft

end
end Submission.Obl.hs304_open_core_image_duality
