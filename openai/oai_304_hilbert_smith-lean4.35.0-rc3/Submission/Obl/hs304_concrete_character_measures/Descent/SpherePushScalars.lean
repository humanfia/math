-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/SpherePushScalars.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- Adapted from this LOT tree, o239/x1230, commit 60a75db4,
-- Submission/Obl/hs304_native_orbit_generator_isometry/SpherePushCohomology.lean.
-- The global scalar classification is imported from accepted o216.
import Submission.Obl.hs304_compact_character_class_covariance.SpherePushRigidity
import Submission.Obl.hs304_regular_ball_middle_duality.Restriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance scalarChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance scalarSheafLinear (Z : TopCat.{0}) :
    Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance scalarCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance scalarOpenAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance scalarOpenExact {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi
local instance scalarOpenLinear {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Linear ℝ where
  map_smul _ _ := rfl

/-- Transfer a scalar cohomology map through an actual cochain-pinned
restriction; the source derived object is arbitrary. -/
theorem cochainRestriction_homology_scalar {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (R : OpenRestriction X U i hi) (A : Ambient X.top) (u : End A)
    (q : ℤ) (c : ℝ)
    (hu : (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map u = c • 𝟙 _) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) q).map (R.functor.map u) =
      c • 𝟙 _ := by
  let e := Submission.Obl.hs304_regular_ball_middle_duality.restrictionHomologyIso
    (openSheafRestriction i hi) R.functor R.comparison q
  apply (cancel_mono (e.app A).hom).mp
  have hn := e.hom.naturality u
  change (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) q).map
      (R.functor.map u) ≫ (e.app A).hom =
    (e.app A).hom ≫ (openSheafRestriction i hi).map
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map u) at hn
  rw [hn, hu, (openSheafRestriction i hi).map_smul]
  erw [(openSheafRestriction i hi).map_id]
  simp

/-- The cochain-pinned actual punctured restriction carries the same
scalar on each degree, with no purity or acyclicity premise. -/
theorem restrictedSpherePush_homology_scalar {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (b : Y.top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (θ : testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f))
    (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture Y b).top) q).map
        ((restriction T Y b).map (θ.app A)) = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := Submission.Obl.hs304_compact_character_class_covariance.spherePush_naturalEnd_homology_scalar T Y f θ q
  refine ⟨c, ?_⟩
  intro A
  exact cochainRestriction_homology_scalar
    (punctureInclusion Y b) (punctureInclusion_open Y b)
    (T.localTheory.ambientRestriction Y (puncture Y b)
      (punctureInclusion Y b) (punctureInclusion_open Y b))
    ((derivedPush (TopCat.ofHom f)).obj A.obj) (θ.app A) q c (hc A)

end
end Submission.hs304_concrete_character_measures.Descent
