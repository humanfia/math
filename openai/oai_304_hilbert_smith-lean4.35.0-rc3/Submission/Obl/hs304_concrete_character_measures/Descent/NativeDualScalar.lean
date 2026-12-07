-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeDualScalar.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeAdjointScalar
import Submission.Obl.hs304_concrete_character_measures.Descent.DualComponents

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DualityComparisons

noncomputable section

local instance nativeDualScalarChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativeDualScalarCore (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance nativeDualScalarLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeDualScalarSheafLinear (Z : TopCat.{0}) :
    Linear ℝ (RealSheaf Z) := realSheafLinear Z

/-- The actual dual map of a global native comparison acts by a scalar on
every cohomology sheaf, for every source object. No form on that object is
required, and no claim about duality preserving arbitrary ghosts is used. -/
theorem restrictedPushNatEnd_dual_homology_scalar {j : ℕ} (T : Geometry j)
    (X : TestSpace) (b : X.top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (ω : (T.push _ X f).functor ⟶ (T.push _ X f).functor) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q).map
        ((localInclusion (T.localData (puncture X b))).map
          ((T.localTheory.duality (puncture X b)).map
            ((restrictedCoreFunctor T X b).functor.map (ω.app A)))) = c • 𝟙 _ := by
  let S := TestSpace.sphere (2 * j + 3)
  let P := T.push S X f
  let G := restrictedCoreFunctor T X b
  let H := localInclusion (T.localData (puncture X b)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q
  obtain ⟨c, hc⟩ := restrictedPushNatEnd_homology_scalar T X b f (dualityNatEnd P ω) q
  refine ⟨c, ?_⟩
  intro A
  let e := (P.comp G).compare A
  have hn := map_dualityNatEnd_app_compare P G ω A
  apply (cancel_epi (H.mapIso e).hom).mp
  change H.map e.hom ≫ H.map ((T.localTheory.duality (puncture X b)).map
      (G.functor.map (ω.app A))) = H.map e.hom ≫ (c • 𝟙 _)
  rw [← H.map_comp, ← hn, H.map_comp]
  erw [hc ((T.duality S).obj A)]
  change (c • 𝟙 _) ≫ H.map e.hom = H.map e.hom ≫ (c • 𝟙 _)
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]

end
end Submission.hs304_concrete_character_measures.Descent
