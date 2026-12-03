-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalSourceBlocks.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeTargetPositive
import Submission.Obl.hs304_concrete_character_measures.Descent.SourceActionBlocks

/-!
The actual canonical source action, rather than a chosen compatible
source action, scales every core pairing block by one positive factor.
The source form and its constant-plane frame are kept fixed.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance canonicalSourceBlocksDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalSourceBlocksCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalSourceBlocksLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance canonicalSourceBlocksSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance canonicalSourceBlocksAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- There is one positive inverse-square factor for ALL canonical
proper-source pairing blocks in the framed plane, with arbitrary core
objects in both slots. No cohomological equality is promoted to a derived
one: the exact source classes and the actual local dual appear throughout. -/
theorem canonicalProperSourceMap_pairing_blocks_pos {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (g : W ≃ₜ W) :
    let X := TestSpace.euclideanOpen (2 * j + 3) W
    let I := (T.inclusionDuality X).toDualityFunctor
    let P := T.push X X (g : C(W, W))
    let Q := (T.localTheory.proper X X (g : C(W, W)) g.isProperMap).toDualityFunctor
    let E := T.localTheory.duality X
    ∃ s : ℝ, 0 < s ∧
      ∀ (A : E.Form)
        (_c : (localInclusion (T.localData X)).obj A.obj ≅ Chart.coefficient X.top)
        (e : A.Isometry (Q.mapForm A))
        (C B : TestCategory X.top)
        (a : I.functor.obj C ⟶ A.obj) (b : I.functor.obj B ⟶ A.obj)
        (z : C ⟶ (T.duality X).obj B)
        (_hz : I.functor.map z ≫ (I.compare B).hom =
          a ≫ A.pairing.hom ≫ E.map b),
        canonicalProperSourceMap T X (g : C(W, W)) g.isProperMap A.obj e.iso a ≫
            A.pairing.hom ≫
            E.map (canonicalProperSourceMap T X (g : C(W, W)) g.isProperMap A.obj e.iso b) =
          s • (I.functor.map (P.functor.map z ≫ (P.compare B).hom) ≫
            (I.compare (P.functor.obj B)).hom) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let I := (T.inclusionDuality X).toDualityFunctor
  let P := T.push X X (g : C(W, W))
  let Q := (T.localTheory.proper X X (g : C(W, W)) g.isProperMap).toDualityFunctor
  let E := T.localTheory.duality X
  let α := (T.inclusionProper X X (g : C(W, W)) g.isProperMap).some
  let δ := properInclusionDefect T X X (g : C(W, W)) g.isProperMap α
  letI : P.functor.IsEquivalence :=
    Submission.Obl.hs304_translated_region_contraction.geometryHomeomorphPushEquivalence T X X g
  obtain ⟨r, hrne, hr⟩ := equivalenceChart_naturalIso_native_plane_maps T W hW P.functor δ
  have hrr : 0 < r * r := mul_self_pos.mpr hrne
  refine ⟨(r * r)⁻¹, inv_pos.mpr hrr, ?_⟩
  intro A c e C B a b z hz
  let ca := canonicalProperSourceMap T X (g : C(W, W)) g.isProperMap A.obj e.iso a
  let cb := canonicalProperSourceMap T X (g : C(W, W)) g.isProperMap A.obj e.iso b
  have ha : translatedCoreClass I P Q α A e a = r • ca := by
    exact (properTranslatedSourceMap_defect T X (g : C(W, W)) g.isProperMap α
      A.obj e.iso a).trans (hr A.obj c C ca)
  have hb : translatedCoreClass I P Q α A e b = r • cb := by
    exact (properTranslatedSourceMap_defect T X (g : C(W, W)) g.isProperMap α
      A.obj e.iso b).trans (hr A.obj c B cb)
  have hchosen := source_isometry_translates_core_pairing_block I P Q α A e a b z hz
  have hnorm : (r * r) • (ca ≫ A.pairing.hom ≫ E.map cb) =
      I.functor.map (P.functor.map z ≫ (P.compare B).hom) ≫
        (I.compare (P.functor.obj B)).hom := by
    calc
      _ = (r • ca) ≫ A.pairing.hom ≫ E.map (r • cb) := by
        rw [T.localTheory.linear]
        simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
        rfl
      _ = translatedCoreClass I P Q α A e a ≫ A.pairing.hom ≫
          E.map (translatedCoreClass I P Q α A e b) := by rw [ha, hb]
      _ = _ := hchosen
  have h := congrArg (fun f => (r * r)⁻¹ • f) hnorm
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt hrr), one_smul] using h

end
end Submission.hs304_concrete_character_measures.Descent
