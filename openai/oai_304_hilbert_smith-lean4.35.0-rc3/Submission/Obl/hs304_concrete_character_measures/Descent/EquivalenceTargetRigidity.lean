-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/EquivalenceTargetRigidity.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ConstantTargetRigidity

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance equivalenceTargetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance equivalenceTargetCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance equivalenceTargetSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance equivalenceTargetAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- Full left whiskering extends a natural endomorphism of an
autoequivalence to the identity functor on the target category. -/
def targetIdentityNatEnd {C : Type*} [Category* C]
    (F : C ⥤ C) [F.IsEquivalence] (τ : F ⟶ F) : 𝟭 C ⟶ 𝟭 C :=
  ((Functor.whiskeringLeft C C C).obj F).preimage
    (F.rightUnitor.hom ≫ τ ≫ F.rightUnitor.inv)

theorem targetIdentityNatEnd_app {C : Type*} [Category* C]
    (F : C ⥤ C) [F.IsEquivalence] (τ : F ⟶ F) (A : C) :
    (targetIdentityNatEnd F τ).app (F.obj A) = τ.app A := by
  have h := congrArg (fun η => η.app A)
    (((Functor.whiskeringLeft C C C).obj F).map_preimage
      (F.rightUnitor.hom ≫ τ ≫ F.rightUnitor.inv))
  change (targetIdentityNatEnd F τ).app (F.obj A) =
    𝟙 _ ≫ τ.app A ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

/-- One scalar controls the exact action of a natural endomorphism of
ANY chart-core autoequivalence on maps into shifted constant lines. -/
theorem equivalenceChart_naturalEnd_constantSingle_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ⟶ F) :
    ∃ c : ℝ, ∀ (q : ℤ)
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : (F.obj B).obj ⟶ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top) q).obj
          (realConstant (TestSpace.euclideanOpen (2 * j + 3) W).top)),
      (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
        (τ.app B) ≫ b = c • b := by
  obtain ⟨c, hc⟩ := identityChart_naturalEnd_constantSingle_maps T W hW
    (targetIdentityNatEnd F τ)
  refine ⟨c, ?_⟩
  intro q B b
  have h := hc q (F.obj B) b
  simpa only [targetIdentityNatEnd_app] using h

/-- The same scalar works for any specified constant-line frame, and
for its orthogonal double. No purity of the core source is required. -/
theorem equivalenceChart_naturalEnd_framedDouble_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ⟶ F) :
    ∃ c : ℝ, ∀ (q : ℤ)
      (L : Ambient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (e : L ≅ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top) q).obj
          (realConstant (TestSpace.euclideanOpen (2 * j + 3) W).top))
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top),
      (∀ b : (F.obj B).obj ⟶ L,
        (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
          (τ.app B) ≫ b = c • b) ∧
      ∀ b : (F.obj B).obj ⟶ L ⊞ L,
        (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
          (τ.app B) ≫ b = c • b := by
  obtain ⟨c, hc⟩ := equivalenceChart_naturalEnd_constantSingle_maps T W hW F τ
  refine ⟨c, ?_⟩
  intro q L e B
  let J := testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top
  have hL (b : (F.obj B).obj ⟶ L) : J.map (τ.app B) ≫ b = c • b := by
    apply (cancel_mono e.hom).mp
    simpa only [Category.assoc, Linear.smul_comp] using hc q B (b ≫ e.hom)
  refine ⟨hL, ?_⟩
  intro b
  apply biprod.hom_ext
  · simpa only [Category.assoc, Linear.smul_comp] using hL (b ≫ biprod.fst)
  · simpa only [Category.assoc, Linear.smul_comp] using hL (b ≫ biprod.snd)

end
end Submission.hs304_concrete_character_measures.Descent
