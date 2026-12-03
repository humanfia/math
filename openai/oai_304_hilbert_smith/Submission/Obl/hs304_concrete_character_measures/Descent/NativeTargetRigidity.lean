-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeTargetRigidity.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PlaneTargetRigidity
import Submission.Obl.hs304_concrete_character_measures.Descent.ProperCoreComparison
import Submission.Obl.hs304_concrete_character_measures.Descent.OpenLiftPairings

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

local instance nativeTargetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeTargetCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeTargetLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeTargetSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance nativeTargetAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- Exact plane-target rigidity after the specified native local
inclusion, retaining its actual ambient comparison. -/
theorem equivalenceChart_naturalEnd_native_plane_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ⟶ F) :
    ∃ c : ℝ, ∀ (A : LocalCategory (T.localData (TestSpace.euclideanOpen (2 * j + 3) W)))
      (_e : (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) W))).obj A ≅
        Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).functor.obj
        (F.obj B) ⟶ A),
      (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).functor.map
        (τ.app B) ≫ b = c • b := by
  obtain ⟨c, hc⟩ := equivalenceChart_naturalEnd_plane_maps T W hW F τ
  refine ⟨c, ?_⟩
  intro A e B b
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let I := (T.inclusionDuality X).functor
  let J := localInclusion (T.localData X)
  let K := testInclusion X.top
  let η := nativeInclusionAmbientIso T X
  let t := (η.app (F.obj B)).inv
  have hn : K.map (τ.app B) ≫ t = t ≫ J.map (I.map (τ.app B)) :=
    η.inv.naturality (τ.app B)
  have h : K.map (τ.app B) ≫ (t ≫ J.map b) = c • (t ≫ J.map b) :=
    hc B (J.obj A) e (t ≫ J.map b)
  have h₀ : (K.map (τ.app B) ≫ t) ≫ J.map b = c • (t ≫ J.map b) := by
    simpa only [Category.assoc] using h
  have h₁ : (t ≫ J.map (I.map (τ.app B))) ≫ J.map b = c • (t ≫ J.map b) :=
    (congrArg (fun z => z ≫ J.map b) hn).symm.trans h₀
  have h₂ : t ≫ (J.map (I.map (τ.app B)) ≫ J.map b) = t ≫ (c • J.map b) := by
    simpa only [Category.assoc, Linear.comp_smul] using h₁
  have h₃ := (cancel_epi t).mp h₂
  apply J.map_injective
  change J.map (I.map (τ.app B)) ≫ J.map b = c • J.map b
  exact h₃

/-- Exact comparison action on native source maps for the actual
whole-chart homeomorphism push; arbitrary core source objects are allowed. -/
theorem homeoChart_naturalEnd_native_plane_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (g : W ≃ₜ W)
    (τ : (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor) :
    ∃ c : ℝ, ∀ (A : LocalCategory (T.localData (TestSpace.euclideanOpen (2 * j + 3) W)))
      (_e : (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) W))).obj A ≅
        Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).functor.obj
        ((T.push (TestSpace.euclideanOpen (2 * j + 3) W)
          (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor.obj B) ⟶ A),
      (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).functor.map
        (τ.app B) ≫ b = c • b := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let P := (T.push X X (g : C(W, W))).functor
  letI : P.IsEquivalence :=
    Submission.Obl.hs304_translated_region_contraction.geometryHomeomorphPushEquivalence T X X g
  exact equivalenceChart_naturalEnd_native_plane_maps T W hW P τ

section Blocks

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] [HasShift C ℤ]
  (D : Duality C)

/-- Exact scalar action on the two source classes controls their full
pairing block, with the ACTUAL dual and without purity of either source. -/
theorem target_scalar_pairing_block
    (hD : ∀ {U V : C} (r : ℝ) (f : U ⟶ V), D.map (r • f) = r • D.map f)
    {U V A : C} (p : A ⟶ D.obj A) (a : U ⟶ A) (b : V ⟶ A)
    (u : End U) (v : End V) (c : ℝ)
    (ha : u ≫ a = c • a) (hb : v ≫ b = c • b) :
    u ≫ (a ≫ p ≫ D.map b) ≫ D.map v = (c * c) • (a ≫ p ≫ D.map b) := by
  calc
    _ = (u ≫ a) ≫ p ≫ D.map (v ≫ b) := by
      simp only [Duality.map_comp, Category.assoc]
    _ = (c • a) ≫ p ≫ D.map (c • b) := by rw [ha, hb]
    _ = _ := by
      rw [hD]
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]

end Blocks

/-- The same exact nonnegative square controls every full native
source-plane block. This includes arbitrary core cutoffs in both slots
and their ACTUAL local dual maps. -/
theorem equivalenceChart_naturalEnd_native_pairing_blocks {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ⟶ F) :
    let X := TestSpace.euclideanOpen (2 * j + 3) W
    let I := (T.inclusionDuality X).functor
    let E := T.localTheory.duality X
    ∃ c : ℝ, (0 ≤ c * c) ∧
      ∀ (A : E.Form)
        (_e : (localInclusion (T.localData X)).obj A.obj ≅ Chart.coefficient X.top)
        (C B : TestCategory X.top)
        (a : I.obj (F.obj C) ⟶ A.obj) (b : I.obj (F.obj B) ⟶ A.obj),
        I.map (τ.app C) ≫ (a ≫ A.pairing.hom ≫ E.map b) ≫ E.map (I.map (τ.app B)) =
          (c * c) • (a ≫ A.pairing.hom ≫ E.map b) := by
  obtain ⟨c, hc⟩ := equivalenceChart_naturalEnd_native_plane_maps T W hW F τ
  refine ⟨c, mul_self_nonneg c, ?_⟩
  intro A e C B a b
  exact target_scalar_pairing_block _
    (fun r f => T.localTheory.linear _ _ _ r f)
    A.pairing.hom a b _ _ c (hc A.obj e C a) (hc A.obj e B b)

end
end Submission.hs304_concrete_character_measures.Descent
