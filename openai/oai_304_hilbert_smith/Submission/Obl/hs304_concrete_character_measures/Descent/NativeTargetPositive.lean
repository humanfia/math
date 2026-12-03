-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeTargetPositive.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeTargetRigidity
import Submission.Obl.hs304_concrete_character_measures.Descent.ConstantTargetNonzero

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

local instance nativePositiveTargetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativePositiveTargetCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativePositiveTargetLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativePositiveTargetSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance nativePositiveTargetAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- A genuine natural automorphism of a source autoequivalence acts on
all framed native source-plane maps by one NONZERO real scalar. -/
theorem equivalenceChart_naturalIso_native_plane_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ≅ F) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (A : LocalCategory (T.localData (TestSpace.euclideanOpen (2 * j + 3) W)))
      (_e : (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) W))).obj A ≅
        Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).functor.obj
        (F.obj B) ⟶ A),
      (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) W)).functor.map
        (τ.hom.app B) ≫ b = c • b := by
  obtain ⟨c, hcne, hc⟩ := equivalenceChart_naturalIso_constantSingle_maps T W hW F τ
  refine ⟨c, hcne, ?_⟩
  intro A e B b
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let I := (T.inclusionDuality X).functor
  let J := localInclusion (T.localData X)
  let K := testInclusion X.top
  let η := nativeInclusionAmbientIso T X
  let t := (η.app (F.obj B)).inv
  have hn : K.map (τ.hom.app B) ≫ t = t ≫ J.map (I.map (τ.hom.app B)) :=
    η.inv.naturality (τ.hom.app B)
  have hplane (a : (F.obj B).obj ⟶ J.obj A) : K.map (τ.hom.app B) ≫ a = c • a := by
    apply (cancel_mono e.hom).mp
    simpa only [Category.assoc, Linear.smul_comp] using
      constantPlane_scalar_action X.top _ (K.map (τ.hom.app B)) c (hc 0 B) (a ≫ e.hom)
  have h₀ : (K.map (τ.hom.app B) ≫ t) ≫ J.map b = c • (t ≫ J.map b) := by
    simpa only [Category.assoc] using hplane (t ≫ J.map b)
  have h₁ : (t ≫ J.map (I.map (τ.hom.app B))) ≫ J.map b = c • (t ≫ J.map b) :=
    (congrArg (fun z => z ≫ J.map b) hn).symm.trans h₀
  have h₂ : t ≫ (J.map (I.map (τ.hom.app B)) ≫ J.map b) = t ≫ (c • J.map b) := by
    simpa only [Category.assoc, Linear.comp_smul] using h₁
  have h₃ := (cancel_epi t).mp h₂
  apply J.map_injective
  change J.map (I.map (τ.hom.app B)) ≫ J.map b = c • J.map b
  exact h₃

/-- The full native source pairing blocks of a genuine natural
automorphism have one STRICTLY POSITIVE square factor, with arbitrary
core objects in both slots and their actual local dual maps. -/
theorem equivalenceChart_naturalIso_native_pairing_blocks {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ≅ F) :
    let X := TestSpace.euclideanOpen (2 * j + 3) W
    let I := (T.inclusionDuality X).functor
    let E := T.localTheory.duality X
    ∃ c : ℝ, (0 < c * c) ∧
      ∀ (A : E.Form)
        (_e : (localInclusion (T.localData X)).obj A.obj ≅ Chart.coefficient X.top)
        (C B : TestCategory X.top)
        (a : I.obj (F.obj C) ⟶ A.obj) (b : I.obj (F.obj B) ⟶ A.obj),
        I.map (τ.hom.app C) ≫ (a ≫ A.pairing.hom ≫ E.map b) ≫ E.map (I.map (τ.hom.app B)) =
          (c * c) • (a ≫ A.pairing.hom ≫ E.map b) := by
  obtain ⟨c, hcne, hc⟩ := equivalenceChart_naturalIso_native_plane_maps T W hW F τ
  refine ⟨c, mul_self_pos.mpr hcne, ?_⟩
  intro A e C B a b
  exact target_scalar_pairing_block _
    (fun r f => T.localTheory.linear _ _ _ r f)
    A.pairing.hom a b _ _ c (hc A.obj e C a) (hc A.obj e B b)

end
end Submission.hs304_concrete_character_measures.Descent
