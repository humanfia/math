-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PureSourceNorms.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PureSourceDefects

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance pureSourceNormsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pureSourceNormsCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pureSourceNormsTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X

/-- The specified native push is real-linear, as follows from its exact
scalar action on identities. No ordinary push exactness is required. -/
theorem nativePush_linear {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) : (T.push X Y f).functor.Linear ℝ := by
  apply (Functor.linear_iff ℝ (T.push X Y f).functor).mpr
  intro B c
  exact nativePush_map_exact_scalar T X Y f (c • 𝟙 B) c rfl

/-- A common exact source scalar gives a nonnegative square for the full
pairing block after any specified native outgoing push. The dual is the
actual source dual, with its scalar supplied by Geometry.linear. -/
theorem nativePush_scalar_pairing_block_norm {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) (f : C(X.top, Y.top))
    {B C₀ : TestCategory X.top} (a : End B) (b : End C₀)
    (p : B ⟶ (T.duality X).obj C₀) (c : ℝ)
    (ha : a = c • 𝟙 _) (hb : b = c • 𝟙 _) :
    (T.push X Y f).functor.map (a ≫ p ≫ (T.duality X).map b) =
        (c * c) • (T.push X Y f).functor.map p ∧ 0 ≤ c * c := by
  letI := nativePush_linear T X Y f
  have hd : (T.duality X).map b = c • 𝟙 _ := by
    rw [hb, T.linear, Duality.map_id]
  exact scalar_pairing_block_norm (T.push X Y f).functor a b p c ha hd

/-- Every genuine natural endomorphism of the homeomorphism push has
ONE nonnegative pairing-block factor on all single-degree chart cutoffs,
after an arbitrary native outgoing push. This also applies to the exact
inclusion/proper defect, and retains both of its actual dual factors. -/
theorem chart_homeo_single_pairing_norm {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (g : W ≃ₜ W) (q : ℤ)
    (ω : (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor)
    (Y : TestSpace) (f : C(W, Y.top)) :
    let X := TestSpace.euclideanOpen (2 * j + 3) W
    let G := (T.push X X (g : C(W, W))).functor
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (B : TestCategory X.top) (F : RealSheaf X.top)
        (_eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj F)
        (C₀ : TestCategory X.top) (F' : RealSheaf X.top)
        (_eC : C₀.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj F')
        (p : G.obj B ⟶ (T.duality X).obj (G.obj C₀)),
        (T.push X Y f).functor.map (ω.app B ≫ p ≫ (T.duality X).map (ω.app C₀)) =
          c • (T.push X Y f).functor.map p := by
  obtain ⟨c, hc⟩ := chart_homeo_naturalEnd_single_scalar T W hW g q ω
  refine ⟨c * c, mul_self_nonneg c, ?_⟩
  intro B F eB C₀ F' eC p
  exact (nativePush_scalar_pairing_block_norm T
    (TestSpace.euclideanOpen (2 * j + 3) W) Y f
    (ω.app B) (ω.app C₀) p c (hc B F eB) (hc C₀ F' eC)).1

end
end Submission.hs304_concrete_character_measures.Descent
