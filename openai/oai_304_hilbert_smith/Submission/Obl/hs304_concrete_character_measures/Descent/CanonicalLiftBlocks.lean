-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalLiftBlocks.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeTargetPositive
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalOpenSourceLift
import Submission.Obl.hs304_local_sheet_witt_comparison.ChartLineRestriction
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304CharacterRefinement
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance canonicalLiftBlocksDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalLiftBlocksCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalLiftBlocksLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance canonicalLiftBlocksSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance canonicalLiftBlocksAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- The two inverse open-adjunction defects in the CANONICAL global
lift pairing block reduce EXACTLY to one positive square. Its factor is
common to every framed plane form and all core source objects. -/
theorem canonicalOpen_lifts_pairing_block_pos {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (X : TestSpace)
    (i : C((TestSpace.euclideanOpen (2 * j + 3) W).top, X.top)) (hi : IsOpenEmbedding i) :
    let U := TestSpace.euclideanOpen (2 * j + 3) W
    let I := (T.inclusionDuality U).toDualityFunctor
    let P := T.push U X i
    let R := ((T.inclusionDuality X).toDualityFunctor.comp
      (T.localTheory.restrict X U i hi).toDualityFunctor)
    ∃ s : ℝ, 0 < s ∧ ∀ (A : (T.duality X).Form)
      (_c : (localInclusion (T.localData U)).obj (R.mapForm A).obj ≅ Chart.coefficient U.top)
      (C B : TestCategory U.top)
      (a : I.functor.obj C ⟶ (R.mapForm A).obj)
      (b : I.functor.obj B ⟶ (R.mapForm A).obj)
      (z : C ⟶ (T.duality U).obj B)
      (_hz : I.functor.map z ≫ (I.compare B).hom =
        a ≫ (R.mapForm A).pairing.hom ≫ (T.localTheory.duality U).map b),
      (canonicalOpenSourceClassEquiv T X U i hi C A.obj).symm a ≫ A.pairing.hom ≫
          (T.duality X).map ((canonicalOpenSourceClassEquiv T X U i hi B A.obj).symm b) =
        s • (P.functor.map z ≫ (P.compare B).hom) := by
  let U := TestSpace.euclideanOpen (2 * j + 3) W
  let I := (T.inclusionDuality U).toDualityFunctor
  let P := T.push U X i
  let R := (T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X U i hi).toDualityFunctor
  let E := T.localTheory.duality U
  let δ := openAdjunctionDefect T X U i hi
  obtain ⟨r, hrne, hr⟩ := equivalenceChart_naturalIso_native_plane_maps T W hW (𝟭 _) δ.symm
  have hrr : 0 < r * r := mul_self_pos.mpr hrne
  let ff := systemComparisonFullyFaithful T.localTheory (D := T.duality)
    T.inclusionDuality T.inclusionUnderlying U
  letI : I.functor.Faithful := ff.faithful
  let J := testInclusion X.top
  letI : (derivedPush (TopCat.ofHom i)).Linear ℝ :=
    Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear (TopCat.ofHom i)
  letI : (P.functor ⋙ J).Linear ℝ :=
    Functor.linear_of_iso ℝ (T.underlyingPush U X i).symm
  letI : P.functor.Linear ℝ := {
    map_smul := by
      intro C D f s
      apply J.map_injective
      change (P.functor ⋙ J).map (s • f) = s • (P.functor ⋙ J).map f
      exact Functor.map_smul _ s f
  }
  refine ⟨r * r, hrr, ?_⟩
  intro A c C B a b z hz
  have hlocal :
      (I.functor.map (δ.app C).inv ≫ a) ≫ (R.mapForm A).pairing.hom ≫
        E.map (I.functor.map (δ.app B).inv ≫ b) =
      (r * r) • (a ≫ (R.mapForm A).pairing.hom ≫ E.map b) := by
    simpa only [E.map_comp, Category.assoc] using target_scalar_pairing_block E
      (fun s f => T.localTheory.linear U _ _ s f)
      (R.mapForm A).pairing.hom a b (I.functor.map (δ.app C).inv)
      (I.functor.map (δ.app B).inv) r
      (hr (R.mapForm A).obj c C a) (hr (R.mapForm A).obj c B b)
  have hcore : (δ.app C).inv ≫ z ≫ (T.duality U).map (δ.app B).inv = (r * r) • z := by
    apply I.functor.map_injective
    apply (cancel_mono (I.compare B).hom).mp
    calc
      _ = (I.functor.map (δ.app C).inv ≫ a) ≫ (R.mapForm A).pairing.hom ≫
          E.map (I.functor.map (δ.app B).inv ≫ b) :=
        core_pairing_block_inverse_defect T U (R.mapForm A) C B a b z hz δ
      _ = (r * r) • (a ≫ (R.mapForm A).pairing.hom ≫ E.map b) := hlocal
      _ = (r * r) • (I.functor.map z ≫ (I.compare B).hom) :=
        congrArg (fun f => (r * r) • f) hz.symm
      _ = _ := by
        rw [Submission.Obl.hs304_local_sheet_witt_comparison.inclusionDuality_linear,
          Linear.smul_comp]
  have h := canonicalOpen_lifts_pairing_block T X U i hi A C B a b z hz
  change _ = P.functor.map ((δ.app C).inv ≫ z ≫ (T.duality U).map (δ.app B).inv) ≫
    (P.compare B).hom at h
  rw [hcore, P.functor.map_smul, Linear.smul_comp] at h
  exact h

end
end Submission.hs304_concrete_character_measures.Descent
