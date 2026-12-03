-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/IdentityScalars.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PostPushNormalization

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance identityScalarDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance identityScalarCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance identityScalarSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance identityScalarAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance identityScalarHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance

private def transportNaturalEnd {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) (τ : G ⟶ G) : F ⟶ F :=
  e.hom ≫ τ ≫ e.inv

private theorem transportedNaturalEnd_scalar {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Preadditive E] [Linear ℝ E]
    {F G : C ⥤ D} (e : F ≅ G) (τ : G ⟶ G) (K : D ⥤ E) (A : C) (c : ℝ)
    (hc : K.map ((transportNaturalEnd e τ).app A) = c • 𝟙 _) :
    K.map (τ.app A) = c • 𝟙 _ :=
  homology_map_scalar_of_conjugate K (e.app A).symm (τ.app A) c hc

/-- An identity-core natural endomorphism has one degreewise scalar on
the chart and the SAME scalar after every outgoing direct image. -/
theorem identityChart_naturalEnd_homology_scalar_outgoing {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (τ : 𝟭 (TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top) ⟶ 𝟭 _) (q : ℤ) :
    ∃ c : ℝ,
      (∀ A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top,
        (DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) q).map
          ((testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top).map (τ.app A)) = c • 𝟙 _) ∧
      ∀ (Y : TestSpace) (f : C(U, Y.top))
        (A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top),
        (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          ((derivedPush (TopCat.ofHom f)).map ((testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top).map (τ.app A))) =
          c • 𝟙 _ := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let k := ContinuousMap.id X.top
  let P := T.push X X k
  let a := (T.identityComparison X).some
  let δ : P.functor ⟶ P.functor := transportNaturalEnd a.iso τ
  obtain ⟨c, hc⟩ := connectedChart_nativePush_homology_scalar T U hU X k δ q
  refine ⟨c, ?_, ?_⟩
  · intro A
    let H := testInclusion X.top ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q
    exact transportedNaturalEnd_scalar a.iso τ H A c
      (show H.map (δ.app A) = c • 𝟙 _ from hc A)
  · intro Y f A
    let H := testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
    have h := postPush_homology_scalar_of_original_scalar T U hU X Y k f q δ c hc A
    exact transportedNaturalEnd_scalar a.iso τ H A c
      (show H.map (δ.app A) = c • 𝟙 _ from h)

/-- A pure source object whose point image has cohomology one degree
higher calibrates adjacent scalar degrees. A family of its shifts makes
the scalar independent of the degree. -/
theorem identityChart_naturalEnd_constant_scalar_of_probes {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hU : IsConnected (U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (hprobes : ∀ q : ℤ,
      ∃ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top)
        (V : RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top),
        Nonempty (B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) q).obj V) ∧
        ¬ IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) (q + 1)).obj
          ((derivedPush (TopCat.ofHom (ContinuousMap.const (TestSpace.euclideanOpen (2 * j + 3) U).top
            (⟨0, rfl⟩ : TestSpace.point.top)))).obj B.obj)))
    (τ : 𝟭 (TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top) ⟶ 𝟭 _) :
    ∃ c : ℝ,
      (∀ (q : ℤ) (A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top),
        (DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) q).map
          ((testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top).map (τ.app A)) = c • 𝟙 _) ∧
      ∀ (q : ℤ) (Y : TestSpace) (f : C(U, Y.top))
        (A : TestCategory (TestSpace.euclideanOpen (2 * j + 3) U).top),
        (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map
          ((derivedPush (TopCat.ofHom f)).map ((testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top).map (τ.app A))) =
          c • 𝟙 _ := by
  classical
  choose c hc using fun q => identityChart_naturalEnd_homology_scalar_outgoing T U hU τ q
  let J := testInclusion (TestSpace.euclideanOpen (2 * j + 3) U).top
  let f : C(U, TestSpace.point.top) := ContinuousMap.const _ ⟨0, rfl⟩
  let F := derivedPush (TopCat.ofHom f)
  letI := Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear (TopCat.ofHom f)
  have hstep (q : ℤ) : c (q + 1) = c q := by
    obtain ⟨B, V, ⟨e⟩, hB⟩ := hprobes q
    have hθ : J.map (τ.app B) = c q • 𝟙 B.obj :=
      ambientEnd_eq_scalar_of_single B.obj q V e _ (c q) ((hc q).1 B)
    let H := DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) (q + 1)
    have hpush : H.map (F.map (J.map (τ.app B))) = c q • 𝟙 _ := by
      erw [hθ, F.map_smul, F.map_id, H.map_smul, H.map_id]
    exact end_scalar_unique hB ((hc (q + 1)).2 TestSpace.point f B) hpush
  have hconstant (q : ℤ) : c q = c 0 := by
    induction q using Int.induction_on with
    | zero => rfl
    | succ n hn => exact (hstep n).trans hn
    | pred n hn =>
      exact (show c (- (n : ℤ) - 1) = c (- (n : ℤ)) by simpa using (hstep (- (n : ℤ) - 1)).symm).trans hn
  refine ⟨c 0, ?_, ?_⟩
  · intro q A
    simpa only [hconstant q] using (hc q).1 A
  · intro q Y f A
    simpa only [hconstant q] using (hc q).2 Y f A

end
end Submission.hs304_concrete_character_measures.Descent
