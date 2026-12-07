-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ConstantTargetRigidity.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.IntervalDegreeCalibration
import Submission.Obl.hs304_concrete_character_measures.Descent.CutoffMaps
import Submission.Obl.hs304_native_cover_cofinality.CutoffFactorization

/-!
Exact action of identity-core natural transformations on arrows into a
constant single. The source may have several nonzero cohomology sheaves.
The proof factors the arrow through a compact core single near the source
support; it does not assert faithfulness of derived cohomology.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance constantTargetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantTargetCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance constantTargetSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance constantTargetAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- Every arrow from a compactly supported derived object to a constant
single factors through a genuine core single in the same degree. -/
theorem chart_constantSingle_factorization
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Opens E) (A : Ambient (TopCat.of W))
    (S : Set W) (hS : IsCompact S) (hA : SupportedIn (TopCat.of W) A S)
    (q : ℤ) (b : A ⟶ (DerivedCategory.Plus.singleFunctor
      (RealSheaf (TopCat.of W)) q).obj (realConstant (TopCat.of W))) :
    ∃ (C : TestCategory (TopCat.of W)) (V : RealSheaf (TopCat.of W))
      (_eC : C.obj ≅ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TopCat.of W)) q).obj V)
      (a : A ⟶ C.obj)
      (s : C.obj ⟶ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TopCat.of W)) q).obj (realConstant (TopCat.of W))),
      a ≫ s = b := by
  obtain ⟨U, K, hU, hK, hUK, hSU, _hKc, htest⟩ :=
    exists_chart_core_cutoff E W S hS
  let X := TopCat.of W
  let O : Opens X := ⟨U, hU⟩
  let i := openInclusion O
  have hi := openInclusion_isOpenEmbedding O
  let V : RealSheaf X := cutoffCoefficientSheaf X K U
  let Z : Ambient X := (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj V
  let P : Ambient X := (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj (realConstant X)
  have hZ : testObjects X Z := cutoffSingle_mem_test X K U htest q
  let C : TestCategory X := ⟨Z, hZ⟩
  let s : Z ⟶ P := cutoffToConstantSingle X K U hK hU hUK q
  have hiU : Set.range i ⊆ U := by
    rintro x ⟨y, rfl⟩
    exact y.property
  have hPB₀ := cutoffToConstantSingle_pullback_isIso_of_range
    (X := X) (N := TopCat.of O) K U hK hU hUK i hiU q
  have hPB : IsIso ((derivedPullback (R := ℝ) i).map s) :=
    hPB₀
  have hR : IsIso ((derivedRestriction i hi).map s) :=
    (NatIso.isIso_map_iff (derivedOpenRestrictionPullbackIso ℝ i hi) s).mpr hPB
  obtain ⟨a, ha⟩ := Submission.Obl.hs304_native_cover_cofinality.factor_through_cutoff
    i hi A P Z S (by intro x hx; exact ⟨⟨x, hSU hx⟩, rfl⟩) hA s hR b
  exact ⟨C, cutoffCoefficientSheaf X K U, Iso.refl _, a, s, ha⟩

/-- One real scalar controls the EXACT action of an identity-core natural
endomorphism on every arrow into every shifted constant line. Arbitrary
bounded derived sources are allowed; no purity of the source is assumed. -/
theorem identityChart_naturalEnd_constantSingle_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (τ : 𝟭 (TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top) ⟶ 𝟭 _) :
    ∃ c : ℝ, ∀ (q : ℤ)
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : B.obj ⟶ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top) q).obj
          (realConstant (TestSpace.euclideanOpen (2 * j + 3) W).top)),
      (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
        (τ.app B) ≫ b = c • b := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let J := testInclusion X.top
  obtain ⟨c, hc, _⟩ := identityChart_naturalEnd_homology_scalar_all_degrees T W hW τ
  refine ⟨c, ?_⟩
  intro q B b
  obtain ⟨S, hS, hB⟩ := (T.localData X).testCompactSupport B
  obtain ⟨C, V, eC, a, s, has⟩ := chart_constantSingle_factorization
    (EuclideanSpace ℝ (Fin (2 * j + 3))) W B.obj S hS hB q b
  have hC : J.map (τ.app C) = c • 𝟙 C.obj :=
    ambientEnd_eq_scalar_of_single C.obj q V eC _ c (hc q C)
  let a' : B ⟶ C := ObjectProperty.homMk a
  have hn := congrArg J.map (τ.naturality a')
  change a ≫ J.map (τ.app C) = J.map (τ.app B) ≫ a at hn
  change J.map (τ.app B) ≫ b = c • b
  calc
    _ = J.map (τ.app B) ≫ (a ≫ s) :=
      congrArg (fun z => J.map (τ.app B) ≫ z) has.symm
    _ = (J.map (τ.app B) ≫ a) ≫ s := (Category.assoc _ _ _).symm
    _ = (a ≫ J.map (τ.app C)) ≫ s := congrArg (fun z => z ≫ s) hn.symm
    _ = (a ≫ (c • 𝟙 C.obj)) ≫ s :=
      congrArg (fun z : End C.obj => (a ≫ z) ≫ s) hC
    _ = c • (a ≫ s) := by
      simp only [Linear.comp_smul, Category.comp_id, Linear.smul_comp]
    _ = c • b := congrArg (fun z => c • z) has

end
end Submission.hs304_concrete_character_measures.Descent
