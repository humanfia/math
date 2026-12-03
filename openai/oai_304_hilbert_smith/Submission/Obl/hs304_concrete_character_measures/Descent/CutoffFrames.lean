-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CutoffFrames.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompactChartCutoffs
import Submission.Obl.hs304_compact_character_class_covariance.ConstantPullback
import Submission.Obl.hs304_compact_character_class_covariance.PullbackFactor
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus.Poly
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cutoffFrameDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance cutoffFrameCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance cutoffFrameIsoClosed (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- The actual inverse image of the cutoff sheaf is constant on every
open subset of its open piece. -/
def cutoffPullbackCoefficientIso (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (O : Opens X) (hOU : (O : Set X) ⊆ U) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (openInclusion O)).obj
        (cutoffCoefficientSheaf X C U) ≅ realConstant (TopCat.of O) := by
  let R := coefficientRestriction ℝ O
  let a := cutoffCoefficientInclusion X C U hC hU hUC ≫
    (realConstantLocallyConstantIso X).inv
  haveI : IsIso (R.map (cutoffCoefficientInclusion X C U hC hU hUC)) :=
    cutoffCoefficientInclusion_restriction_isIso_of_le X C U hC hU hUC O hOU
  haveI : IsIso (R.map a) := by
    dsimp only [a]
    rw [R.map_comp]
    infer_instance
  let e := openRestrictionPullbackIso ℝ (openInclusion O) (openInclusion_isOpenEmbedding O)
  exact (e.app _).symm ≪≫ asIso (R.map a) ≪≫ e.app _ ≪≫
    Submission.Obl.hs304_verdier_core_stability.constantPullbackIso (openInclusion O)

/-- A cutoff single has a local constant frame in its actual cochain degree. -/
def cutoffPullbackSingleIso (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (O : Opens X) (hOU : (O : Set X) ⊆ U) (q : ℤ) :
    (derivedPullback (R := ℝ) (openInclusion O)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
          (cutoffCoefficientSheaf X C U)) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of O)) q).obj
        (realConstant (TopCat.of O)) :=
  derivedPullbackSingleIso (openInclusion O) q _ ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of O)) q).mapIso
      (cutoffPullbackCoefficientIso X C U hC hU hUC O hOU)

/-- The same frame pulls back along every actual map whose range lies
in the cutoff's open piece, including non-literal open embeddings. -/
def cutoffPullbackSingleIso_of_range {X N : TopCat.{0}} (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (k : N ⟶ X) (hkU : Set.range k ⊆ U) (q : ℤ) :
    (derivedPullback (R := ℝ) k).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
          (cutoffCoefficientSheaf X C U)) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf N) q).obj (realConstant N) := by
  let O : Opens X := ⟨U, hU⟩
  let r : N ⟶ TopCat.of O :=
    TopCat.ofHom ⟨fun x => ⟨k x, hkU ⟨x, rfl⟩⟩, k.hom.continuous.subtype_mk _⟩
  let e := Submission.Obl.hs304_compact_character_class_covariance.derivedPullbackFactorIso
    (openInclusion O) k r (by ext x; rfl)
  exact e.app _ ≪≫ (derivedPullback (R := ℝ) r).mapIso
      (cutoffPullbackSingleIso X C U hC hU hUC O Set.Subset.rfl q) ≪≫
    Submission.Obl.hs304_compact_character_class_covariance.derivedConstantPullbackIso r q

/-- Core membership of the cutoff kernel propagates to every single degree. -/
theorem cutoffSingle_mem_test (X : TopCat.{0}) (C U : Set X)
    (h : testObjects X (cutoffCoefficientComplex X C U)) (q : ℤ) :
    testObjects X ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
      (cutoffCoefficientSheaf X C U)) := by
  exact (testObjects X).prop_of_iso
    (((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso
      (-q) q 0 (by omega)).app (cutoffCoefficientSheaf X C U))
    ((testObjects X).le_shift (-q) _ h)

/-- A compact subset of an open finite-dimensional chart has a core SINGLE
with a constant frame in a neighborhood, in every cochain degree. -/
theorem exists_chart_core_single_frame
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Opens E) (F : Set W) (hF : IsCompact F) (q : ℤ) :
    ∃ (O : Opens (TopCat.of W)) (_hFO : F ⊆ (O : Set W))
      (G : RealSheaf (TopCat.of W)) (B : TestCategory (TopCat.of W)),
      Nonempty (B.obj ≅
        (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of W)) q).obj G) ∧
      Nonempty ((derivedPullback (R := ℝ) (openInclusion O)).obj B.obj ≅
        (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of O)) q).obj
          (realConstant (TopCat.of O))) := by
  obtain ⟨U, C, hU, hC, hUC, hFU, _hCc, htest⟩ :=
    exists_chart_core_cutoff E W F hF
  let O : Opens (TopCat.of W) := ⟨U, hU⟩
  let B : TestCategory (TopCat.of W) :=
    ⟨_, cutoffSingle_mem_test (TopCat.of W) C U htest q⟩
  exact ⟨O, hFU, cutoffCoefficientSheaf (TopCat.of W) C U, B, ⟨Iso.refl _⟩,
    ⟨cutoffPullbackSingleIso (TopCat.of W) C U hC hU hUC O Set.Subset.rfl q⟩⟩

end
end Submission.hs304_concrete_character_measures.Descent
