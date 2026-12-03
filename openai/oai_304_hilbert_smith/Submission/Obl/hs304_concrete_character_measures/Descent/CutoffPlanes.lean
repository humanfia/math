-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CutoffPlanes.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CutoffMaps
import Submission.Obl.hs304_native_character_projectors_of_generator.PlaneCoefficient

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus.Poly
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cutoffPlaneDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance cutoffPlaneCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance cutoffPlaneConstantAdditive (X : TopCat.{0}) :
    (constantComplexFunctor X).Additive :=
  Submission.Obl.hs304_native_character_projectors_of_generator.constantComplexFunctor_additive X

/-- The literal compact-source real-line cutoff. -/
def cutoffCoreLine (X : TopCat.{0}) (C U : Set X)
    (htest : testObjects X (cutoffCoefficientComplex X C U)) : TestCategory X :=
  ⟨cutoffCoefficientComplex X C U, htest⟩

/-- Keep the chosen compact-source biproduct fixed across importing modules. -/
def cutoffCorePlane (X : TopCat.{0}) (C U : Set X)
    (htest : testObjects X (cutoffCoefficientComplex X C U)) : TestCategory X :=
  cutoffCoreLine X C U htest ⊞ cutoffCoreLine X C U htest

/-- The fixed two-axis map from two compact cutoff lines to the actual
constant coefficient plane. -/
def cutoffPlaneMap (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (htest : testObjects X (cutoffCoefficientComplex X C U)) :
    (testInclusion X).obj (cutoffCorePlane X C U htest) ⟶
      Chart.coefficient X :=
  (testInclusion X).map biprod.fst ≫ cutoffToConstantSingle X C U hC hU hUC 0 ≫
      (constantComplexFunctor X).map realAxis +
    (testInclusion X).map biprod.snd ≫ cutoffToConstantSingle X C U hC hU hUC 0 ≫
      (constantComplexFunctor X).map imaginaryAxis

/-- The specified plane cutoff map is invertible on every source map
landing inside its open piece. The two coordinate lines use the same
actual cutoff inclusion. -/
theorem cutoffPlaneMap_pullback_isIso_of_range {X N : TopCat.{0}} (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (htest : testObjects X (cutoffCoefficientComplex X C U))
    (k : N ⟶ X) (hkU : Set.range k ⊆ U) :
    IsIso ((derivedPullback (R := ℝ) k).map (cutoffPlaneMap X C U hC hU hUC htest)) := by
  let R := derivedPullback (R := ℝ) k
  let H := testInclusion X ⋙ R
  let F := constantComplexFunctor X ⋙ R
  let B := cutoffCoreLine X C U htest
  haveI := cutoffToConstantSingle_pullback_isIso_of_range C U hC hU hUC k hkU 0
  let e : H.obj B ≅ F.obj (ModuleCat.of ℝ ℝ) :=
    asIso (R.map (cutoffToConstantSingle X C U hC hU hUC 0))
  have hi := Submission.Obl.hs304_native_character_projectors_of_generator.twoAxisCoefficientMap_isIso
    H F B e
  simp only [cutoffPlaneMap, Functor.map_add, Functor.map_comp]
  exact hi

/-- Package the actual ambient compact plane map before changing to any
chosen native inclusion. -/
theorem exists_chart_plane_ambient_cutoff
    (n : ℕ) (W : Opens (EuclideanSpace ℝ (Fin n)))
    (F : Set (TestSpace.euclideanOpen n W).top) (hF : IsCompact F) :
    ∃ (O : Opens (TestSpace.euclideanOpen n W).top)
      (B : TestCategory (TestSpace.euclideanOpen n W).top)
      (ρ : B.obj ⟶ Chart.coefficient (TestSpace.euclideanOpen n W).top),
      F ⊆ (O : Set (TestSpace.euclideanOpen n W).top) ∧
      IsIso ((derivedPullback (R := ℝ) (openInclusion O)).map ρ) := by
  obtain ⟨U, C, hU, hC, hUC, hFU, _hCc, htest⟩ :=
    exists_chart_core_cutoff (EuclideanSpace ℝ (Fin n)) W F hF
  let O : Opens (TestSpace.euclideanOpen n W).top := ⟨U, hU⟩
  have hO : Set.range (openInclusion O) ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  have hh := cutoffPlaneMap_pullback_isIso_of_range
    (X := (TestSpace.euclideanOpen n W).top) (N := TopCat.of O)
    C U hC hU hUC htest (openInclusion O) hO
  exact ⟨O, cutoffCorePlane (TestSpace.euclideanOpen n W).top C U htest,
    cutoffPlaneMap (TestSpace.euclideanOpen n W).top C U hC hU hUC htest, hFU, hh⟩

end
end Submission.hs304_concrete_character_measures.Descent
