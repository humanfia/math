-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ConstantTargetNonzero.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.EquivalenceTargetRigidity

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance constantNonzeroTargetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantNonzeroTargetCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance constantNonzeroTargetSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance constantNonzeroTargetAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- A nonempty finite-dimensional open has a genuine compact-source
core object with a nonzero map into its constant line. -/
theorem exists_chart_core_nonzero_constant_map
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Opens E) (x : W) :
    ∃ (B : TestCategory (TopCat.of W)) (b : B.obj ⟶ realConstantComplex (TopCat.of W)),
      b ≠ 0 := by
  obtain ⟨U, K, hU, hK, hUK, hxU, _hKc, htest⟩ :=
    exists_chart_core_cutoff E W {x} isCompact_singleton
  let X := TopCat.of W
  let O : Opens X := ⟨U, hU⟩
  let i := openInclusion O
  let R := derivedPullback (R := ℝ) i
  let B : TestCategory X := ⟨cutoffCoefficientComplex X K U, htest⟩
  let b : B.obj ⟶ realConstantComplex X := cutoffToConstantSingle X K U hK hU hUK 0
  have hiU : Set.range i ⊆ U := by
    rintro z ⟨y, rfl⟩
    exact y.property
  have hbIso := cutoffToConstantSingle_pullback_isIso_of_range
    (X := X) (N := TopCat.of O) K U hK hU hUK i hiU 0
  haveI : IsIso (R.map b) := hbIso
  refine ⟨B, b, ?_⟩
  intro hb
  have hmap : R.map b = 0 := by rw [hb, R.map_zero]
  have hid : 𝟙 (R.obj (realConstantComplex X)) = 0 := by
    calc
      _ = inv (R.map b) ≫ R.map b := (IsIso.inv_hom_id _).symm
      _ = 0 := by
        simpa only [comp_zero] using congrArg (fun f => inv (R.map b) ≫ f) hmap
  have hz : IsZero (R.obj (realConstantComplex X)) := (IsZero.iff_id_eq_zero _).2 hid
  let e : R.obj (realConstantComplex X) ≅ realConstantComplex (TopCat.of O) :=
    Submission.Obl.hs304_compact_character_class_covariance.derivedConstantPullbackIso i 0
  have hzO := hz.of_iso e.symm
  exact Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_id_ne_zero
    (TopCat.of O) ⟨x, hxU (Set.mem_singleton x)⟩ (hzO.eq_of_src _ _)

/-- The scalar action of a natural AUTOMORPHISM of a chart-core
autoequivalence is nonzero, simultaneously in every constant degree. -/
theorem equivalenceChart_naturalIso_constantSingle_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ≅ F) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (q : ℤ)
      (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : (F.obj B).obj ⟶ (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) W).top) q).obj
          (realConstant (TestSpace.euclideanOpen (2 * j + 3) W).top)),
      (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
        (τ.hom.app B) ≫ b = c • b := by
  obtain ⟨c, hc⟩ := equivalenceChart_naturalEnd_constantSingle_maps T W hW F τ.hom
  refine ⟨c, ?_, hc⟩
  obtain ⟨x, hx⟩ := hW.nonempty
  let z : W := ⟨x, hx⟩
  obtain ⟨C, s, hs⟩ := exists_chart_core_nonzero_constant_map
    (EuclideanSpace ℝ (Fin (2 * j + 3))) W z
  let J := testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top
  let B := F.objPreimage C
  let e := J.mapIso (F.objObjPreimageIso C)
  let b := e.hom ≫ s
  have hb : b ≠ 0 := by
    intro h
    apply hs
    apply (cancel_epi e.hom).mp
    simpa only [comp_zero] using h
  have haction := hc 0 B b
  let u := J.map (τ.hom.app B)
  haveI : IsIso u := by dsimp [u]; infer_instance
  intro hzero
  have hu : u ≫ b = 0 := by simpa only [hzero, zero_smul] using haction
  apply hb
  have h := congrArg (fun f => inv u ≫ f) hu
  simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp, comp_zero] using h

end
end Submission.hs304_concrete_character_measures.Descent
