import Submission.Obl.hs304_regular_ball_global_form_normalization.RestrictedGradedPresentation
import Submission.Obl.hs304_regular_ball_global_form_normalization.GradedLocalVanishing
import Submission.Obl.hs304_regular_ball_global_form_normalization.BallVanishing

/-! Shrinking a finite formal chart to an actual three-part sphere presentation. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance roundPresentationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance roundPresentationTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance roundPresentationTestTri (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- An actual finite graded object presentation becomes an actual three-part
sphere presentation on a smaller positive-radius round chart ball. -/
theorem sphere_three_part_on_smaller_ball_of_graded {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S)
    (e : localGradedObject T.localTheory U I S ≅
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A).obj)
    (x : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    ∃ (r : ℝ) (_hr : 0 < r)
      (hVU : (⟨Metric.ball x.val r, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) ≤ U),
      let V := TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
      let i := euclideanOpenInclusion U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
      let hi := euclideanOpenInclusion_open U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
      Set.range (k.comp i) ⊆ Set.range k ∧
      Nonempty (SphereThreePartPresentation T ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
        (k.comp i) (hk.comp hi) ((restriction T V (k.comp i) (hk.comp hi)).mapForm A)) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let M := T.localTheory
  let A0 := (restriction T X k hk).mapForm A
  obtain ⟨N, hxN, hN⟩ := localGraded_pairing_blocks_vanish_on_charts M U I S A0 e x
  obtain ⟨r, hr, hVU, hVN⟩ := exists_ball_refinement U N x hxN
  let B : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))) :=
    ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
  let Y := TestSpace.euclideanOpen (2 * j + 3) B
  let i := euclideanOpenInclusion U B hVU
  let hi := euclideanOpenInclusion_open U B hVU
  refine ⟨r, hr, hVU, (chart_comp_range k hk i hi).2, ⟨?_⟩⟩
  exact sphereThreePartOfRestrictedGradedBlocks T U B k hk i hi A I S h0 e
    (hN Y i hi hVN)

/-- A finite formal derived presentation suffices; zero may be inserted in
its support since the underlying graded complex does not change. -/
theorem sphere_three_part_on_smaller_ball_of_formal {j : ℕ} (T : Geometry j)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ)
    (hIS : ∀ r, r ∉ S → IsEmpty (I r))
    (e : DerivedCategory.Plus.Q.obj
      (constantGradedPlus (TestSpace.euclideanOpen (2 * j + 3) U).top I S hIS) ≅
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A).obj.obj)
    (x : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    ∃ (r : ℝ) (_hr : 0 < r)
      (hVU : (⟨Metric.ball x.val r, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) ≤ U),
      let V := TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
      let i := euclideanOpenInclusion U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
      let hi := euclideanOpenInclusion_open U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU
      Set.range (k.comp i) ⊆ Set.range k ∧
      Nonempty (SphereThreePartPresentation T ⟨Metric.ball x.val r, Metric.isOpen_ball⟩
        (k.comp i) (hk.comp hi) ((restriction T V (k.comp i) (hk.comp hi)).mapForm A)) := by
  classical
  let S' := insert 0 S
  have hIS' (r : ℤ) (hr : r ∉ S') : IsEmpty (I r) :=
    hIS r (fun h => hr (Finset.mem_insert_of_mem h))
  let A0 := (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).mapForm A
  let e' : localGradedObject T.localTheory U I S' ≅ A0.obj :=
    localGradedIso T.localTheory U I S' hIS' A0.obj e
  exact sphere_three_part_on_smaller_ball_of_graded T U k hk A I S'
    (Finset.mem_insert_self _ _) e' x

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
