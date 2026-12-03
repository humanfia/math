import Submission.Obl.hs304_ball_basis_test_objects.Transport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

namespace Submission.Obl.hs304_ball_basis_test_objects

noncomputable section

local instance (n : ℕ) : HasDerivedCategory (RealSheaf (TestSpace.closedBall n).top) :=
  derivedChoice _

def affineBallMap (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : 0 < r) (hc : Metric.closedBall c r ⊆ Metric.ball 0 1) :
    (TestSpace.closedBall n).top ⟶ (TestSpace.closedBall n).top :=
  TopCat.ofHom
    { toFun x := ⟨c + r • x.val, by
        apply Metric.ball_subset_closedBall
        apply hc
        have hx : ‖x.val‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        nlinarith⟩
      continuous_toFun := by fun_prop }

lemma affineBallMap_injective (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : 0 < r) (hc : Metric.closedBall c r ⊆ Metric.ball 0 1) :
    Function.Injective (affineBallMap n c r hr hc) := by
  intro x y hxy
  apply Subtype.ext
  have h : c + r • x.val = c + r • y.val := congrArg Subtype.val hxy
  have hs : r • x.val = r • y.val := add_left_cancel h
  exact (smul_right_injective _ hr.ne') hs

lemma affineBallMap_interior (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : 0 < r) (hc : Metric.closedBall c r ⊆ Metric.ball 0 1)
    (x : (TestSpace.closedBall n).top) :
    (affineBallMap n c r hr hc x).val ∈ Metric.ball c r ↔
      x ∈ ballInteriorOpen n := by
  change dist (c + r • x.val) c < r ↔ dist x.val 0 < 1
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    dist_zero_right]
  constructor <;> intro h <;> nlinarith

lemma affineBallMap_covers (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : 0 < r) (hc : Metric.closedBall c r ⊆ Metric.ball 0 1)
    (y : (TestSpace.closedBall n).top) (hy : y.val ∈ Metric.ball c r) :
    y ∈ Set.range (affineBallMap n c r hr hc) := by
  have hy' : ‖y.val - c‖ ≤ r := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hy).le
  let x : (TestSpace.closedBall n).top :=
    ⟨r⁻¹ • (y.val - c), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hr]
      rw [← div_eq_inv_mul, div_le_one hr]
      exact hy'⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  change c + r • (r⁻¹ • (y.val - c)) = y.val
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  abel


/-- The canonical free sheaf on a small Euclidean ball belongs to the fixed
compact-source test category, in every dimension. -/
theorem freeOpenSheaf_test_of_smallBall (n : ℕ)
    (U : Opens (TestSpace.closedBall n).top)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hc : Metric.closedBall c r ⊆ Metric.ball 0 1)
    (hU : (U : Set (TestSpace.closedBall n).top) =
      (Subtype.val : (TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹'
        Metric.ball c r) :
    testObjects _ ((DerivedCategory.Plus.singleFunctor (RealSheaf _) 0).obj
      (freeOpenSheaf U)) := by
  letI : CompactSpace (TestSpace.closedBall n).top := by
    change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    infer_instance
  letI : T2Space (TestSpace.closedBall n).top := by
    change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    infer_instance
  let f := affineBallMap n c r hr hc
  apply freeOpenSheaf_test_of_ball n U f
    (f.hom.continuous.isClosedEmbedding (affineBallMap_injective n c r hr hc))
  · intro y hy
    rw [hU] at hy
    exact affineBallMap_covers n c r hr hc y hy
  · intro x
    change f x ∈ (U : Set (TestSpace.closedBall n).top) ↔ _
    rw [hU]
    exact affineBallMap_interior n c r hr hc x

end
end Submission.Obl.hs304_ball_basis_test_objects
