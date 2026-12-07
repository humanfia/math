import Mathlib
import Submission.SOLocallySmoothCartesianLoop

/-!
# Discrepancy gauges between circle-local special-orthogonal frame loops

Given actual source and target frame loops on the same parametrized circle,
the pointwise quotient `target * source⁻¹` is the gauge discrepancy.  This
file keeps the weak, circle-local Cartesian regularity used by the finite
canonical gauge.  Equality of the two stable frame classes makes the
discrepancy null and therefore produces `NullGaugeData` automatically.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped unitInterval ContDiff Topology

namespace Submission
namespace LocallySmoothCartesianSOLoop

variable {r : ℕ}

private theorem contDiffAt_entry_of_contDiffAt_matrixToEuclidean
    {G : ℝ × ℝ → SOGroup r} {z : ℝ × ℝ}
    (hG : ContDiffAt ℝ ∞ (fun w => matrixToEuclidean
      ((G w : SOGroup r) : Matrix (Fin r) (Fin r) ℝ)) z)
    (i j : Fin r) :
    ContDiffAt ℝ ∞ (fun w => ((G w : SOGroup r) :
      Matrix (Fin r) (Fin r) ℝ) i j) z := by
  change ContDiffAt ℝ ∞
    ((EuclideanSpace.proj (i, j)) ∘ fun w => matrixToEuclidean
      ((G w : SOGroup r) : Matrix (Fin r) (Fin r) ℝ)) z
  exact (EuclideanSpace.proj (i, j)).contDiff.contDiffAt.comp z hG

/-- Pointwise inverse of a circle-local Cartesian `SO` loop. -/
def inv (L : LocallySmoothCartesianSOLoop r) :
    LocallySmoothCartesianSOLoop r where
  loop := L.loop⁻¹
  closed := by
    change (L.loop 0)⁻¹ = (L.loop 1)⁻¹
    rw [L.closed]
  cartesian := fun z => (L.cartesian z)⁻¹
  loop_eq_cartesian := by
    intro u
    change (L.loop u)⁻¹ = (L.cartesian _)⁻¹
    rw [L.loop_eq_cartesian]
  cartesian_smoothAt_circle := by
    intro z hz
    rw [contDiffAt_piLp]
    intro ij
    change ContDiffAt ℝ ∞ (fun w =>
      (((L.cartesian w)⁻¹ : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2) z
    have hentry := contDiffAt_entry_of_contDiffAt_matrixToEuclidean
      (L.cartesian_smoothAt_circle z hz) ij.2 ij.1
    have heq : (fun w =>
        (((L.cartesian w)⁻¹ : SOGroup r) :
          Matrix (Fin r) (Fin r) ℝ) ij.1 ij.2) =
        (fun w => ((L.cartesian w : SOGroup r) :
          Matrix (Fin r) (Fin r) ℝ) ij.2 ij.1) := by
      funext w
      rfl
    rw [heq]
    exact hentry

/-- Pointwise product of two circle-local Cartesian `SO` loops. -/
def mul (L K : LocallySmoothCartesianSOLoop r) :
    LocallySmoothCartesianSOLoop r where
  loop := L.loop * K.loop
  closed := by
    change L.loop 0 * K.loop 0 = L.loop 1 * K.loop 1
    rw [L.closed, K.closed]
  cartesian := fun z => L.cartesian z * K.cartesian z
  loop_eq_cartesian := by
    intro u
    change L.loop u * K.loop u = L.cartesian _ * K.cartesian _
    rw [L.loop_eq_cartesian, K.loop_eq_cartesian]
  cartesian_smoothAt_circle := by
    intro z hz
    rw [contDiffAt_piLp]
    intro ij
    change ContDiffAt ℝ ∞ (fun w =>
      ∑ k : Fin r,
        ((L.cartesian w : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) ij.1 k *
        ((K.cartesian w : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) k ij.2) z
    apply ContDiffAt.sum
    intro k _
    exact (contDiffAt_entry_of_contDiffAt_matrixToEuclidean
      (L.cartesian_smoothAt_circle z hz) ij.1 k).mul
        (contDiffAt_entry_of_contDiffAt_matrixToEuclidean
          (K.cartesian_smoothAt_circle z hz) k ij.2)

/-- The actual frame discrepancy which left-multiplies the source frame into
the target frame. -/
def discrepancy (source target : LocallySmoothCartesianSOLoop r) :
    LocallySmoothCartesianSOLoop r :=
  mul target (inv source)

@[simp] theorem discrepancy_cartesian
    (source target : LocallySmoothCartesianSOLoop r) (z : ℝ × ℝ) :
    (discrepancy source target).cartesian z =
      target.cartesian z * (source.cartesian z)⁻¹ :=
  rfl

private theorem loopClassZ2_inv
    (L : LocallySmoothCartesianSOLoop r) :
    loopClassZ2 (inv L).loop (inv L).closed =
      loopClassZ2 L.loop L.closed := by
  have hprod : (L.loop * (inv L).loop) 0 =
      (L.loop * (inv L).loop) 1 := by
    change L.loop 0 * (L.loop 0)⁻¹ = L.loop 1 * (L.loop 1)⁻¹
    simp
  have hprodEq : L.loop * (inv L).loop =
      ContinuousMap.const I (1 : SOGroup r) := by
    ext u
    simp [inv]
  have hzero : loopClassZ2 (L.loop * (inv L).loop) hprod = 0 := by
    calc
      loopClassZ2 (L.loop * (inv L).loop) hprod =
          loopClassZ2 (ContinuousMap.const I (1 : SOGroup r)) rfl :=
        loopClassZ2_congr_fun hprod rfl hprodEq
      _ = 0 := loopClassZ2_const 1
  have hadd := loopClassZ2_mul L.loop (inv L).loop
    L.closed (inv L).closed hprod
  have hsum : loopClassZ2 L.loop L.closed +
      loopClassZ2 (inv L).loop (inv L).closed = 0 := by
    rw [← hadd, hzero]
  have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact (hz2 _ _ hsum).symm

/-- Equal source and target stable frame classes force the actual discrepancy
loop to have trivial stable class. -/
theorem discrepancy_loopClassZ2_eq_zero
    (source target : LocallySmoothCartesianSOLoop r)
    (hclass : loopClassZ2 source.loop source.closed =
      loopClassZ2 target.loop target.closed) :
    loopClassZ2 (discrepancy source target).loop
      (discrepancy source target).closed = 0 := by
  change loopClassZ2 (target.loop * (inv source).loop) _ = 0
  have hmul := loopClassZ2_mul target.loop (inv source).loop
    target.closed (inv source).closed (discrepancy source target).closed
  rw [hmul, loopClassZ2_inv, ← hclass]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

/-- Construct the supported-gauge input directly from a pair of actual frame
loops with equal stable class. -/
def discrepancyNullGaugeData
    (source target : LocallySmoothCartesianSOLoop r)
    (hr : 3 ≤ r)
    (hclass : loopClassZ2 source.loop source.closed =
      loopClassZ2 target.loop target.closed) :
    (discrepancy source target).NullGaugeData :=
  nullGaugeDataOfClassZero (discrepancy source target) hr
    (discrepancy_loopClassZ2_eq_zero source target hclass)

end LocallySmoothCartesianSOLoop
end Submission
