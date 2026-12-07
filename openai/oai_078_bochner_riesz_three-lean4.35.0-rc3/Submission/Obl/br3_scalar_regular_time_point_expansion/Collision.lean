import Mathlib

namespace Submission.Obl.br3_scalar_regular_time_point_expansion

open Finset
open scoped Classical

/-- A weighted incidence count. Every point has transverse pairs of fibers,
while every transverse pair has only a bounded number of common points. -/
theorem weighted_transverse_count {I X : Type*} [Fintype I]
    (S : Finset X) (q : I → X → ℝ) (μ : I → ℝ)
    (R : I → I → Prop) (b ε M : ℝ)
    (hq : ∀ i x, 0 ≤ q i x) (hμ : ∀ i, 0 ≤ μ i)
    (hb : 0 ≤ b) (hε : ε ≤ 1 / 2) (hM : 0 ≤ M)
    (hμsum : ∑ i, μ i = 1) (hqsum : ∑ x ∈ S, ∑ i, q i x = 1)
    (hatom : ∀ i x, q i x ≤ b * μ i)
    (hnear : ∀ x ∈ S, ∀ i, (∑ j ∈ univ.filter (R i), q j x) ≤ ε * ∑ j, q j x)
    (hcommon : ∀ i j, ¬R i j →
      ((S.filter (fun x => 0 < q i x ∧ 0 < q j x)).card : ℝ) ≤ M) :
    1 ≤ (S.card : ℝ) * (2 * M * b ^ 2) := by
  classical
  let w : X → ℝ := fun x => ∑ i, q i x
  have hw (x : X) : 0 ≤ w x := sum_nonneg fun i _ => hq i x
  have hfar (x : X) (hx : x ∈ S) :
      (1 - ε) * (w x) ^ 2 ≤
        ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), q i x * q j x := by
    have hi (i : I) :
        (1 - ε) * w x ≤ ∑ j ∈ univ.filter (fun j => ¬R i j), q j x := by
      have hs := sum_filter_add_sum_filter_not (s := univ) (p := R i) (f := fun j => q j x)
      have hn := hnear x hx i
      change _ + _ = w x at hs
      change _ ≤ ε * w x at hn
      nlinarith
    calc
      (1 - ε) * (w x) ^ 2 = ∑ i, q i x * ((1 - ε) * w x) := by
        rw [← sum_mul]
        dsimp [w]
        ring
      _ ≤ ∑ i, q i x * (∑ j ∈ univ.filter (fun j => ¬R i j), q j x) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hq i x)
      _ = _ := by simp_rw [mul_sum]
  have hpair (i j : I) (hij : ¬R i j) :
      (∑ x ∈ S, q i x * q j x) ≤ M * (b ^ 2 * μ i * μ j) := by
    let T := S.filter (fun x => 0 < q i x ∧ 0 < q j x)
    have hzero : (∑ x ∈ S, q i x * q j x) = ∑ x ∈ T, q i x * q j x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hxT
      have hh : ¬(0 < q i x ∧ 0 < q j x) := by
        simpa only [T, mem_filter, hx, true_and] using hxT
      rcases not_and_or.mp hh with hi | hj
      · rw [le_antisymm (not_lt.mp hi) (hq i x), zero_mul]
      · rw [le_antisymm (not_lt.mp hj) (hq j x), mul_zero]
    rw [hzero]
    calc
      (∑ x ∈ T, q i x * q j x) ≤ ∑ _x ∈ T, b ^ 2 * μ i * μ j := by
        apply sum_le_sum
        intro x hx
        have hh := mul_le_mul (hatom i x) (hatom j x) (hq j x)
          (mul_nonneg hb (hμ i))
        nlinarith [hh]
      _ = (T.card : ℝ) * (b ^ 2 * μ i * μ j) := by simp
      _ ≤ M * (b ^ 2 * μ i * μ j) :=
        mul_le_mul_of_nonneg_right (hcommon i j hij)
          (mul_nonneg (mul_nonneg (sq_nonneg b) (hμ i)) (hμ j))
  have hupper : (∑ x ∈ S, ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j),
      q i x * q j x) ≤ M * b ^ 2 := by
    calc
      _ = ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), ∑ x ∈ S, q i x * q j x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
      _ ≤ ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), M * (b ^ 2 * μ i * μ j) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        exact hpair i j (mem_filter.mp hj).2
      _ ≤ ∑ i, ∑ j, M * (b ^ 2 * μ i * μ j) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro j hj hj'
        exact mul_nonneg hM (mul_nonneg (mul_nonneg (sq_nonneg b) (hμ i)) (hμ j))
      _ = M * b ^ 2 := by simp only [← mul_assoc, ← mul_sum, hμsum, mul_one]
  have henergy : (1 - ε) * (∑ x ∈ S, (w x) ^ 2) ≤ M * b ^ 2 := by
    calc
      _ = ∑ x ∈ S, (1 - ε) * (w x) ^ 2 := mul_sum ..
      _ ≤ _ := (sum_le_sum fun x hx => hfar x hx).trans hupper
  have hhalf : (∑ x ∈ S, (w x) ^ 2) / 2 ≤ M * b ^ 2 := by
    have hs : 0 ≤ ∑ x ∈ S, (w x) ^ 2 := sum_nonneg fun x _ => sq_nonneg _
    nlinarith
  have hcs : 1 ≤ (S.card : ℝ) * ∑ x ∈ S, (w x) ^ 2 := by
    have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
    have hsum : ∑ x ∈ S, w x = 1 := hqsum
    simpa [hsum] using hc
  have hc0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hhalf hc0]

end Submission.Obl.br3_scalar_regular_time_point_expansion
