import Mathlib
import Submission.Lib.BR3Packet.LogSum

namespace Submission.Obl.br3_scalar_regular_time_entropy

open Finset
open scoped Classical

/-- The collision probability is controlled by the number of common points of
transverse rows. No normalization of the point masses is needed here. -/
theorem transverse_energy_bound {I X : Type*} [Fintype I]
    (S : Finset X) (q : I → X → ℝ) (μ : I → ℝ) (R : I → I → Prop)
    (b ε M : ℝ) (hq : ∀ i x, 0 ≤ q i x) (hμ : ∀ i, 0 ≤ μ i)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hμsum : ∑ i, μ i = 1)
    (hatom : ∀ i x, q i x ≤ b * μ i)
    (hnear : ∀ x ∈ S, ∀ i,
      (∑ j ∈ univ.filter (R i), q j x) ≤ ε * ∑ j, q j x)
    (hcommon : ∀ i j, ¬R i j →
      ((S.filter (fun x => 0 < q i x ∧ 0 < q j x)).card : ℝ) ≤ M) :
    (1 - ε) * (∑ x ∈ S, (∑ i, q i x) ^ 2) ≤ M * b ^ 2 := by
  classical
  have pair_bound (i j : I) (hij : ¬R i j) :
      (∑ x ∈ S, q i x * q j x) ≤ M * (b * μ i * (b * μ j)) := by
    have hterm (x : X) : q i x * q j x ≤
        if 0 < q i x ∧ 0 < q j x then b * μ i * (b * μ j) else 0 := by
      split_ifs with hpos
      · exact mul_le_mul (hatom i x) (hatom j x) (hq j x) (mul_nonneg hb (hμ i))
      · have hz : q i x = 0 ∨ q j x = 0 := by
          rcases not_and_or.mp hpos with hi | hj
          · exact Or.inl (le_antisymm (not_lt.mp hi) (hq i x))
          · exact Or.inr (le_antisymm (not_lt.mp hj) (hq j x))
        rcases hz with hz | hz <;> simp [hz]
    calc
      _ ≤ ∑ x ∈ S, if 0 < q i x ∧ 0 < q j x then b * μ i * (b * μ j) else 0 :=
        sum_le_sum (fun x _ => hterm x)
      _ = ((S.filter (fun x => 0 < q i x ∧ 0 < q j x)).card : ℝ) *
          (b * μ i * (b * μ j)) := by rw [← sum_filter]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcommon i j hij)
        (mul_nonneg (mul_nonneg hb (hμ i)) (mul_nonneg hb (hμ j)))
  have far_bound :
      (∑ x ∈ S, ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), q i x * q j x) ≤
        M * b ^ 2 := by
    calc
      _ = ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), ∑ x ∈ S, q i x * q j x := by
        rw [sum_comm]
        exact sum_congr rfl (fun i _ => sum_comm)
      _ ≤ ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), M * (b * μ i * (b * μ j)) := by
        exact sum_le_sum (fun i _ => sum_le_sum (fun j hj => pair_bound i j (mem_filter.mp hj).2))
      _ ≤ ∑ i, ∑ j, M * (b * μ i * (b * μ j)) := by
        apply sum_le_sum
        intro i hi
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun j _ _ => mul_nonneg hM
            (mul_nonneg (mul_nonneg hb (hμ i)) (mul_nonneg hb (hμ j))))
      _ = M * b ^ 2 := by
        simp_rw [mul_assoc, ← mul_sum, hμsum, mul_one]
        rw [← sum_mul, hμsum]
        ring
  have point_bound (x : X) (hx : x ∈ S) :
      (1 - ε) * (∑ i, q i x) ^ 2 ≤
        ∑ i, ∑ j ∈ univ.filter (fun j => ¬R i j), q i x * q j x := by
    have row_bound (i : I) :
        (1 - ε) * (∑ j, q j x) ≤ ∑ j ∈ univ.filter (fun j => ¬R i j), q j x := by
      have hsplit := sum_filter_add_sum_filter_not (s := univ) (p := R i) (f := fun j => q j x)
      linarith [hnear x hx i]
    have hsum := sum_le_sum (s := univ)
      (fun i _ => mul_le_mul_of_nonneg_left (row_bound i) (hq i x))
    calc
      _ = (∑ i, q i x) * ((1 - ε) * (∑ j, q j x)) := by ring
      _ = ∑ i, q i x * ((1 - ε) * (∑ j, q j x)) := sum_mul ..
      _ ≤ _ := hsum
      _ = _ := by simp_rw [mul_sum]
  calc
    _ = ∑ x ∈ S, (1 - ε) * (∑ i, q i x) ^ 2 := mul_sum ..
    _ ≤ _ := (sum_le_sum point_bound).trans far_bound

/-- An upper bound on collision probability gives a Shannon entropy lower bound. -/
theorem entropy_lower_of_energy_bound {X : Type*} (S : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum : ∑ x ∈ S, w x = 1)
    {M : ℝ} (hM : (∑ x ∈ S, (w x) ^ 2) ≤ M) :
    -Real.log M ≤ ∑ x ∈ S, Real.negMulLog (w x) := by
  have hg := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound
    S w (fun x => (w x) ^ 2) hw hsum (fun x _ => sq_nonneg _)
    (fun x _ hx => sq_pos_of_pos hx) hM
  have heq : (∑ x ∈ S, w x * (Real.log (w x ^ 2) - Real.log (w x))) =
      -(∑ x ∈ S, Real.negMulLog (w x)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    rw [Real.log_pow]
    simp only [Real.negMulLog]
    ring
  rw [heq] at hg
  linarith

end Submission.Obl.br3_scalar_regular_time_entropy
