import Submission.Obl.Quartic__coherent_gap_amplification.Probability

set_option autoImplicit false

namespace Submission.Obl.Quartic__coherent_gap_amplification

open Finset
open Submission.Obl.Quartic__randomized_totalization

variable {α : Type*} [Fintype α]

/-- Express Boolean error in terms of the probability of accepting. -/
theorem error_identity (μ : Law α) (f : α → Bool) (b : Bool) :
    μ.expect (fun a => indicator (f a ≠ b)) =
      if b then 1 - μ.expect (fun a => indicator (f a = true))
      else μ.expect (fun a => indicator (f a = true)) := by
  cases b with
  | false =>
    congr 1
    funext a
    cases f a <;> simp [indicator]
  | true =>
    have h (a : α) : indicator (f a ≠ true) = 1 - indicator (f a = true) := by
      cases f a <;> simp [indicator]
    simp only [h, Law.expect_sub, Law.expect_const, ite_true]

/-- Vote true when at least half of an even number of outcomes are true. -/
noncomputable def majorityTest (f : α → Bool) (k : ℕ) (u : Fin (2 * k) → α) : Bool :=
  decide (k ≤ (univ.filter (fun i => f (u i) = true)).card)

omit [Fintype α] in
/-- On a wrong vote, at least half of the individual outcomes are wrong. -/
theorem wrong_vote_count (f : α → Bool) (k : ℕ) (u : Fin (2 * k) → α)
    (b : Bool) (he : majorityTest f k u ≠ b) :
    k ≤ (univ.filter (fun i => f (u i) ≠ b)).card := by
  classical
  cases b with
  | false => simpa [majorityTest] using he
  | true =>
    have hc : (univ.filter (fun i => f (u i) = true)).card < k := by
      simpa [majorityTest, not_le] using he
    have ht := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k))))
      (fun i => f (u i) = true)
    simp only [card_univ, Fintype.card_fin] at ht
    change k ≤ (univ.filter (fun i => ¬ f (u i) = true)).card
    omega

/-- An exponential-moment bound for the error of a majority vote. -/
theorem majority_error_le (μ : Law α) (f : α → Bool) (k : ℕ) (b : Bool)
    (he : μ.expect (fun a => indicator (f a ≠ b)) ≤ 1 / 16) :
    (Law.pi (fun _ : Fin (2 * k) => μ)).expect
      (fun u => indicator (majorityTest f k u ≠ b)) ≤ (1 / 4 : ℝ) ^ k := by
  classical
  let ν := Law.pi (fun _ : Fin (2 * k) => μ)
  have hexp (u : Fin (2 * k) → α) :
      (∏ i, (1 + 8 * indicator (f (u i) ≠ b))) =
        (9 : ℝ) ^ (univ.filter (fun i => f (u i) ≠ b)).card := by
    have h (i : Fin (2 * k)) : 1 + 8 * indicator (f (u i) ≠ b) =
        if f (u i) ≠ b then (9 : ℝ) else 1 := by
      by_cases hh : f (u i) ≠ b <;> norm_num [indicator, hh]
    simp [h, Finset.prod_ite]
  have hpoint (u : Fin (2 * k) → α) :
      (9 : ℝ) ^ k * indicator (majorityTest f k u ≠ b) ≤
        ∏ i, (1 + 8 * indicator (f (u i) ≠ b)) := by
    by_cases hh : majorityTest f k u ≠ b
    · rw [indicator_eq_ite, if_pos hh, mul_one, hexp]
      exact pow_le_pow_right₀ (by norm_num) (wrong_vote_count f k u b hh)
    · rw [indicator_eq_ite, if_neg hh, mul_zero]
      apply Finset.prod_nonneg
      intro i _
      have := indicator_nonneg (f (u i) ≠ b)
      linarith
  have hm := ν.expect_mono hpoint
  rw [Law.expect_mul] at hm
  change (9 : ℝ) ^ k * ν.expect (fun u => indicator (majorityTest f k u ≠ b)) ≤
    (Law.pi (fun _ : Fin (2 * k) => μ)).expect
      (fun u => ∏ i, (1 + 8 * indicator (f (u i) ≠ b))) at hm
  rw [expect_pi_product (fun _ : Fin (2 * k) => μ)
    (fun _ a => 1 + 8 * indicator (f a ≠ b))] at hm
  have hfactor : μ.expect (fun a => 1 + 8 * indicator (f a ≠ b)) ≤ 3 / 2 := by
    simp only [Law.expect_add, Law.expect_const, Law.expect_mul]
    linarith
  have hfactor0 : 0 ≤ μ.expect (fun a => 1 + 8 * indicator (f a ≠ b)) := by
    apply μ.expect_nonneg
    intro a
    have := indicator_nonneg (f a ≠ b)
    linarith
  have hprod : (∏ _i : Fin (2 * k), μ.expect (fun a => 1 + 8 * indicator (f a ≠ b))) ≤
      (3 / 2 : ℝ) ^ (2 * k) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ hfactor0 hfactor _
  have hid : (3 / 2 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hh := hm.trans hprod
  rw [hid] at hh
  have hp : 0 < (9 : ℝ) ^ k := by positivity
  exact (mul_le_mul_iff_right₀ hp).mp hh

end Submission.Obl.Quartic__coherent_gap_amplification
