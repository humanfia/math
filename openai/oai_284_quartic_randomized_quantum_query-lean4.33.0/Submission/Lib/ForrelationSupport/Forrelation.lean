/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Fourier
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace Submission.Lib.ForrelationSupport

/-- The Walsh coefficient on a path through all `k + 2` input blocks. -/
def pathWeight (k t : ℕ) (p : Fin (k + 2) → Fin (4 ^ t)) : ℝ :=
  ∏ h : Fin (k + 1), walshKernel t (p h.castSucc) (p h.succ)

/-- The explicit form from the frozen statement, with signs preceding the kernel. -/
noncomputable def forrelation (k t : ℕ) (a : Fin ((k + 2) * (4 ^ t)) → Bool) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), bitSign (a (finProdFinEquiv (h, p h)))) * pathWeight k t p) /
      ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

/-- The promise, including its undefined region. -/
noncomputable def forrelationPromise (k t : ℕ) :
    (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool :=
  fun a => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ forrelation k t a then some true
    else if |forrelation k t a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false
    else none

theorem pathWeight_sq (k t : ℕ) (p : Fin (k + 2) → Fin (4 ^ t)) :
    pathWeight k t p ^ 2 = 1 := by
  simp only [pathWeight, ← Finset.prod_pow, walshKernel_sq, Finset.prod_const_one]

theorem forrelation_eq_pathPolynomial (k t : ℕ)
    (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
    forrelation k t a = pathPolynomial (pathWeight k t) a /
      ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1))) := by
  simp only [forrelation, pathPolynomial, mul_comm]

theorem cubeMean_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (c : ℝ) :
    cubeMean (fun a => f a / c) = cubeMean f / c := by
  unfold cubeMean
  rw [← Finset.sum_div, div_right_comm]

/-- The uniform distribution has zero Forrelation mean. -/
theorem cubeMean_forrelation (k t : ℕ) : cubeMean (forrelation k t) = 0 := by
  change cubeMean (fun a => forrelation k t a) = 0
  simp_rw [forrelation_eq_pathPolynomial]
  rw [cubeMean_div, cubeMean_pathPolynomial (by omega)]
  simp

theorem square_two_pow (n : ℕ) : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
  rw [pow_two, ← mul_pow]
  norm_num

/-- The exact second moment of the normalized form is `1 / m`. -/
theorem cubeMean_forrelation_sq (k t : ℕ) :
    cubeMean (fun a => forrelation k t a ^ 2) = 1 / (4 : ℝ) ^ t := by
  have hm : (4 : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  simp_rw [forrelation_eq_pathPolynomial, div_pow]
  rw [cubeMean_div, cubeMean_pathPolynomial_sq]
  simp only [pathWeight_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_pow, square_two_pow, pow_mul, ← pow_add]
  rw [show 2 + (k + 1) = (k + 2) + 1 by omega, pow_succ ((4 : ℝ) ^ t) (k + 2),
    div_mul_eq_div_div, div_self (pow_ne_zero _ hm)]

/-- Every sufficiently small scalar value satisfies the zero promise. -/
theorem forrelationPromise_of_small (k t : ℕ)
    (a : Fin ((k + 2) * (4 ^ t)) → Bool)
    (ha : |forrelation k t a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1)) :
    forrelationPromise k t a = some false := by
  have hpos : 0 < 1 / (2 : ℝ) ^ (5 * (k + 2)) :=
    div_pos (by norm_num) (pow_pos (by norm_num) _)
  have hhalf : 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) =
      (1 / (2 : ℝ) ^ (5 * (k + 2))) / 2 := by
    rw [pow_succ, div_mul_eq_div_div]
  have hn : ¬ 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ forrelation k t a := by
    have := le_abs_self (forrelation k t a)
    rw [hhalf] at ha
    linarith
  simp only [forrelationPromise, if_neg hn, if_pos ha]

/-- Markov's inequality applied to the exact second moment. -/
theorem cubeMean_forrelation_bad (k t : ℕ) :
    (1 / (2 : ℝ) ^ (5 * (k + 2) + 1)) ^ 2 *
      cubeMean (fun a => if forrelationPromise k t a = some false then (0 : ℝ) else 1) ≤
        1 / (4 : ℝ) ^ t := by
  classical
  have hpoint (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
      (1 / (2 : ℝ) ^ (5 * (k + 2) + 1)) ^ 2 *
        (if forrelationPromise k t a = some false then (0 : ℝ) else 1) ≤
          forrelation k t a ^ 2 := by
    split_ifs with ha
    · simpa only [mul_zero] using sq_nonneg (forrelation k t a)
    · have habs : 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) < |forrelation k t a| :=
        lt_of_not_ge (fun h => ha (forrelationPromise_of_small k t a h))
      have hpos : 0 ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) :=
        le_of_lt (div_pos (by norm_num) (pow_pos (by norm_num) _))
      simp only [mul_one]
      have hsq := pow_le_pow_left₀ hpos habs.le 2
      simpa only [sq_abs] using hsq
  have hm := cubeMean_mono hpoint
  rw [cubeMean_mul_left, cubeMean_forrelation_sq] at hm
  exact hm

/-- For fixed order, a uniform input satisfies the zero promise with probability at least 0.99. -/
theorem eventually_uniform_forrelation_false (k : ℕ) :
    ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      (99 : ℝ) / 100 ≤
        cubeMean (fun a => if forrelationPromise k t a = some false then (1 : ℝ) else 0) := by
  classical
  let eps : ℝ := 1 / (2 : ℝ) ^ (5 * (k + 2) + 1)
  have heps : 0 < eps := div_pos (by norm_num) (pow_pos (by norm_num) _)
  have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
  obtain ⟨t0, ht0⟩ := exists_nat_gt (100 / eps ^ 2)
  refine ⟨t0, fun t ht => ?_⟩
  have htcast : (t0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpow : (t : ℝ) < (4 : ℝ) ^ t := by
    exact_mod_cast (Nat.lt_pow_self (n := t) (a := 4) (by decide))
  have hlarge : 100 / eps ^ 2 < (4 : ℝ) ^ t := lt_of_lt_of_le ht0 (htcast.trans hpow.le)
  have hprod : (100 : ℝ) < (4 : ℝ) ^ t * eps ^ 2 := (div_lt_iff₀ heps2).mp hlarge
  have hmp : 0 < (4 : ℝ) ^ t := pow_pos (by norm_num) _
  have hsmall : 1 / (4 : ℝ) ^ t < eps ^ 2 / 100 := by
    apply (div_lt_div_iff₀ hmp (by norm_num)).mpr
    nlinarith [hprod]
  have hbad := cubeMean_forrelation_bad k t
  change eps ^ 2 * _ ≤ _ at hbad
  have hsum :
      cubeMean (fun a => if forrelationPromise k t a = some false then (1 : ℝ) else 0) +
        cubeMean (fun a => if forrelationPromise k t a = some false then (0 : ℝ) else 1) = 1 := by
    rw [← cubeMean_add]
    convert cubeMean_const (ι := Fin ((k + 2) * (4 ^ t))) (1 : ℝ) using 1
    congr 1
    funext a
    split_ifs <;> norm_num
  have hbadsmall :
      cubeMean (fun a => if forrelationPromise k t a = some false then (0 : ℝ) else 1) <
        (1 : ℝ) / 100 := by
    apply (mul_lt_mul_iff_right₀ heps2).mp
    exact hbad.trans_lt (by simpa only [div_eq_mul_inv, one_mul] using hsmall)
  linarith

end Submission.Lib.ForrelationSupport
