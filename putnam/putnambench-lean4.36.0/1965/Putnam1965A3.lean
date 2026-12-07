import Mathlib

open Topology Filter Complex
open scoped BigOperators

private theorem putnam_1965_a3_range
    (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ (1 : ℝ)) (α : ℂ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, u k) / (n : ℂ)) atTop (𝓝 α) ↔
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n^2), u k) / ((n^2 : ℕ) : ℂ)) atTop
      (𝓝 α) := by
  let A : ℕ → ℂ := fun n => (∑ k ∈ Finset.range n, u k) / (n : ℂ)
  have hA_norm : ∀ n : ℕ, ‖A n‖ ≤ (1 : ℝ) := by
    intro n
    by_cases hn : n = 0
    · simp [A, hn]
    · have hnpos_nat : 0 < n := Nat.pos_of_ne_zero hn
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnpos_nat
      have hsum : ‖∑ k ∈ Finset.range n, u k‖ ≤ (n : ℝ) := by
        calc
          ‖∑ k ∈ Finset.range n, u k‖ ≤ ∑ k ∈ Finset.range n, ‖u k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := by
            exact Finset.sum_le_sum (fun k hk => hu k)
          _ = n := by simp
      calc
        ‖A n‖ = ‖∑ k ∈ Finset.range n, u k‖ / (n : ℝ) := by
          simp [A]
        _ ≤ (n : ℝ) / n := div_le_div_of_nonneg_right hsum hnpos.le
        _ = 1 := div_self (ne_of_gt hnpos)
  have hstep : ∀ m : ℕ, dist (A m) (A (m + 1)) ≤ (2 : ℝ) / (m + 1 : ℝ) := by
    intro m
    by_cases hm : m = 0
    · subst m
      have hle : ‖u 0‖ ≤ (1 : ℝ) := hu 0
      simpa [A, dist_eq_norm] using hle.trans (by norm_num : (1 : ℝ) ≤ 2)
    · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hsuccC : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      have hformula : A (m + 1) - A m = (u m - A m) / ((m + 1 : ℕ) : ℂ) := by
        simp only [A, Finset.sum_range_succ]
        field_simp [hmC, hsuccC]
        norm_num [Nat.cast_add, Nat.cast_one]
        ring
      have hnorm : ‖A (m + 1) - A m‖ ≤ (2 : ℝ) / (m + 1 : ℝ) := by
        calc
          ‖A (m + 1) - A m‖ = ‖(u m - A m) / ((m + 1 : ℕ) : ℂ)‖ := by
            rw [hformula]
          _ = ‖u m - A m‖ / (m + 1 : ℝ) := by
            rw [norm_div, Complex.norm_natCast]
            norm_num
          _ ≤ (‖u m‖ + ‖A m‖) / (m + 1 : ℝ) := by
            exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
          _ ≤ (1 + 1 : ℝ) / (m + 1 : ℝ) := by
            exact div_le_div_of_nonneg_right (add_le_add (hu m) (hA_norm m)) (by positivity)
          _ = (2 : ℝ) / (m + 1 : ℝ) := by norm_num
      simpa [A, dist_eq_norm, norm_sub_rev] using hnorm
  have hsqrt_succ_atTop : Tendsto (fun n : ℕ => Nat.sqrt n + 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr ?_
    intro b
    refine ⟨b^2, ?_⟩
    intro n hn
    exact le_trans (Nat.le_sqrt'.2 hn) (Nat.le_add_right _ _)
  have hdist_bound : ∀ n : ℕ, dist (A n) (A ((Nat.sqrt n + 1)^2)) ≤
      (8 : ℝ) / (Nat.sqrt n + 1 : ℝ) := by
    intro n
    let s := Nat.sqrt n
    let p := (s + 1)^2
    have hnp : n ≤ p := by
      exact Nat.le_of_lt (by
        simpa [s, p, pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n)
    have htel : dist (A n) (A p) ≤ ∑ i ∈ Finset.Ico n p, (2 : ℝ) / (i + 1 : ℝ) := by
      refine dist_le_Ico_sum_of_dist_le (f := A) hnp ?_
      intro k _ _
      exact hstep k
    have hsum_le : (∑ i ∈ Finset.Ico n p, (2 : ℝ) / (i + 1 : ℝ)) ≤
        ∑ i ∈ Finset.Ico n p, (2 : ℝ) / (n + 1 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hni : n ≤ i := (Finset.mem_Ico.mp hi).1
      have hden : (n + 1 : ℝ) ≤ (i + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hni
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hden
    have hsum_eval : (∑ i ∈ Finset.Ico n p, (2 : ℝ) / (n + 1 : ℝ)) =
        (p - n : ℕ) * ((2 : ℝ) / (n + 1 : ℝ)) := by
      simp [Nat.card_Ico, nsmul_eq_mul]
    have hs_sq_le_n : s^2 ≤ n := by
      simpa [s, pow_two] using Nat.sqrt_le n
    have hgap_nat : p - n ≤ 2*s + 1 := by
      calc
        p - n ≤ p - s^2 := Nat.sub_le_sub_left hs_sq_le_n _
        _ = 2*s + 1 := by
          have hp : p = s^2 + (2*s + 1) := by
            simp [p]
            ring
          rw [hp, Nat.add_sub_cancel_left]
    have hden_nat : s^2 + 1 ≤ n + 1 := Nat.succ_le_succ hs_sq_le_n
    have hmain : (p - n : ℕ) * ((2 : ℝ) / (n + 1 : ℝ)) ≤
        ((2 * (s : ℝ) + 1) * 2) / ((s : ℝ)^2 + 1) := by
      have hgap_real : ((p - n : ℕ) : ℝ) ≤ (2 * (s : ℝ) + 1) := by
        exact_mod_cast hgap_nat
      have hden_real_nat : ((s^2 + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
        exact_mod_cast hden_nat
      have hden_real : ((s : ℝ)^2 + 1) ≤ (n + 1 : ℝ) := by
        simpa [pow_two] using hden_real_nat
      calc
        (p - n : ℕ) * ((2 : ℝ) / (n + 1 : ℝ)) =
            (((p - n : ℕ) : ℝ) * 2) / (n + 1 : ℝ) := by ring
        _ ≤ ((2 * (s : ℝ) + 1) * 2) / ((s : ℝ)^2 + 1) := by
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hgap_real (by norm_num))
            (by positivity) hden_real
    have hrat : ((2 * (s : ℝ) + 1) * 2) / ((s : ℝ)^2 + 1) ≤
        (8 : ℝ) / (s + 1 : ℝ) := by
      have hs1 : 0 < (s : ℝ) + 1 := by positivity
      have hs2 : 0 < (s : ℝ)^2 + 1 := by positivity
      field_simp [ne_of_gt hs1, ne_of_gt hs2]
      have hsq : 0 ≤ ((s : ℝ) - 1)^2 := sq_nonneg _
      nlinarith
    have hcalc : dist (A n) (A p) ≤ (8 : ℝ) / (s + 1 : ℝ) := by
      calc
        dist (A n) (A p) ≤ ∑ i ∈ Finset.Ico n p, (2 : ℝ) / (i + 1 : ℝ) := htel
        _ ≤ ∑ i ∈ Finset.Ico n p, (2 : ℝ) / (n + 1 : ℝ) := hsum_le
        _ = (p - n : ℕ) * ((2 : ℝ) / (n + 1 : ℝ)) := hsum_eval
        _ ≤ ((2 * (s : ℝ) + 1) * 2) / ((s : ℝ)^2 + 1) := hmain
        _ ≤ (8 : ℝ) / (s + 1 : ℝ) := hrat
    simpa [s, p] using hcalc
  constructor
  · intro h
    have hpow : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_id.atTop_pow
      (by norm_num : 0 < 2)
    simpa [A, Function.comp_def, Nat.cast_pow] using h.comp hpow
  · intro hsquare
    have hsmall : Tendsto (fun n : ℕ => (8 : ℝ) / (Nat.sqrt n + 1 : ℝ)) atTop
        (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add] using
        (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)).comp hsqrt_succ_atTop
    have hdist0 : Tendsto (fun n : ℕ => dist (A n) (A ((Nat.sqrt n + 1)^2))) atTop
        (𝓝 0) :=
      squeeze_zero (fun n => dist_nonneg) hdist_bound hsmall
    have hdiff : Tendsto (fun n : ℕ => A n - A ((Nat.sqrt n + 1)^2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [dist_eq_norm] using hdist0
    have hsubseq : Tendsto (fun n : ℕ => A ((Nat.sqrt n + 1)^2)) atTop (𝓝 α) := by
      simpa [A, Function.comp_def, Nat.cast_add, Nat.cast_pow] using
        hsquare.comp hsqrt_succ_atTop
    have hsum := hdiff.add hsubseq
    simpa [A, sub_eq_add_neg, add_assoc] using hsum

/--
Prove that, for any sequence of real numbers $a_1, a_2, \dots$, $$\lim_{n \to \infty} \frac{\sum_{k = 1}^{n} e^{ia_k}}{n} = \alpha$$ if and only if $$\lim_{n \to \infty} \frac{\sum_{k = 1}^{n} e^{ia_{k^2}}}{n^2} = \alpha.$$
-/
theorem putnam_1965_a3
(a : ℕ → ℝ)
(α : ℂ)
: Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, exp (I * a k))/n) atTop (𝓝 α) ↔
Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n^2), exp (I * a k))/n^2) atTop (𝓝 α) :=
by
  let u : ℕ → ℂ := fun k => exp (I * a (k + 1))
  have hu : ∀ n, ‖u n‖ ≤ (1 : ℝ) := by
    intro n
    simp [u, Complex.norm_exp]
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, exp (I * a k)) =
      ∑ k ∈ Finset.range n, u k := by
    intro n
    rw [← Finset.Ico_add_one_right_eq_Icc]
    rw [Finset.sum_Ico_eq_sum_range]
    simp [u, add_comm]
  simpa [u, hsum, Nat.cast_pow] using putnam_1965_a3_range u hu α
