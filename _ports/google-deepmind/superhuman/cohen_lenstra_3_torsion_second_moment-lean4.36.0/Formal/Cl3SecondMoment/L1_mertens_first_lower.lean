/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma log_factorial_ge (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1R : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hlog_fac :
          Real.log ((k + 1).factorial : ℝ) =
            Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) := by
        rw [hfac, Real.log_mul hk1R.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      have hlog_diff : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← Real.log_div hk1R.ne' hkR.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hk1R hkR)
        have heq : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          field_simp
          ring
        linarith
      have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
        calc (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_diff hkR.le
          _ = 1 := by field_simp
      rw [hlog_fac, Nat.cast_add, Nat.cast_one]
      linarith

private lemma geom_sum_Ico_two_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.Ico 2 m, r ^ i ≤ r ^ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r]
  by_cases hm : m < 2
  · have h_empty : Finset.Ico 2 m = ∅ := by
      ext x
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    rw [h_empty, Finset.sum_empty, zero_mul]
    positivity
  · have h_eq : ∀ k : ℕ, (∑ i ∈ Finset.Ico 2 (k + 2), r ^ i) * (1 - r) = r ^ 2 - r ^ (k + 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show k + 1 + 2 = (k + 2) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 2), add_mul, ih]
        ring
    have hm' : m = (m - 2) + 2 := by omega
    rw [hm', h_eq (m - 2)]
    have hpow : 0 ≤ r ^ (m - 2 + 2) := pow_nonneg hr0 _
    linarith

private lemma log_factorial_eq_sum_padicValNat (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
        (padicValNat p N.factorial : ℝ) * Real.log (p : ℝ) := by
  have hne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hset : N.factorial.primeFactors = (Finset.Iic N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      exact ⟨hp.dvd_factorial.mp hdvd, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, hne⟩
  have hprod_nat :
      ∏ p ∈ N.factorial.primeFactors, p ^ (N.factorial.factorization p) = N.factorial := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hne
  have hprod_real :
      (N.factorial : ℝ) =
        ∏ p ∈ N.factorial.primeFactors, (p : ℝ) ^ (N.factorial.factorization p) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) hprod_nat.symm
    simpa only [Nat.cast_prod, Nat.cast_pow] using h
  rw [hprod_real, Real.log_prod]
  · rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpad : padicValNat p N.factorial = multiplicity p N.factorial := by
      simp [padicValNat, hprime]
    rw [Real.log_pow, Nat.factorization_def N.factorial hprime, hpad]
  · intro p hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)

private lemma padicValNat_factorial_le (N p : ℕ) (hN : 2 ≤ N) (hp : p.Prime) :
    (padicValNat p N.factorial : ℝ) ≤
      (N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt : N < p ^ N :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le N)
  have hlog_lt : Nat.log p N < N := by
    by_contra h
    have hle : N ≤ Nat.log p N := Nat.le_of_not_lt h
    have h1 : p ^ N ≤ p ^ Nat.log p N := Nat.pow_le_pow_right hp.pos hle
    have h2 : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    omega
  have hpad : padicValNat p N.factorial = multiplicity p N.factorial := by
    simp [padicValNat, hp]
  rw [hpad, padicValNat_factorial hlog_lt, Nat.cast_sum]
  have hstep1 :
      ∑ i ∈ Finset.Ico 1 N, ((N / p ^ i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 N, (N : ℝ) / (p : ℝ) ^ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((N / p ^ i : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ i : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ) / (p : ℝ) ^ i := by rw [Nat.cast_pow]
  refine hstep1.trans ?_
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N), pow_one]
  refine add_le_add le_rfl ?_
  change ∑ i ∈ Finset.Ico 2 N, (N : ℝ) / (p : ℝ) ^ i ≤ (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  have hrew :
      ∑ i ∈ Finset.Ico 2 N, (N : ℝ) / (p : ℝ) ^ i =
        (N : ℝ) * ∑ i ∈ Finset.Ico 2 N, ((p : ℝ)⁻¹) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, inv_pow]
  rw [hrew]
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hmul :
      (N : ℝ) * ∑ i ∈ Finset.Ico 2 N, ((p : ℝ)⁻¹) ^ i ≤
        (N : ℝ) * (((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹)) :=
    mul_le_mul_of_nonneg_left (geom_sum_Ico_two_le hr0 hr1 N) (Nat.cast_nonneg N)
  refine hmul.trans_eq ?_
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma log_div_mul_sub_one_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      6 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub]
  set a := Real.sqrt ((n : ℝ) - 1)
  set b := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hlog : Real.log (n : ℝ) ≤ 2 * b := by
    rw [← hb2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hb
    push_cast
    linarith
  have hba : b ≤ 2 * a := by
    have h : b * (b + 2 * a) ≤ (2 * a) * (b + 2 * a) := by nlinarith
    exact le_of_mul_le_mul_right h (by linarith)
  have hba_diff : (b - a) * (b + a) = 1 := by nlinarith
  have hkey : 2 ≤ 6 * a * (b - a) := by
    have h1 : 2 * (b + a) ≤ 6 * a := by linarith
    have h2 : (2 : ℝ) * (b + a) ≤ 6 * a * (b - a) * (b + a) := by
      calc (2 : ℝ) * (b + a) ≤ 6 * a := h1
        _ = 6 * a * 1 := by ring
        _ = 6 * a * ((b - a) * (b + a)) := by rw [hba_diff]
        _ = 6 * a * (b - a) * (b + a) := by ring
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  rw [div_le_iff₀ hden]
  have hrhs : 6 * (1 / a - 1 / b) * ((n : ℝ) * ((n : ℝ) - 1)) = 6 * a * b * (b - a) := by
    rw [← ha2, ← hb2]
    field_simp
  rw [hrhs]
  nlinarith

private lemma sum_Ico_telescope (f : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Ico 2 (m + 1), (f (n - 1) - f n) = f 1 - f m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_log_div_prime_mul_sub_one_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 := by
  have hsub : (Finset.Iic N).filter Nat.Prime ⊆ Finset.Ico 2 (N + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    simp only [Finset.mem_Ico]
    exact ⟨hp.2.two_le, Nat.lt_succ_of_le hp.1⟩
  have hnonneg :
      ∀ n ∈ Finset.Ico 2 (N + 1),
        n ∉ (Finset.Iic N).filter Nat.Prime →
          0 ≤ Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro n hn _
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    exact div_nonneg hlog hden.le
  calc ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Ico 2 (N + 1),
          Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ ≤ ∑ n ∈ Finset.Ico 2 (N + 1),
          6 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact log_div_mul_sub_one_le n (Finset.mem_Ico.mp hn).1
    _ = 6 * ∑ n ∈ Finset.Ico 2 (N + 1),
          (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 6 * (1 / Real.sqrt ((1 : ℕ) : ℝ) - 1 / Real.sqrt (N : ℝ)) := by
        rw [sum_Ico_telescope (fun n => 1 / Real.sqrt (n : ℝ)) N (by omega)]
    _ ≤ 6 := by
        have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        linarith

theorem sum_log_prime_div_prime_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      Real.log U - C ≤
        ∑ p ∈ (Finset.Iic (Nat.floor U)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  refine ⟨7 + Real.log 2, ?_, ?_⟩
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · intro U hU
    set N : ℕ := Nat.floor U
    have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have h_low : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (N.factorial : ℝ) :=
      log_factorial_ge N
    have h_leg := log_factorial_eq_sum_padicValNat N
    have h_upper :
        Real.log (N.factorial : ℝ) ≤
          (N : ℝ) * (∑ p ∈ (Finset.Iic N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
            (N : ℝ) * (∑ p ∈ (Finset.Iic N).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [h_leg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hvp := padicValNat_factorial_le N p hN2 hprime
      calc (padicValNat p N.factorial : ℝ) * Real.log (p : ℝ)
          ≤ ((N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hvp hlogp
        _ = (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
            ring
    have h_tail :
        ∑ p ∈ (Finset.Iic N).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 :=
      sum_log_div_prime_mul_sub_one_le N hN2
    have h_tail_mul :
        (N : ℝ) * (∑ p ∈ (Finset.Iic N).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (N : ℝ) * 6 :=
      mul_le_mul_of_nonneg_left h_tail hN_pos.le
    have h_N_bound :
        (N : ℝ) * (Real.log (N : ℝ) - 7) ≤
          (N : ℝ) * (∑ p ∈ (Finset.Iic N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
      linarith
    have h_divN :
        Real.log (N : ℝ) - 7 ≤
          ∑ p ∈ (Finset.Iic N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
      le_of_mul_le_mul_left h_N_bound hN_pos
    have h_U2 : U / 2 < (N : ℝ) := by
      have hfl := Nat.sub_one_lt_floor U
      linarith
    have h_logN : Real.log U - Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) h_U2.le
    linarith

end Cl3SecondMoment
end
