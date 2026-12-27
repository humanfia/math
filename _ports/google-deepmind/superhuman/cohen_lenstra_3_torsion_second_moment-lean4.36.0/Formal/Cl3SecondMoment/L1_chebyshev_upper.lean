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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma nat_prod_dvd_of_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    ∏ i ∈ s, f i ∣ n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi) (by rintro rfl; exact ha hi)
    refine hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_cons_self a s)) ?_
    exact ih (hcop.mono (by simp)) (fun i hi => hdvd i (Finset.mem_cons_of_mem hi))

theorem sum_log_prime_div_prime_le (U : ℝ) (hU : 2 ≤ U) :
    (∑ p ∈ (Finset.Iic (Nat.floor U)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
        Real.log U + Real.log 4 ∧
      Real.log U + Real.log 4 ≤ 3 * Real.log U := by
  set N : ℕ := Nat.floor U
  have hN_ge : 2 ≤ N := by
    rw [Nat.le_floor_iff (by linarith)]
    norm_cast
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN_le_U : (N : ℝ) ≤ U := Nat.floor_le (by linarith)
  set P : Finset ℕ := (Finset.Iic N).filter Nat.Prime
  have hP_eq : P = (Finset.range (N + 1)).filter Nat.Prime := by
    ext p
    simp [P]
  have hprod_primorial : ∏ p ∈ P, p ≤ 4 ^ N := by
    rw [hP_eq]
    simpa [primorial] using primorial_le_four_pow N
  have hprod_div_dvd : ∏ p ∈ P, p ^ (N / p) ∣ N.factorial := by
    refine nat_prod_dvd_of_coprime P (fun p => p ^ (N / p)) N.factorial ?_ ?_
    · intro p hp q hq hpq
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have hq' : q.Prime := (Finset.mem_filter.mp hq).2
      exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    · intro p hp
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp'⟩
      let b := max 2 (Nat.log p N + 1)
      have hlt : Nat.log p N < b := by omega
      have hpadic : multiplicity p N.factorial = ∑ i ∈ Finset.Ico 1 b, N / p ^ i :=
        padicValNat_factorial hlt
      have hle : N / p ≤ multiplicity p N.factorial := by
        rw [hpadic]
        have h1 : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        simpa using Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
      exact dvd_trans (pow_dvd_pow p hle) (pow_padicValNat_dvd p N.factorial)
  have hprod_div_le : ∏ p ∈ P, p ^ (N / p) ≤ N.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos N) hprod_div_dvd
  have hprod_succ_le : ∏ p ∈ P, p ^ (N / p + 1) ≤ N ^ N * 4 ^ N := by
    calc ∏ p ∈ P, p ^ (N / p + 1)
        = ∏ p ∈ P, (p ^ (N / p) * p) :=
          Finset.prod_congr rfl fun p _ => pow_succ p (N / p)
      _ = (∏ p ∈ P, p ^ (N / p)) * (∏ p ∈ P, p) := Finset.prod_mul_distrib
      _ ≤ N.factorial * 4 ^ N := Nat.mul_le_mul hprod_div_le hprod_primorial
      _ ≤ N ^ N * 4 ^ N := Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
  have hprod_pos : 0 < ∏ p ∈ P, p ^ (N / p + 1) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hlog_prod_le :
      Real.log (((∏ p ∈ P, p ^ (N / p + 1) : ℕ) : ℝ)) ≤
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 4 := by
    have h1 : Real.log (((∏ p ∈ P, p ^ (N / p + 1) : ℕ) : ℝ)) ≤
        Real.log (((N ^ N * 4 ^ N : ℕ) : ℝ)) := by
      apply Real.log_le_log (Nat.cast_pos.mpr hprod_pos)
      exact_mod_cast hprod_succ_le
    have h2 : Real.log (((N ^ N * 4 ^ N : ℕ) : ℝ)) =
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 4 := by
      push_cast
      rw [Real.log_mul (pow_ne_zero N (ne_of_gt hN_pos)) (by positivity),
        Real.log_pow, Real.log_pow]
    linarith
  have hsum_le_log_prod :
      (N : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
        Real.log (((∏ p ∈ P, p ^ (N / p + 1) : ℕ) : ℝ)) := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_pos.ne'))]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have hdiv_nat : N ≤ p * (N / p + 1) := by
      rw [mul_add, mul_one]
      have h1 : p * (N / p) + N % p = N := Nat.div_add_mod N p
      have h2 : N % p < p := Nat.mod_lt N hp_prime.pos
      omega
    have hdiv_real : (N : ℝ) / (p : ℝ) ≤ ((N / p + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      have hcast : (N : ℝ) ≤ ((p * (N / p + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
      rw [Nat.cast_mul, mul_comm] at hcast
      exact hcast
    rw [Nat.cast_pow, Real.log_pow]
    calc (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
        = ((N : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ ((N / p + 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_real hlog_nonneg
  have hsum_le_N :
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) + Real.log 4 := by
    have hmul : (N : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
        (N : ℝ) * (Real.log (N : ℝ) + Real.log 4) := by linarith
    exact le_of_mul_le_mul_left hmul hN_pos
  have hfirst :
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log U + Real.log 4 := by
    have hlog_le : Real.log (N : ℝ) ≤ Real.log U := Real.log_le_log hN_pos hN_le_U
    linarith
  have hsecond : Real.log U + Real.log 4 ≤ 3 * Real.log U := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    have hlog2_le : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU
    linarith
  exact ⟨hfirst, hsecond⟩

end Cl3SecondMoment
end
