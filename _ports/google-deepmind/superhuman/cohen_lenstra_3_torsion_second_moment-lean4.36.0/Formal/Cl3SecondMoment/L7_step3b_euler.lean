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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma nat_le_totient_mul_two_pow_smallOmega :
    ∀ m : ℕ, 1 ≤ m → m ≤ m.totient * 2 ^ smallOmega m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      simp [smallOmega]
    · have hm0 : m ≠ 0 := by omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      set k := m.factorization p
      have hk : 1 ≤ k := by
        have hmem : p ∈ m.factorization.support := by
          rw [Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨hp, hpdvd, hm0⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      set b := m / p ^ k
      have hmul : p ^ k * b = m := Nat.mul_div_cancel' hpk_dvd
      have hb_pos : 1 ≤ b :=
        Nat.pos_of_ne_zero fun hb0 => by
          rw [hb0, mul_zero] at hmul
          exact hm0 hmul.symm
      have hp_ndvd_b : ¬ p ∣ b := by
        intro hdiv
        have h1 : p ^ (k + 1) ∣ m := by
          rw [← hmul, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hdiv
        exact Nat.pow_succ_factorization_not_dvd hm0 hp h1
      have hcop : Nat.Coprime (p ^ k) b :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_b).pow_left k
      have hpk_ge2 : 2 ≤ p ^ k :=
        le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hb_lt : b < m := by
        rw [← hmul]
        calc b = 1 * b := (one_mul b).symm
          _ < 2 * b := by omega
          _ ≤ p ^ k * b := Nat.mul_le_mul_right b hpk_ge2
      have hih : b ≤ b.totient * 2 ^ smallOmega b := ih b hb_lt hb_pos
      have hpk_le : p ^ k ≤ (p ^ k).totient * 2 ^ smallOmega (p ^ k) := by
        rw [Nat.totient_prime_pow hp (by omega)]
        have hso : smallOmega (p ^ k) = 1 := by
          unfold smallOmega
          rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.card_singleton]
        rw [hso, pow_one, mul_assoc]
        have hp2 : p ≤ (p - 1) * 2 := by
          have := hp.two_le
          omega
        calc p ^ k = p ^ (k - 1 + 1) := by congr 1; omega
          _ = p ^ (k - 1) * p := pow_succ p (k - 1)
          _ ≤ p ^ (k - 1) * ((p - 1) * 2) := Nat.mul_le_mul_left _ hp2
      have hso_mul : smallOmega m = smallOmega (p ^ k) + smallOmega b := by
        unfold smallOmega
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
      have htot_mul : m.totient = (p ^ k).totient * b.totient := by
        rw [← hmul, Nat.totient_mul hcop]
      rw [htot_mul, hso_mul, pow_add]
      calc m = p ^ k * b := hmul.symm
        _ ≤ ((p ^ k).totient * 2 ^ smallOmega (p ^ k)) * (b.totient * 2 ^ smallOmega b) :=
          Nat.mul_le_mul hpk_le hih
        _ = (p ^ k).totient * b.totient * (2 ^ smallOmega (p ^ k) * 2 ^ smallOmega b) := by
          ring

private lemma step3b_g0_sum_bounded :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ X : ℝ,
      (∑ g0 ∈ Finset.Icc 1 (Nat.floor X),
        (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) * (Nat.totient g0 : ℝ))) ≤ C₁ := by
  rcases tau_le_const_mul_rpow (1 / 14 : ℝ) (by norm_num) with ⟨C₀, hC₀_pos, hC₀⟩
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (harmonic_and_power_sum_bounds.2.2.1 (3 / 2 : ℝ) (by norm_num)).1
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨C₀ ^ 4 * (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) + 1, by positivity, ?_⟩
  intro X
  have hterm : ∀ g0 ∈ Finset.Icc 1 (Nat.floor X),
      (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) * (Nat.totient g0 : ℝ)) ≤
        C₀ ^ 4 * (g0 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro g0 hg0_mem
    have hg0 : 1 ≤ g0 := (Finset.mem_Icc.mp hg0_mem).1
    have hg0_pos : (0 : ℝ) < (g0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have htot_pos : (0 : ℝ) < (Nat.totient g0 : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have htau_ge1 : 1 ≤ tau g0 := by
      unfold tau
      exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd g0, by omega⟩⟩
    have htau_pos : (0 : ℝ) < (tau g0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2om : 2 ^ smallOmega g0 ≤ tau g0 := by
      have h := pow_omega_le_tau_pow.1 g0 2 1 hg0 (by norm_num) (by norm_num)
      simpa using h
    have hg0_le_nat : g0 ≤ g0.totient * tau g0 :=
      le_trans (nat_le_totient_mul_two_pow_smallOmega g0 hg0) (Nat.mul_le_mul_left _ h2om)
    have hg0_le : (g0 : ℝ) ≤ (Nat.totient g0 : ℝ) * (tau g0 : ℝ) := by
      exact_mod_cast hg0_le_nat
    have hg0sq : 1 ≤ g0 ^ 2 := by nlinarith
    have htau4_nat : tauK 4 (g0 ^ 2) ≤ tau (g0 ^ 2) ^ 3 :=
      pow_omega_le_tau_pow.2.2.2.2.1 (g0 ^ 2) 4 hg0sq (by norm_num)
    have htau4 : (tauK 4 (g0 ^ 2) : ℝ) ≤ (tau (g0 ^ 2) : ℝ) ^ 3 := by
      exact_mod_cast htau4_nat
    have htau_sq : (tau (g0 ^ 2) : ℝ) ≤ C₀ * (g0 : ℝ) ^ (1 / 7 : ℝ) := by
      have h := hC₀ (g0 ^ 2) hg0sq
      have hrp : ((g0 ^ 2 : ℕ) : ℝ) ^ (1 / 14 : ℝ) = (g0 : ℝ) ^ (1 / 7 : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (g0 : ℝ) 2, ← Real.rpow_mul hg0_pos.le]
        norm_num
      rwa [hrp] at h
    have htau_sq_cube : (tau (g0 ^ 2) : ℝ) ^ 3 ≤ C₀ ^ 3 * (g0 : ℝ) ^ (3 / 7 : ℝ) := by
      calc (tau (g0 ^ 2) : ℝ) ^ 3
          ≤ (C₀ * (g0 : ℝ) ^ (1 / 7 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) htau_sq 3
        _ = C₀ ^ 3 * ((g0 : ℝ) ^ (1 / 7 : ℝ)) ^ (3 : ℕ) := by ring
        _ = C₀ ^ 3 * (g0 : ℝ) ^ (3 / 7 : ℝ) := by
            rw [← Real.rpow_natCast ((g0 : ℝ) ^ (1 / 7 : ℝ)) 3, ← Real.rpow_mul hg0_pos.le]
            norm_num
    have htau_g0 : (tau g0 : ℝ) ≤ C₀ * (g0 : ℝ) ^ (1 / 14 : ℝ) := hC₀ g0 hg0
    have hnum : (tauK 4 (g0 ^ 2) : ℝ) * (tau g0 : ℝ) ≤ C₀ ^ 4 * (g0 : ℝ) ^ (1 / 2 : ℝ) := by
      calc (tauK 4 (g0 ^ 2) : ℝ) * (tau g0 : ℝ)
          ≤ (C₀ ^ 3 * (g0 : ℝ) ^ (3 / 7 : ℝ)) * (C₀ * (g0 : ℝ) ^ (1 / 14 : ℝ)) :=
            mul_le_mul (le_trans htau4 htau_sq_cube) htau_g0 (Nat.cast_nonneg _) (by positivity)
        _ = C₀ ^ 4 * ((g0 : ℝ) ^ (3 / 7 : ℝ) * (g0 : ℝ) ^ (1 / 14 : ℝ)) := by ring
        _ = C₀ ^ 4 * (g0 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hg0_pos]
            norm_num
    have hden : (g0 : ℝ) * (g0 : ℝ) ≤ (g0 : ℝ) * ((Nat.totient g0 : ℝ) * (tau g0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hg0_le hg0_pos.le
    calc (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) * (Nat.totient g0 : ℝ))
        = ((tauK 4 (g0 ^ 2) : ℝ) * (tau g0 : ℝ)) /
            ((g0 : ℝ) * ((Nat.totient g0 : ℝ) * (tau g0 : ℝ))) := by
          field_simp
      _ ≤ (C₀ ^ 4 * (g0 : ℝ) ^ (1 / 2 : ℝ)) / ((g0 : ℝ) * (g0 : ℝ)) :=
          div_le_div₀ (by positivity) hnum (mul_pos hg0_pos hg0_pos) hden
      _ = C₀ ^ 4 * ((g0 : ℝ) ^ (1 / 2 : ℝ) / (g0 : ℝ) ^ (2 : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          ring
      _ = C₀ ^ 4 * (g0 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_sub hg0_pos]
          norm_num
  have hsum_le :
      ∑ g0 ∈ Finset.Icc 1 (Nat.floor X), (g0 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    hsum.sum_le_tsum (Finset.Icc 1 (Nat.floor X))
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc ∑ g0 ∈ Finset.Icc 1 (Nat.floor X),
          (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) * (Nat.totient g0 : ℝ))
      ≤ ∑ g0 ∈ Finset.Icc 1 (Nat.floor X), C₀ ^ 4 * (g0 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = C₀ ^ 4 * ∑ g0 ∈ Finset.Icc 1 (Nat.floor X), (g0 : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ C₀ ^ 4 * (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ C₀ ^ 4 * (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) + 1 := by linarith

private lemma choose_three_le_cube (n : ℕ) : n.choose 3 ≤ n ^ 3 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow n 3)

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private def polyTwoBound (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * (d.factorial : ℝ) / (1 - Real.exp (1 / 2 : ℝ) / 2)

private lemma polyTwoBound_pos (d : ℕ) : 0 < polyTwoBound d := by
  unfold polyTwoBound
  have hden : 0 < 1 - Real.exp (1 / 2 : ℝ) / 2 := by linarith [exp_half_lt_two]
  positivity

private lemma sum_poly_div_two_pow_le (d N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ d / (2 : ℝ) ^ k ≤ polyTwoBound d := by
  set q : ℝ := Real.exp (1 / 2 : ℝ) / 2
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    simp only [q]
    linarith [exp_half_lt_two]
  have hterm : ∀ k : ℕ,
      (k : ℝ) ^ d / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) * q ^ k := by
    intro k
    have hexp : ((k : ℝ) / 2) ^ d / (d.factorial : ℝ) ≤ Real.exp ((k : ℝ) / 2) :=
      Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) d
    have hpow : Real.exp ((k : ℝ) / 2) = Real.exp (1 / 2 : ℝ) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hpow, div_pow, div_div] at hexp
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hkd : (k : ℝ) ^ d ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (1 / 2 : ℝ) ^ k := by
      have h' := (div_le_iff₀ (mul_pos h2d hfac)).mp hexp
      linarith
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (k : ℝ) ^ d / (2 : ℝ) ^ k
        ≤ ((2 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (1 / 2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hkd h2k.le
      _ = (2 : ℝ) ^ d * (d.factorial : ℝ) * q ^ k := by
          simp only [q, div_pow]
          ring
  have hgeom : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt.ne]
    have h1 : 1 - q ^ N ≤ 1 := by linarith [pow_nonneg hq_nonneg N]
    have hden : 0 < 1 - q := by linarith
    have hne1 : q - 1 ≠ 0 := by linarith
    have hne2 : 1 - q ≠ 0 := by linarith
    calc (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by field_simp; ring
      _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right h1 hden.le
  calc ∑ k ∈ Finset.range N, (k : ℝ) ^ d / (2 : ℝ) ^ k
      ≤ ∑ k ∈ Finset.range N, (2 : ℝ) ^ d * (d.factorial : ℝ) * q ^ k :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = (2 : ℝ) ^ d * (d.factorial : ℝ) * ∑ k ∈ Finset.range N, q ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = polyTwoBound d := by
        unfold polyTwoBound
        simp only [q]
        ring

private lemma sum_shift_poly_div_two_pow_le (d c a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, ((k + c : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (k + c) ≤ polyTwoBound d := by
  have hinj : Function.Injective (fun k : ℕ => k + c) :=
    fun _ _ h => Nat.add_right_cancel h
  have hsub : (Finset.Icc a b).image (fun k : ℕ => k + c) ⊆ Finset.range (b + c + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  calc ∑ k ∈ Finset.Icc a b, ((k + c : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (k + c)
      = ∑ y ∈ (Finset.Icc a b).image (fun k : ℕ => k + c), (y : ℝ) ^ d / (2 : ℝ) ^ y := by
        rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    _ ≤ ∑ y ∈ Finset.range (b + c + 1), (y : ℝ) ^ d / (2 : ℝ) ^ y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ polyTwoBound d := sum_poly_div_two_pow_le d (b + c + 1)

private lemma sum_inv_sq_Icc_le_sub (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ 2)⁻¹ ≤ 1 - ((N : ℝ))⁻¹ := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      norm_num
    · have hk1 : 1 ≤ k := by omega
      have hmem : k + 1 ∉ Finset.Icc 2 k := by simp
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert hmem]
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hdiff : ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hdiff, inv_eq_one_div]
        apply one_div_le_one_div_of_le (mul_pos hkpos hk1pos)
        push_cast
        nlinarith
      linarith [ih hk1]

private lemma sum_inv_sq_Icc_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
  by_cases hN : N = 0
  · subst hN
    norm_num
  · have h := sum_inv_sq_Icc_le_sub N (by omega)
    have : 0 ≤ ((N : ℝ))⁻¹ := by positivity
    linarith

private def localTypeWeight (p : ℕ) (τ : LocalType) : ℝ :=
  ((p : ℝ) ^ ((if IsTypeQ3Star p τ then (2 : ℤ) else 0) - (τ.e : ℤ) - (τ.a : ℤ))) *
    (((tauK 4 (p ^ τ.extra) : ℝ) / ((p : ℝ) ^ τ.extra)) ^
      (if τ.e < τ.extra then (1 : ℕ) else 0))

private lemma localTypeWeight_nonneg {p : ℕ} (hp : p.Prime) (τ : LocalType) :
    0 ≤ localTypeWeight p τ := by
  unfold localTypeWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  exact mul_nonneg (zpow_nonneg hp_pos.le _) (by positivity)

private lemma valid_a_eq_one_of_e_eq_one {p : ℕ} {τ : LocalType}
    (hv : τ.IsValid p) (hp : 2 < p) (he : τ.e = 1) : τ.a = 1 := by
  have ha := hv.a_le
  by_contra hne
  have ha0 : τ.a = 0 := by omega
  have hm : τ.m < τ.e := by
    unfold LocalType.m
    omega
  have hbs : τ.bs = 0 := by
    have := hv.eq_of_m_lt hm
    omega
  exact hv.odd_prime hp (by simp [he, ha0, hbs])

private def localTypeBox (E : ℕ) : Finset LocalType :=
  (Fintype.piFinset (fun _ : Fin 9 => Finset.range (E + 1))).image (fun v =>
    ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩)

private lemma mem_localTypeBox {p E : ℕ} {τ : LocalType}
    (hv : τ.IsValid p) (he : τ.e ≤ E) (hex : τ.extra ≤ E) :
    τ ∈ localTypeBox E := by
  unfold localTypeBox
  refine Finset.mem_image.mpr ?_
  refine ⟨![τ.e, τ.a, τ.b2, τ.b3, τ.b4, τ.f2, τ.f3, τ.f4, τ.extra], ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have ha := hv.a_le
    have hb2 := hv.b2_le
    have hb3 := hv.b3_le
    have hb4 := hv.b4_le
    have hf2 := hv.f2_le
    have hf3 := hv.f3_le
    have hf4 := hv.f4_le
    fin_cases i <;> simp <;> omega
  · cases τ
    rfl

private lemma card_localType_fixed_e (e : ℕ) (T : Finset LocalType)
    (hT : ∀ τ ∈ T, τ.e = e ∧ τ.a ≤ e ∧ τ.b2 ≤ e ∧ τ.b3 ≤ e ∧ τ.b4 ≤ e ∧
      τ.f2 ≤ e ∧ τ.f3 ≤ e ∧ τ.f4 ≤ e ∧ τ.extra ≤ e) :
    T.card ≤ (e + 1) ^ 8 := by
  let B : Finset LocalType :=
    (Fintype.piFinset (fun _ : Fin 8 => Finset.range (e + 1))).image (fun v =>
      ⟨e, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩)
  have hsub : T ⊆ B := by
    intro τ hτ
    rcases hT τ hτ with ⟨he, ha, hb2, hb3, hb4, hf2, hf3, hf4, hex⟩
    refine Finset.mem_image.mpr ⟨![τ.a, τ.b2, τ.b3, τ.b4, τ.f2, τ.f3, τ.f4, τ.extra], ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      fin_cases i <;> simp <;> omega
    · cases τ
      simp only at he
      subst he
      rfl
  calc T.card ≤ B.card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset (fun _ : Fin 8 => Finset.range (e + 1))).card := Finset.card_image_le
    _ = (e + 1) ^ 8 := by simp [Fintype.card_piFinset]

private lemma card_localType_fixed_e_extra (e r : ℕ) (T : Finset LocalType)
    (hT : ∀ τ ∈ T, τ.e = e ∧ τ.extra = r ∧ τ.a ≤ e ∧ τ.b2 ≤ e ∧ τ.b3 ≤ e ∧ τ.b4 ≤ e ∧
      τ.f2 ≤ e ∧ τ.f3 ≤ e ∧ τ.f4 ≤ e) :
    T.card ≤ (e + 1) ^ 7 := by
  let B : Finset LocalType :=
    (Fintype.piFinset (fun _ : Fin 7 => Finset.range (e + 1))).image (fun v =>
      ⟨e, v 0, v 1, v 2, v 3, v 4, v 5, v 6, r⟩)
  have hsub : T ⊆ B := by
    intro τ hτ
    rcases hT τ hτ with ⟨he, hr, ha, hb2, hb3, hb4, hf2, hf3, hf4⟩
    refine Finset.mem_image.mpr ⟨![τ.a, τ.b2, τ.b3, τ.b4, τ.f2, τ.f3, τ.f4], ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      fin_cases i <;> simp <;> omega
    · cases τ
      simp only at he hr
      subst he
      subst hr
      rfl
  calc T.card ≤ B.card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset (fun _ : Fin 7 => Finset.range (e + 1))).card := Finset.card_image_le
    _ = (e + 1) ^ 7 := by simp [Fintype.card_piFinset]

private def localEulerConst : ℝ :=
  (4 : ℝ) ^ 8 + 512 + 8 * polyTwoBound 8 + 64 * polyTwoBound 7 * polyTwoBound 3

private lemma localEulerConst_pos : 0 < localEulerConst := by
  unfold localEulerConst
  have h8 := polyTwoBound_pos 8
  have h7 := polyTwoBound_pos 7
  have h3 := polyTwoBound_pos 3
  positivity

private lemma tsum_localTypeWeight_le {p E : ℕ} (hp : p.Prime) :
    (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
      localTypeWeight p τ.1) ≤ localEulerConst * ((p : ℝ) ^ 2)⁻¹ := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp1R : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let S : Finset LocalType :=
    (localTypeBox E).filter (fun τ => IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E)
  have hmemS : ∀ τ : LocalType,
      τ ∈ S ↔ IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E := by
    intro τ
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨hadm, he, hex⟩
    exact mem_localTypeBox hadm.isValid he hex
  let eEquiv : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E} ≃ S :=
    Equiv.subtypeEquivRight (fun τ => (hmemS τ).symm)
  have htsum_eq :
      (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
        localTypeWeight p τ.1) = ∑ τ ∈ S, localTypeWeight p τ := by
    calc (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
            localTypeWeight p τ.1)
        = ∑' (τ : S), localTypeWeight p τ.1 :=
          eEquiv.tsum_eq (fun τ : S => localTypeWeight p τ.1)
      _ = ∑ τ : S, localTypeWeight p τ.1 := tsum_fintype _
      _ = ∑ τ ∈ S, localTypeWeight p τ := Finset.sum_coe_sort S (localTypeWeight p)
  rw [htsum_eq]
  let S1 := S.filter (fun τ => τ.e < τ.extra)
  let S2 := S.filter (fun τ => τ.extra ≤ τ.e ∧ IsTypeQ3Star p τ)
  let S3 := S.filter (fun τ => τ.extra ≤ τ.e ∧ ¬ IsTypeQ3Star p τ ∧ τ.e = 1)
  let S4 := S.filter (fun τ => τ.extra ≤ τ.e ∧ ¬ IsTypeQ3Star p τ ∧ 2 ≤ τ.e)
  have hcover : S ⊆ ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    intro τ hτ
    have hv := ((hmemS τ).mp hτ).1.isValid
    have he1 := hv.e_pos
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter]
    by_cases hlt : τ.e < τ.extra
    · exact Or.inl (Or.inl (Or.inl ⟨hτ, hlt⟩))
    · have hle : τ.extra ≤ τ.e := by omega
      by_cases hq : IsTypeQ3Star p τ
      · exact Or.inl (Or.inl (Or.inr ⟨hτ, hle, hq⟩))
      · by_cases heq : τ.e = 1
        · exact Or.inl (Or.inr ⟨hτ, hle, hq, heq⟩)
        · exact Or.inr ⟨hτ, hle, hq, by omega⟩
  have hle_union : ∀ A B : Finset LocalType,
      ∑ τ ∈ A ∪ B, localTypeWeight p τ ≤
        ∑ τ ∈ A, localTypeWeight p τ + ∑ τ ∈ B, localTypeWeight p τ := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := localTypeWeight p)
    have h0 : 0 ≤ ∑ τ ∈ A ∩ B, localTypeWeight p τ :=
      Finset.sum_nonneg (fun τ _ => localTypeWeight_nonneg hp τ)
    linarith
  have hsplit : ∑ τ ∈ S, localTypeWeight p τ ≤
      ∑ τ ∈ S1, localTypeWeight p τ + ∑ τ ∈ S2, localTypeWeight p τ +
        ∑ τ ∈ S3, localTypeWeight p τ + ∑ τ ∈ S4, localTypeWeight p τ := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg hcover
      (fun τ _ _ => localTypeWeight_nonneg hp τ)
    linarith [hle_union ((S1 ∪ S2) ∪ S3) S4, hle_union (S1 ∪ S2) S3, hle_union S1 S2]
  have hS2 : ∑ τ ∈ S2, localTypeWeight p τ ≤ (4 : ℝ) ^ 8 * ((p : ℝ) ^ 2)⁻¹ := by
    have hcard : S2.card ≤ (3 + 1) ^ 8 := by
      apply card_localType_fixed_e 3 S2
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτS, hle, hq⟩
      have hv := ((hmemS τ).mp hτS).1.isValid
      have he3 : τ.e = 3 := hq.2.1
      exact ⟨he3, he3 ▸ hv.a_le, he3 ▸ hv.b2_le, he3 ▸ hv.b3_le, he3 ▸ hv.b4_le,
        he3 ▸ hv.f2_le, he3 ▸ hv.f3_le, he3 ▸ hv.f4_le, he3 ▸ hle⟩
    have hw : ∀ τ ∈ S2, localTypeWeight p τ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨_, hle, hq⟩
      have he3 : τ.e = 3 := hq.2.1
      have ha1 : τ.a = 1 := hq.2.2.1
      unfold localTypeWeight
      rw [if_pos hq, if_neg (by omega), pow_zero, mul_one, he3, ha1]
      norm_num
    calc ∑ τ ∈ S2, localTypeWeight p τ
        ≤ ∑ _τ ∈ S2, ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hw
      _ = (S2.card : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by simp
      _ ≤ (4 : ℝ) ^ 8 * ((p : ℝ) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  have hS3 : ∑ τ ∈ S3, localTypeWeight p τ ≤ 512 * ((p : ℝ) ^ 2)⁻¹ := by
    have hcard : S3.card ≤ (1 + 1) ^ 8 := by
      apply card_localType_fixed_e 1 S3
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτS, hle, _, he1⟩
      have hv := ((hmemS τ).mp hτS).1.isValid
      exact ⟨he1, he1 ▸ hv.a_le, he1 ▸ hv.b2_le, he1 ▸ hv.b3_le, he1 ▸ hv.b4_le,
        he1 ▸ hv.f2_le, he1 ▸ hv.f3_le, he1 ▸ hv.f4_le, he1 ▸ hle⟩
    have hw : ∀ τ ∈ S3, localTypeWeight p τ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτS, hle, hnq, he1⟩
      have hv := ((hmemS τ).mp hτS).1.isValid
      unfold localTypeWeight
      rw [if_neg hnq, if_neg (by omega), pow_zero, mul_one, he1]
      by_cases hp_eq2 : p = 2
      · subst hp_eq2
        have hexp : (0 : ℤ) - (1 : ℕ) - (τ.a : ℤ) ≤ -1 := by omega
        calc (2 : ℝ) ^ ((0 : ℤ) - (1 : ℕ) - (τ.a : ℤ))
            ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
          _ = 2 * ((2 : ℝ) ^ 2)⁻¹ := by norm_num
      · have ha1 : τ.a = 1 := valid_a_eq_one_of_e_eq_one hv (by omega) he1
        rw [ha1]
        have heq : (p : ℝ) ^ ((0 : ℤ) - (1 : ℕ) - (1 : ℕ)) = ((p : ℝ) ^ 2)⁻¹ := by
          norm_num
        rw [heq]
        have : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
        linarith
    calc ∑ τ ∈ S3, localTypeWeight p τ
        ≤ ∑ _τ ∈ S3, 2 * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hw
      _ = (S3.card : ℝ) * (2 * ((p : ℝ) ^ 2)⁻¹) := by simp
      _ ≤ (256 : ℝ) * (2 * ((p : ℝ) ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : S3.card ≤ 256 := by omega
          exact_mod_cast this
      _ = 512 * ((p : ℝ) ^ 2)⁻¹ := by ring
  have hS4 : ∑ τ ∈ S4, localTypeWeight p τ ≤ 8 * polyTwoBound 8 * ((p : ℝ) ^ 2)⁻¹ := by
    have hmaps : ∀ τ ∈ S4, τ.e ∈ Finset.Icc 2 E := by
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτS, _, _, he2⟩
      exact Finset.mem_Icc.mpr ⟨he2, ((hmemS τ).mp hτS).2.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ e ∈ Finset.Icc 2 E,
        ∑ τ ∈ S4.filter (fun τ => τ.e = e), localTypeWeight p τ ≤
          8 * ((p : ℝ) ^ 2)⁻¹ * (((e + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (e + 1)) := by
      intro e he_mem
      have he2 : 2 ≤ e := (Finset.mem_Icc.mp he_mem).1
      have hcard : (S4.filter (fun τ => τ.e = e)).card ≤ (e + 1) ^ 8 := by
        apply card_localType_fixed_e e
        intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτ4, heq⟩
        rcases Finset.mem_filter.mp hτ4 with ⟨hτS, hle, _, _⟩
        have hv := ((hmemS τ).mp hτS).1.isValid
        exact ⟨heq, heq ▸ hv.a_le, heq ▸ hv.b2_le, heq ▸ hv.b3_le, heq ▸ hv.b4_le,
          heq ▸ hv.f2_le, heq ▸ hv.f3_le, heq ▸ hv.f4_le, heq ▸ hle⟩
      have hpe : ((p : ℝ) ^ e)⁻¹ ≤ 8 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (e + 1) := by
        have h1 : (p : ℝ) ^ 2 * (2 : ℝ) ^ (e - 2) ≤ (p : ℝ) ^ e := by
          calc (p : ℝ) ^ 2 * (2 : ℝ) ^ (e - 2)
              ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ (e - 2) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2R _) (by positivity)
            _ = (p : ℝ) ^ (2 + (e - 2)) := (pow_add _ _ _).symm
            _ = (p : ℝ) ^ e := by congr 1; omega
        have h2 : (2 : ℝ) ^ (e + 1) = (2 : ℝ) ^ (e - 2) * 8 := by
          have : e + 1 = (e - 2) + 3 := by omega
          rw [this, pow_add]
          norm_num
        rw [h2]
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2 * (2 : ℝ) ^ (e - 2)) h1
        calc ((p : ℝ) ^ e)⁻¹ ≤ ((p : ℝ) ^ 2 * (2 : ℝ) ^ (e - 2))⁻¹ := hinv
          _ = 8 * ((p : ℝ) ^ 2)⁻¹ / ((2 : ℝ) ^ (e - 2) * 8) := by
              rw [mul_inv]
              field_simp
      have hw : ∀ τ ∈ S4.filter (fun τ => τ.e = e),
          localTypeWeight p τ ≤ 8 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (e + 1) := by
        intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτ4, heq⟩
        rcases Finset.mem_filter.mp hτ4 with ⟨_, hle, hnq, _⟩
        unfold localTypeWeight
        rw [if_neg hnq, if_neg (by omega), pow_zero, mul_one, heq]
        have hexp : (0 : ℤ) - (e : ℤ) - (τ.a : ℤ) ≤ -(e : ℤ) := by omega
        calc (p : ℝ) ^ ((0 : ℤ) - (e : ℤ) - (τ.a : ℤ))
            ≤ (p : ℝ) ^ (-(e : ℤ)) := zpow_le_zpow_right₀ hp1R hexp
          _ = ((p : ℝ) ^ e)⁻¹ := by rw [zpow_neg, zpow_natCast]
          _ ≤ 8 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (e + 1) := hpe
      calc ∑ τ ∈ S4.filter (fun τ => τ.e = e), localTypeWeight p τ
          ≤ ∑ _τ ∈ S4.filter (fun τ => τ.e = e), 8 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (e + 1) :=
            Finset.sum_le_sum hw
        _ = ((S4.filter (fun τ => τ.e = e)).card : ℝ) *
              (8 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (e + 1)) := by simp
        _ ≤ (((e + 1 : ℕ) : ℝ) ^ 8) * (8 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (e + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hcard
        _ = 8 * ((p : ℝ) ^ 2)⁻¹ * (((e + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (e + 1)) := by ring
    calc ∑ e ∈ Finset.Icc 2 E, ∑ τ ∈ S4.filter (fun τ => τ.e = e), localTypeWeight p τ
        ≤ ∑ e ∈ Finset.Icc 2 E,
            8 * ((p : ℝ) ^ 2)⁻¹ * (((e + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (e + 1)) :=
          Finset.sum_le_sum hfib
      _ = 8 * ((p : ℝ) ^ 2)⁻¹ *
            ∑ e ∈ Finset.Icc 2 E, ((e + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (e + 1) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * ((p : ℝ) ^ 2)⁻¹ * polyTwoBound 8 :=
          mul_le_mul_of_nonneg_left (sum_shift_poly_div_two_pow_le 8 1 2 E) (by positivity)
      _ = 8 * polyTwoBound 8 * ((p : ℝ) ^ 2)⁻¹ := by ring
  have hS1 : ∑ τ ∈ S1, localTypeWeight p τ ≤
      64 * polyTwoBound 7 * polyTwoBound 3 * ((p : ℝ) ^ 2)⁻¹ := by
    have hmaps : ∀ τ ∈ S1, (τ.e, τ.extra) ∈ (Finset.Icc 1 E) ×ˢ (Finset.Icc 2 E) := by
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτS, hlt⟩
      rcases (hmemS τ).mp hτS with ⟨hadm, heE, hexE⟩
      have he1 := hadm.isValid.e_pos
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨he1, heE⟩, ⟨by omega, hexE⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
    have hfib : ∀ e ∈ Finset.Icc 1 E, ∀ r ∈ Finset.Icc 2 E,
        ∑ τ ∈ S1.filter (fun τ => (τ.e, τ.extra) = (e, r)), localTypeWeight p τ ≤
          64 * ((p : ℝ) ^ 2)⁻¹ *
            (((e + 1 : ℕ) : ℝ) ^ 7 / (2 : ℝ) ^ (e + 1)) *
            (((r + 3 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (r + 3)) := by
      intro e he_mem r hr_mem
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr_mem).1
      have hcard : (S1.filter (fun τ => (τ.e, τ.extra) = (e, r))).card ≤ (e + 1) ^ 7 := by
        apply card_localType_fixed_e_extra e r
        intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτ1, her⟩
        have heq : τ.e = e := congrArg Prod.fst her
        have hreq : τ.extra = r := congrArg Prod.snd her
        have hv := ((hmemS τ).mp (Finset.mem_filter.mp hτ1).1).1.isValid
        exact ⟨heq, hreq, heq ▸ hv.a_le, heq ▸ hv.b2_le, heq ▸ hv.b3_le, heq ▸ hv.b4_le,
          heq ▸ hv.f2_le, heq ▸ hv.f3_le, heq ▸ hv.f4_le⟩
      have hpe : ((p : ℝ) ^ e)⁻¹ ≤ 2 / (2 : ℝ) ^ (e + 1) := by
        have h1 : (2 : ℝ) ^ e ≤ (p : ℝ) ^ e :=
          pow_le_pow_left₀ (by norm_num) hp2R e
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ e) h1
        calc ((p : ℝ) ^ e)⁻¹ ≤ ((2 : ℝ) ^ e)⁻¹ := hinv
          _ = 2 / (2 : ℝ) ^ (e + 1) := by rw [pow_succ]; field_simp
      have hpr : ((p : ℝ) ^ r)⁻¹ ≤ 32 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (r + 3) := by
        have h1 : (p : ℝ) ^ 2 * (2 : ℝ) ^ (r - 2) ≤ (p : ℝ) ^ r := by
          calc (p : ℝ) ^ 2 * (2 : ℝ) ^ (r - 2)
              ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ (r - 2) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2R _) (by positivity)
            _ = (p : ℝ) ^ (2 + (r - 2)) := (pow_add _ _ _).symm
            _ = (p : ℝ) ^ r := by congr 1; omega
        have h2 : (2 : ℝ) ^ (r + 3) = (2 : ℝ) ^ (r - 2) * 32 := by
          have : r + 3 = (r - 2) + 5 := by omega
          rw [this, pow_add]
          norm_num
        rw [h2]
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2 * (2 : ℝ) ^ (r - 2)) h1
        calc ((p : ℝ) ^ r)⁻¹ ≤ ((p : ℝ) ^ 2 * (2 : ℝ) ^ (r - 2))⁻¹ := hinv
          _ = 32 * ((p : ℝ) ^ 2)⁻¹ / ((2 : ℝ) ^ (r - 2) * 32) := by
              rw [mul_inv]
              field_simp
      have htau4r : (tauK 4 (p ^ r) : ℝ) ≤ ((r + 3 : ℕ) : ℝ) ^ 3 := by
        have h1 : tauK 4 (p ^ r) = (r + 3).choose 3 :=
          pow_omega_le_tau_pow.2.2.2.1 4 p r (by norm_num) hp
        have h2 : tauK 4 (p ^ r) ≤ (r + 3) ^ 3 := h1 ▸ choose_three_le_cube (r + 3)
        exact_mod_cast h2
      have hw : ∀ τ ∈ S1.filter (fun τ => (τ.e, τ.extra) = (e, r)),
          localTypeWeight p τ ≤
            (2 / (2 : ℝ) ^ (e + 1)) *
              (((r + 3 : ℕ) : ℝ) ^ 3 * (32 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (r + 3))) := by
        intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτ1, her⟩
        have hlt : τ.e < τ.extra := (Finset.mem_filter.mp hτ1).2
        have heq : τ.e = e := congrArg Prod.fst her
        have hreq : τ.extra = r := congrArg Prod.snd her
        have hnq : ¬ IsTypeQ3Star p τ := fun hq => by
          have := hq.2.2.2.1
          omega
        unfold localTypeWeight
        rw [if_neg hnq, if_pos hlt, pow_one, heq, hreq]
        have hfirst : (p : ℝ) ^ ((0 : ℤ) - (e : ℤ) - (τ.a : ℤ)) ≤ 2 / (2 : ℝ) ^ (e + 1) := by
          have hexp : (0 : ℤ) - (e : ℤ) - (τ.a : ℤ) ≤ -(e : ℤ) := by omega
          calc (p : ℝ) ^ ((0 : ℤ) - (e : ℤ) - (τ.a : ℤ))
              ≤ (p : ℝ) ^ (-(e : ℤ)) := zpow_le_zpow_right₀ hp1R hexp
            _ = ((p : ℝ) ^ e)⁻¹ := by rw [zpow_neg, zpow_natCast]
            _ ≤ 2 / (2 : ℝ) ^ (e + 1) := hpe
        have hsecond : (tauK 4 (p ^ r) : ℝ) / (p : ℝ) ^ r ≤
            ((r + 3 : ℕ) : ℝ) ^ 3 * (32 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (r + 3)) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul htau4r hpr (by positivity) (by positivity)
        exact mul_le_mul hfirst hsecond (by positivity) (by positivity)
      calc ∑ τ ∈ S1.filter (fun τ => (τ.e, τ.extra) = (e, r)), localTypeWeight p τ
          ≤ ∑ _τ ∈ S1.filter (fun τ => (τ.e, τ.extra) = (e, r)),
              (2 / (2 : ℝ) ^ (e + 1)) *
                (((r + 3 : ℕ) : ℝ) ^ 3 * (32 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (r + 3))) :=
            Finset.sum_le_sum hw
        _ = ((S1.filter (fun τ => (τ.e, τ.extra) = (e, r))).card : ℝ) *
              ((2 / (2 : ℝ) ^ (e + 1)) *
                (((r + 3 : ℕ) : ℝ) ^ 3 * (32 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (r + 3)))) := by
            simp
        _ ≤ (((e + 1 : ℕ) : ℝ) ^ 7) *
              ((2 / (2 : ℝ) ^ (e + 1)) *
                (((r + 3 : ℕ) : ℝ) ^ 3 * (32 * ((p : ℝ) ^ 2)⁻¹ / (2 : ℝ) ^ (r + 3)))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hcard
        _ = 64 * ((p : ℝ) ^ 2)⁻¹ *
              (((e + 1 : ℕ) : ℝ) ^ 7 / (2 : ℝ) ^ (e + 1)) *
              (((r + 3 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (r + 3)) := by ring
    have he_sum : ∑ e ∈ Finset.Icc 1 E, ((e + 1 : ℕ) : ℝ) ^ 7 / (2 : ℝ) ^ (e + 1) ≤
        polyTwoBound 7 := sum_shift_poly_div_two_pow_le 7 1 1 E
    have hr_sum : ∑ r ∈ Finset.Icc 2 E, ((r + 3 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (r + 3) ≤
        polyTwoBound 3 := sum_shift_poly_div_two_pow_le 3 3 2 E
    calc ∑ e ∈ Finset.Icc 1 E, ∑ r ∈ Finset.Icc 2 E,
            ∑ τ ∈ S1.filter (fun τ => (τ.e, τ.extra) = (e, r)), localTypeWeight p τ
        ≤ ∑ e ∈ Finset.Icc 1 E, ∑ r ∈ Finset.Icc 2 E,
            64 * ((p : ℝ) ^ 2)⁻¹ *
              (((e + 1 : ℕ) : ℝ) ^ 7 / (2 : ℝ) ^ (e + 1)) *
              (((r + 3 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (r + 3)) :=
          Finset.sum_le_sum (fun e he => Finset.sum_le_sum (fun r hr => hfib e he r hr))
      _ = 64 * ((p : ℝ) ^ 2)⁻¹ *
            (∑ e ∈ Finset.Icc 1 E, ((e + 1 : ℕ) : ℝ) ^ 7 / (2 : ℝ) ^ (e + 1)) *
            (∑ r ∈ Finset.Icc 2 E, ((r + 3 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (r + 3)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          rw [← Finset.mul_sum]
      _ ≤ 64 * ((p : ℝ) ^ 2)⁻¹ * polyTwoBound 7 * polyTwoBound 3 := by
          have h1 : 64 * ((p : ℝ) ^ 2)⁻¹ *
              (∑ e ∈ Finset.Icc 1 E, ((e + 1 : ℕ) : ℝ) ^ 7 / (2 : ℝ) ^ (e + 1)) ≤
              64 * ((p : ℝ) ^ 2)⁻¹ * polyTwoBound 7 :=
            mul_le_mul_of_nonneg_left he_sum (by positivity)
          have h2 : 0 ≤ ∑ r ∈ Finset.Icc 2 E, ((r + 3 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ (r + 3) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          have h7pos := polyTwoBound_pos 7
          exact mul_le_mul h1 hr_sum h2 (by positivity)
      _ = 64 * polyTwoBound 7 * polyTwoBound 3 * ((p : ℝ) ^ 2)⁻¹ := by ring
  unfold localEulerConst
  linarith

theorem step3b_g0_and_0d_euler_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (E : ℕ), 2 ≤ X → 1 ≤ E →
      (∑ g0 ∈ Finset.Icc 1 (Nat.floor X),
        (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) * (Nat.totient g0 : ℝ))) ≤ C ∧
      (∏ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime,
        (1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
            ((p : ℝ) ^ ((if IsTypeQ3Star p τ.1 then (2 : ℤ) else 0) - (τ.1.e : ℤ) - (τ.1.a : ℤ))) *
              (((tauK 4 (p ^ τ.1.extra) : ℝ) / ((p : ℝ) ^ τ.1.extra)) ^
                (if τ.1.e < τ.1.extra then (1 : ℕ) else 0))))) ≤ C := by
  rcases step3b_g0_sum_bounded with ⟨C₁, hC₁_pos, hC₁⟩
  let C₂ : ℝ := Real.exp (6 * localEulerConst)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), ?_⟩
  intro X E _ _
  refine ⟨le_trans (hC₁ X) (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  let P : Finset ℕ := (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime
  have hfac : ∀ p ∈ P,
      1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
        (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
          localTypeWeight p τ.1) ≤
        Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hfrac : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hp_sub]
      linarith
    have htsum_nonneg :
        0 ≤ ∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
          localTypeWeight p τ.1 :=
      tsum_nonneg (fun τ => localTypeWeight_nonneg hp τ.1)
    have htsum_le := tsum_localTypeWeight_le (E := E) hp
    have hprod_le :
        3 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
            localTypeWeight p τ.1) ≤
          6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹ := by
      calc 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
            (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
              localTypeWeight p τ.1)
          ≤ (3 * 2) * (localEulerConst * ((p : ℝ) ^ 2)⁻¹) :=
            mul_le_mul (by linarith) htsum_le htsum_nonneg (by norm_num)
        _ = 6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹ := by ring
    calc 1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
            (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
              localTypeWeight p τ.1)
        ≤ 6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹ + 1 := by linarith
      _ ≤ Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹) := Real.add_one_le_exp _
  have hnonneg : ∀ p ∈ P,
      0 ≤ 1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
        (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
          localTypeWeight p τ.1) := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have htsum_nonneg :
        0 ≤ ∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
          localTypeWeight p τ.1 :=
      tsum_nonneg (fun τ => localTypeWeight_nonneg hp τ.1)
    have hfrac_nonneg : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    nlinarith
  have hsum_p : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ n ∈ Finset.Icc 2 (Nat.floor X), ((n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ 1 := sum_inv_sq_Icc_le_one (Nat.floor X)
  calc (∏ p ∈ P,
          (1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
            (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
              localTypeWeight p τ.1)))
      ≤ ∏ p ∈ P, Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹) := by
        have key : ∀ T : Finset ℕ,
            (∀ p ∈ T, 0 ≤ 1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
              (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
                localTypeWeight p τ.1)) →
            (∀ p ∈ T, 1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
              (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
                localTypeWeight p τ.1) ≤
                Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹)) →
            (0 ≤ ∏ p ∈ T, (1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
                (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
                  localTypeWeight p τ.1)) ∧
              ∏ p ∈ T, (1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
                (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
                  localTypeWeight p τ.1)) ≤
              ∏ p ∈ T, Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹)) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _ _
            constructor <;> simp
          | insert a T ha ih =>
            intro hf hfg
            obtain ⟨h0, hle⟩ := ih
              (fun p hp => hf p (Finset.mem_insert_of_mem hp))
              (fun p hp => hfg p (Finset.mem_insert_of_mem hp))
            have hfa : 0 ≤ 1 + 3 * ((a : ℝ) / ((a : ℝ) - 1)) *
                (∑' (τ : {τ : LocalType // IsAdmissibleLocalType a τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
                  localTypeWeight a τ.1) :=
              hf a (Finset.mem_insert_self a T)
            have hga : 0 ≤ Real.exp (6 * localEulerConst * ((a : ℝ) ^ 2)⁻¹) :=
              (Real.exp_pos _).le
            have hGa : (∏ p ∈ insert a T, Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹)) =
                Real.exp (6 * localEulerConst * ((a : ℝ) ^ 2)⁻¹) *
                (∏ p ∈ T, Real.exp (6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹)) :=
              Finset.prod_insert ha
            rw [hGa, Finset.prod_insert ha]
            exact ⟨mul_nonneg hfa h0,
              mul_le_mul (hfg a (Finset.mem_insert_self a T)) hle h0 hga⟩
        exact (key P (fun p hp => hnonneg p hp) (fun p hp => hfac p hp)).2
    _ = Real.exp (∑ p ∈ P, 6 * localEulerConst * ((p : ℝ) ^ 2)⁻¹) :=
        (Real.exp_sum P _).symm
    _ = Real.exp (6 * localEulerConst * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (6 * localEulerConst * 1) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hsum_p (mul_nonneg (by norm_num) localEulerConst_pos.le)
    _ = C₂ := by simp only [C₂, mul_one]

end Cl3SecondMoment
end
