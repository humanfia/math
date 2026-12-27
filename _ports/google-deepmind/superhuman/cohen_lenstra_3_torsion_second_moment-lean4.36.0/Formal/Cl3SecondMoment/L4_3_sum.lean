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
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L1_rankin_smooth

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma ico_one_ceil_card_le (X : ℝ) (hX : 0 ≤ X) :
    ((Finset.Ico 1 (Nat.ceil X)).card : ℝ) ≤ X := by
  rw [Nat.card_Ico]
  by_cases h : Nat.ceil X ≤ 1
  · have h0 : Nat.ceil X - 1 = 0 := Nat.sub_eq_zero_of_le h
    rw [h0]
    simpa using hX
  · have hlt : Nat.ceil X - 1 < Nat.ceil X := by omega
    exact le_of_lt (Nat.lt_ceil.mp hlt)

private lemma ico_one_ceil_subset_icc_floor_of_le {X Y : ℝ} (hXY : X ≤ Y) :
    Finset.Ico 1 (Nat.ceil X) ⊆ Finset.Icc 1 (Nat.floor Y) := by
  intro n hn
  rw [Finset.mem_Ico] at hn
  rw [Finset.mem_Icc]
  refine ⟨hn.1, Nat.le_floor ?_⟩
  exact le_trans (le_of_lt (Nat.lt_ceil.mp hn.2)) hXY

private lemma sum_inv_sq_ico_le_two_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hsplit : Finset.Ico 1 (m + 1 + 1) =
          insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

private lemma sum_inv_sq_ico_le_two (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ n =>
    by_cases hn : n = 0
    · subst hn
      norm_num
    · have h := sum_inv_sq_ico_le_two_sub n (by omega)
      have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith

private lemma log_le_rpow_div (x ε : ℝ) (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

private lemma one_add_log_le_rpow (B X : ℝ) (hB : 2 ≤ B) (hX1 : 1 ≤ X) (hX2 : X ≤ 16 * B ^ 3) :
    1 + Real.log X ≤ 141 * B ^ (1 / 20 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hXpos : 0 < X := by linarith
  have h16 : 16 * B ^ 3 ≤ B ^ 7 := by
    have hB4 : (16 : ℝ) ≤ B ^ 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ B ^ 4 := pow_le_pow_left₀ (by norm_num) hB 4
    have hB3 : 0 ≤ B ^ 3 := by positivity
    calc 16 * B ^ 3 ≤ B ^ 4 * B ^ 3 := by gcongr
      _ = B ^ 7 := by ring
  have hlogX : Real.log X ≤ 7 * Real.log B := by
    calc Real.log X ≤ Real.log (B ^ 7) := Real.log_le_log hXpos (le_trans hX2 h16)
      _ = 7 * Real.log B := by rw [Real.log_pow]; norm_num
  have hlogB : Real.log B ≤ 20 * B ^ (1 / 20 : ℝ) := by
    have h := log_le_rpow_div B (1 / 20 : ℝ) hBpos (by norm_num)
    linarith
  have hBrpow : 1 ≤ B ^ (1 / 20 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
  linarith

private lemma sqrt_sixteen_mul_cube (B : ℝ) (hB : 0 ≤ B) :
    Real.sqrt (16 * B ^ 3) = 4 * B ^ (3 / 2 : ℝ) := by
  have hnonneg : 0 ≤ 4 * B ^ (3 / 2 : ℝ) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  have hsq : (B ^ (3 / 2 : ℝ)) ^ 2 = B ^ 3 := by
    rw [← Real.rpow_natCast (B ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hB]
    norm_num
  calc 16 * B ^ 3 = 16 * (B ^ (3 / 2 : ℝ)) ^ 2 := by rw [hsq]
    _ = (4 * B ^ (3 / 2 : ℝ)) ^ 2 := by ring

private lemma s2_good_decomp (s2 N : ℕ) (hs2 : 1 ≤ s2) (hN : 1 ≤ N) :
    let b := ∏ p ∈ s2.primeFactors.filter (fun p => p ∣ N), p ^ s2.factorization p
    let a := s2 / b
    1 ≤ b ∧ 1 ≤ a ∧ b * a = s2 ∧ ∀ p ∈ b.primeFactors, p ∈ N.primeFactors := by
  intro b a
  have hs2_ne : s2 ≠ 0 := by omega
  have hN_ne : N ≠ 0 := by omega
  have hfac : ∏ p ∈ s2.primeFactors, p ^ s2.factorization p = s2 := by
    have h := Nat.prod_factorization_pow_eq_self hs2_ne
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  set a' := ∏ p ∈ s2.primeFactors.filter (fun p => ¬ p ∣ N), p ^ s2.factorization p
  have hprod : b * a' = s2 := by
    rw [← hfac]
    exact Finset.prod_filter_mul_prod_filter_not s2.primeFactors (fun p => p ∣ N)
      (fun p => p ^ s2.factorization p)
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    rw [hb0, zero_mul] at hprod
    omega
  have ha'_pos : 0 < a' := by
    by_contra h
    have ha0 : a' = 0 := by omega
    rw [ha0, mul_zero] at hprod
    omega
  have ha_eq : a = a' := by
    show s2 / b = a'
    rw [← hprod, Nat.mul_div_cancel_left a' hb_pos]
  refine ⟨by omega, by omega, by rw [ha_eq]; exact hprod, ?_⟩
  intro q hq
  rw [Nat.mem_primeFactors] at hq ⊢
  refine ⟨hq.1, ?_, hN_ne⟩
  have hdvd : q ∣ ∏ p ∈ s2.primeFactors.filter (fun p => p ∣ N), p ^ s2.factorization p := hq.2.1
  obtain ⟨p, hp_mem, hqp⟩ := (hq.1.prime.dvd_finsetProd_iff _).mp hdvd
  rw [Finset.mem_filter] at hp_mem
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem.1
  have hqp' : q ∣ p := hq.1.dvd_of_dvd_pow hqp
  have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq.1 hp_prime).mp hqp'
  rw [hEq]
  exact hp_mem.2

private lemma inv_one_sub_prime_rpow_le_16 (p : ℕ) (hp : 2 ≤ p) :
    0 ≤ (1 - (p : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹ ∧ (1 - (p : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹ ≤ 16 := by
  have h2lt : (2 : ℝ) ^ (-(1 / 10 : ℝ)) < 15 / 16 := by
    have hpow : ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ (10 : ℕ) < (15 / 16 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 10 : ℝ))) 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow
  have hple : (p : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 10 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by norm_num)
    · exact_mod_cast hp
    · norm_num
  have hsub : (1 / 16 : ℝ) < 1 - (p : ℝ) ^ (-(1 / 10 : ℝ)) := by linarith
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(1 / 10 : ℝ)) := by linarith
  refine ⟨by positivity, ?_⟩
  rw [inv_le_comm₀ hsub_pos (by norm_num)]
  linarith

private lemma factor_bound_aux (C1 : ℝ) (hC1 : 0 < C1)
    (htau : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C1 * (m : ℝ) ^ (1 / 120 : ℝ))
    (B : ℝ) (hB : 2 ≤ B) (g v1' s1 s2 k : ℕ)
    (hg : g ∈ Finset.Ico 1 (Nat.ceil (2 * B)))
    (hv1' : v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))))
    (hs1 : s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))))
    (hs2 : s2 ∈ (Finset.Ico 1
      (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).filter
      (fun s2 => g ^ 2 * v1' ^ 3 ≠ s1 * s2 ^ 2))
    (hk : k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))))) :
    4 * (tauK 3 ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 -
          (s1 : ℤ) * (s2 : ℤ) ^ 2)).natAbs : ℝ) *
      (3 : ℝ) ^ smallOmega
        (s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
          p ^ s2.factorization p))
      ≤ (4 * C1 ^ 4 * (4 : ℝ) ^ (1 / 60 : ℝ) * (24 : ℝ) ^ (1 / 60 : ℝ)) * B ^ (1 / 10 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  rw [Finset.mem_Ico] at hg hv1' hs1 hk
  rw [Finset.mem_filter, Finset.mem_Ico] at hs2
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg.1
  have hv1'_pos : (0 : ℝ) < (v1' : ℝ) := by exact_mod_cast hv1'.1
  have hs1_pos : (0 : ℝ) < (s1 : ℝ) := by exact_mod_cast hs1.1
  have hs2_pos : (0 : ℝ) < (s2 : ℝ) := by exact_mod_cast hs2.1.1
  have hgv1' : (g : ℝ) * (v1' : ℝ) < 2 * B := by
    have h := Nat.lt_ceil.mp hv1'.2
    rwa [lt_div_iff₀ hg_pos, mul_comm] at h
  have hgs1s2 : (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 < 16 * B ^ 3 := by
    have h := Nat.lt_ceil.mp hs2.1.2
    have hsq : (s2 : ℝ) ^ 2 < 16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)) := by
      have hnonneg : 0 ≤ 16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)) := by positivity
      calc (s2 : ℝ) ^ 2 < (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))]) h
        _ = 16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)) := Real.sq_sqrt hnonneg
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hsq
  set M := ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2)).natAbs
  have hM_ge : 1 ≤ M := by
    by_contra h
    have hM0 : M = 0 := by omega
    have hz0 : (g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2) = 0 :=
      Int.natAbs_eq_zero.mp hM0
    have hgz : (g : ℤ) ≠ 0 := by omega
    have hsub0 : (g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2 = 0 :=
      (mul_eq_zero.mp hz0).resolve_left hgz
    have heq_z : (g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 = (s1 : ℤ) * (s2 : ℤ) ^ 2 := sub_eq_zero.mp hsub0
    have heq_n : g ^ 2 * v1' ^ 3 = s1 * s2 ^ 2 := by exact_mod_cast heq_z
    exact hs2.2 heq_n
  have hM_le : (M : ℝ) ≤ 24 * B ^ 3 := by
    have hcast : (M : ℝ) = |(g : ℝ) * ((g : ℝ) ^ 2 * (v1' : ℝ) ^ 3 - (s1 : ℝ) * (s2 : ℝ) ^ 2)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [hcast]
    have hrew : (g : ℝ) * ((g : ℝ) ^ 2 * (v1' : ℝ) ^ 3 - (s1 : ℝ) * (s2 : ℝ) ^ 2) =
        ((g : ℝ) * (v1' : ℝ)) ^ 3 - (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 := by ring
    rw [hrew]
    have h1 : ((g : ℝ) * (v1' : ℝ)) ^ 3 < 8 * B ^ 3 := by
      calc ((g : ℝ) * (v1' : ℝ)) ^ 3 < (2 * B) ^ 3 :=
            pow_lt_pow_left₀ hgv1' (by positivity) (by norm_num)
        _ = 8 * B ^ 3 := by ring
    have ha_pos : 0 ≤ ((g : ℝ) * (v1' : ℝ)) ^ 3 := by positivity
    have hb_pos : 0 ≤ (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 := by positivity
    calc |((g : ℝ) * (v1' : ℝ)) ^ 3 - (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2|
        ≤ |((g : ℝ) * (v1' : ℝ)) ^ 3| + |(g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2| := abs_sub _ _
      _ = ((g : ℝ) * (v1' : ℝ)) ^ 3 + (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 := by
          rw [abs_of_nonneg ha_pos, abs_of_nonneg hb_pos]
      _ ≤ 24 * B ^ 3 := by linarith
  set a := s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1), p ^ s2.factorization p)
  have hdecomp := s2_good_decomp s2 (g * k * s1) hs2.1.1 (by
    have : 1 ≤ g * k * s1 := Nat.mul_pos (Nat.mul_pos hg.1 hk.1) hs1.1
    exact this)
  have ha_ge : 1 ≤ a := hdecomp.2.1
  have ha_le_s2 : a ≤ s2 := by
    calc a ≤ (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1), p ^ s2.factorization p) * a :=
          Nat.le_mul_of_pos_left a hdecomp.1
      _ = s2 := hdecomp.2.2.1
  have ha_le : (a : ℝ) ≤ 4 * B ^ (3 / 2 : ℝ) := by
    have hs2_lt : (s2 : ℝ) < Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))) :=
      Nat.lt_ceil.mp hs2.1.2
    have hgs1_ge : (1 : ℝ) ≤ (g : ℝ) * (s1 : ℝ) := by
      have : 1 ≤ g * s1 := Nat.mul_pos hg.1 hs1.1
      exact_mod_cast this
    have hdiv_le : 16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)) ≤ 16 * B ^ 3 :=
      div_le_self (by positivity) hgs1_ge
    calc (a : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast ha_le_s2
      _ ≤ Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))) := le_of_lt hs2_lt
      _ ≤ Real.sqrt (16 * B ^ 3) := Real.sqrt_le_sqrt hdiv_le
      _ = 4 * B ^ (3 / 2 : ℝ) := sqrt_sixteen_mul_cube B hBpos.le
  have htau3 : (tauK 3 M : ℝ) ≤ C1 ^ 2 * (24 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 20 : ℝ) := by
    have h1 : tauK 3 M ≤ tau M ^ 2 := by
      simpa using pow_omega_le_tau_pow.2.2.2.2.1 M 3 hM_ge (by norm_num)
    have h2 : (tauK 3 M : ℝ) ≤ (tau M : ℝ) ^ 2 := by exact_mod_cast h1
    have h3 : (tau M : ℝ) ≤ C1 * (M : ℝ) ^ (1 / 120 : ℝ) := htau M hM_ge
    have h4 : (tau M : ℝ) ^ 2 ≤ (C1 * (M : ℝ) ^ (1 / 120 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (C1 * (M : ℝ) ^ (1 / 120 : ℝ)) ^ 2 = C1 ^ 2 * (M : ℝ) ^ (1 / 60 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 120 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
      norm_num
    have h6 : (M : ℝ) ^ (1 / 60 : ℝ) ≤ (24 * B ^ 3) ^ (1 / 60 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
    have h7 : (24 * B ^ 3) ^ (1 / 60 : ℝ) = (24 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 20 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 3,
          ← Real.rpow_mul hBpos.le]
      norm_num
    calc (tauK 3 M : ℝ) ≤ (tau M : ℝ) ^ 2 := h2
      _ ≤ C1 ^ 2 * (M : ℝ) ^ (1 / 60 : ℝ) := by rw [← h5]; exact h4
      _ ≤ C1 ^ 2 * ((24 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 20 : ℝ)) := by
          gcongr
          rw [← h7]
          exact h6
      _ = C1 ^ 2 * (24 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 20 : ℝ) := by ring
  have h3om : (3 : ℝ) ^ smallOmega a ≤ C1 ^ 2 * (4 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 40 : ℝ) := by
    have h1 : 3 ^ smallOmega a ≤ tau a ^ 2 :=
      pow_omega_le_tau_pow.1 a 3 2 ha_ge (by norm_num) (by norm_num)
    have h2 : (3 : ℝ) ^ smallOmega a ≤ (tau a : ℝ) ^ 2 := by exact_mod_cast h1
    have h3 : (tau a : ℝ) ≤ C1 * (a : ℝ) ^ (1 / 120 : ℝ) := htau a ha_ge
    have h4 : (tau a : ℝ) ^ 2 ≤ (C1 * (a : ℝ) ^ (1 / 120 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (C1 * (a : ℝ) ^ (1 / 120 : ℝ)) ^ 2 = C1 ^ 2 * (a : ℝ) ^ (1 / 60 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (1 / 120 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
      norm_num
    have h6 : (a : ℝ) ^ (1 / 60 : ℝ) ≤ (4 * B ^ (3 / 2 : ℝ)) ^ (1 / 60 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ha_le (by norm_num)
    have h7 : (4 * B ^ (3 / 2 : ℝ)) ^ (1 / 60 : ℝ) =
        (4 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 40 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hBpos.le]
      norm_num
    calc (3 : ℝ) ^ smallOmega a ≤ (tau a : ℝ) ^ 2 := h2
      _ ≤ C1 ^ 2 * (a : ℝ) ^ (1 / 60 : ℝ) := by rw [← h5]; exact h4
      _ ≤ C1 ^ 2 * ((4 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 40 : ℝ)) := by
          gcongr
          rw [← h7]
          exact h6
      _ = C1 ^ 2 * (4 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 40 : ℝ) := by ring
  have hBpow : B ^ (1 / 20 : ℝ) * B ^ (1 / 40 : ℝ) ≤ B ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hBpos]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  calc 4 * (tauK 3 M : ℝ) * (3 : ℝ) ^ smallOmega a
      ≤ 4 * (C1 ^ 2 * (24 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 20 : ℝ)) *
          (C1 ^ 2 * (4 : ℝ) ^ (1 / 60 : ℝ) * B ^ (1 / 40 : ℝ)) := by
        gcongr
    _ = (4 * C1 ^ 4 * (4 : ℝ) ^ (1 / 60 : ℝ) * (24 : ℝ) ^ (1 / 60 : ℝ)) *
          (B ^ (1 / 20 : ℝ) * B ^ (1 / 40 : ℝ)) := by ring
    _ ≤ (4 * C1 ^ 4 * (4 : ℝ) ^ (1 / 60 : ℝ) * (24 : ℝ) ^ (1 / 60 : ℝ)) * B ^ (1 / 10 : ℝ) := by
        gcongr

private lemma const_sum_bound_aux (B : ℝ) (hB : 2 ≤ B) :
    ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
      ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
        ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
          ∑ s2 ∈ Finset.Ico 1
              (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
            ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
      ≤ (8 * 141 ^ 2 * Real.sqrt 2) * B ^ (31 / 10 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB2 : 4 ≤ B ^ 2 := by nlinarith
  have hB3 : 8 ≤ B ^ 3 := by nlinarith
  have h16B3_ge : 1 ≤ 16 * B ^ 3 := by linarith
  have h2B_ge : 1 ≤ 2 * B := by linarith
  have h2B_le : 2 * B ≤ 16 * B ^ 3 := by nlinarith
  have hstep1 :
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
      ≤ ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
          (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (2 * Real.sqrt (2 * B))) *
            ((1 : ℝ) / (g : ℝ)) := by
    apply Finset.sum_le_sum
    intro g hg
    rw [Finset.mem_Ico] at hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg.1
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg.1
    have hg_lt : (g : ℝ) < 2 * B := Nat.lt_ceil.mp hg.2
    have h2Bg_ge1 : 1 ≤ 2 * B / (g : ℝ) := (one_le_div hg_pos).mpr (le_of_lt hg_lt)
    have hinner_v1 :
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
        ≤ ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
            (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (1 / Real.sqrt (g : ℝ))) *
              ((v1' : ℝ) ^ (-(1 / 2 : ℝ))) := by
      apply Finset.sum_le_sum
      intro v1' hv1'
      rw [Finset.mem_Ico] at hv1'
      have hv1'_pos : (0 : ℝ) < (v1' : ℝ) := by exact_mod_cast hv1'.1
      have hinner_s1 :
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
          ≤ ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
              (4 * B ^ (5 / 2 : ℝ) * (1 / Real.sqrt (g : ℝ)) * (v1' : ℝ) ^ (-(1 / 2 : ℝ))) *
                ((1 : ℝ) / (s1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro s1 hs1
        rw [Finset.mem_Ico] at hs1
        have hs1_pos : (0 : ℝ) < (s1 : ℝ) := by exact_mod_cast hs1.1
        have hk_bound :
            ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
              ≤ B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact ico_one_ceil_card_le _ (by positivity)
        have hs2_bound :
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
            ≤ Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))) *
                (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))) := by
          calc ∑ s2 ∈ Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))), (1 : ℝ)
              ≤ ∑ s2 ∈ Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))) :=
                  Finset.sum_le_sum (fun _ _ => hk_bound)
            _ = ((Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).card : ℝ) *
                  (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))) *
                  (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))) := by
                  gcongr
                  exact ico_one_ceil_card_le _ (Real.sqrt_nonneg _)
        refine le_trans hs2_bound (le_of_eq ?_)
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hg_pos.le,
            Real.sqrt_mul hv1'_pos.le, sqrt_sixteen_mul_cube B hBpos.le]
        have hsqrt_v : (v1' : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (v1' : ℝ))⁻¹ := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hv1'_pos.le]
        have hB52 : B ^ (3 / 2 : ℝ) * B = B ^ (5 / 2 : ℝ) := by
          calc B ^ (3 / 2 : ℝ) * B = B ^ (3 / 2 : ℝ) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = B ^ ((3 / 2 : ℝ) + 1) := (Real.rpow_add hBpos _ _).symm
            _ = B ^ (5 / 2 : ℝ) := by norm_num
        have hsg : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
        have hsv : Real.sqrt (v1' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv1'_pos).ne'
        have hss : Real.sqrt (s1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs1_pos).ne'
        have halg : 4 * B ^ (3 / 2 : ℝ) / (Real.sqrt (g : ℝ) * Real.sqrt (s1 : ℝ)) *
            (B / (Real.sqrt (v1' : ℝ) * Real.sqrt (s1 : ℝ))) =
            4 * (B ^ (3 / 2 : ℝ) * B) * (1 / Real.sqrt (g : ℝ)) *
              (Real.sqrt (v1' : ℝ))⁻¹ * (1 / (Real.sqrt (s1 : ℝ) * Real.sqrt (s1 : ℝ))) := by
          field_simp [hsg, hsv, hss]
        rw [← hB52, hsqrt_v]
        simpa only [Real.mul_self_sqrt hs1_pos.le] using halg
      refine le_trans hinner_s1 ?_
      rw [← Finset.mul_sum]
      have hs1_sum :
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))), (1 : ℝ) / (s1 : ℝ)
            ≤ 141 * B ^ (1 / 20 : ℝ) := by
        calc ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))), (1 : ℝ) / (s1 : ℝ)
            ≤ ∑ s1 ∈ Finset.Icc 1 (Nat.floor (16 * B ^ 3)), (1 : ℝ) / (s1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (ico_one_ceil_subset_icc_floor_of_le (div_le_self (by positivity) hg_ge1))
                (fun _ _ _ => by positivity)
          _ ≤ 1 + Real.log (16 * B ^ 3) :=
              (harmonic_and_power_sum_bounds.1 (16 * B ^ 3) h16B3_ge).2
          _ ≤ 141 * B ^ (1 / 20 : ℝ) :=
              one_add_log_le_rpow B (16 * B ^ 3) hB h16B3_ge le_rfl
      calc (4 * B ^ (5 / 2 : ℝ) * (1 / Real.sqrt (g : ℝ)) * (v1' : ℝ) ^ (-(1 / 2 : ℝ))) *
              ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))), (1 : ℝ) / (s1 : ℝ)
          ≤ (4 * B ^ (5 / 2 : ℝ) * (1 / Real.sqrt (g : ℝ)) * (v1' : ℝ) ^ (-(1 / 2 : ℝ))) *
              (141 * B ^ (1 / 20 : ℝ)) := by gcongr
        _ = (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (1 / Real.sqrt (g : ℝ))) *
              (v1' : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    refine le_trans hinner_v1 ?_
    rw [← Finset.mul_sum]
    have hv1'_sum :
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))), (v1' : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 2 * Real.sqrt (2 * B / (g : ℝ)) := by
      calc ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))), (v1' : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ∑ v1' ∈ Finset.Icc 1 (Nat.floor (2 * B / (g : ℝ))), (v1' : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (ico_one_ceil_subset_icc_floor_of_le le_rfl)
              (fun _ _ _ => by positivity)
        _ ≤ 2 * Real.sqrt (2 * B / (g : ℝ)) :=
            harmonic_and_power_sum_bounds.2.1 (2 * B / (g : ℝ)) h2Bg_ge1
    calc (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (1 / Real.sqrt (g : ℝ))) *
            ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))), (v1' : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (1 / Real.sqrt (g : ℝ))) *
            (2 * Real.sqrt (2 * B / (g : ℝ))) := by gcongr
      _ = (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (2 * Real.sqrt (2 * B))) *
            ((1 : ℝ) / (g : ℝ)) := by
          rw [Real.sqrt_div (by positivity)]
          have hsg : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
          have halg : 4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (1 / Real.sqrt (g : ℝ)) *
              (2 * (Real.sqrt (2 * B) / Real.sqrt (g : ℝ))) =
              4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (2 * Real.sqrt (2 * B)) *
                (1 / (Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ))) := by
            field_simp [hsg]
          simpa only [Real.mul_self_sqrt hg_pos.le] using halg
  refine le_trans hstep1 ?_
  rw [← Finset.mul_sum]
  have hg_sum :
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)), (1 : ℝ) / (g : ℝ) ≤ 141 * B ^ (1 / 20 : ℝ) := by
    calc ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)), (1 : ℝ) / (g : ℝ)
        ≤ ∑ g ∈ Finset.Icc 1 (Nat.floor (2 * B)), (1 : ℝ) / (g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (ico_one_ceil_subset_icc_floor_of_le le_rfl)
            (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log (2 * B) := (harmonic_and_power_sum_bounds.1 (2 * B) h2B_ge).2
      _ ≤ 141 * B ^ (1 / 20 : ℝ) := one_add_log_le_rpow B (2 * B) hB h2B_ge h2B_le
  calc (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (2 * Real.sqrt (2 * B))) *
          ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)), (1 : ℝ) / (g : ℝ)
      ≤ (4 * B ^ (5 / 2 : ℝ) * (141 * B ^ (1 / 20 : ℝ)) * (2 * Real.sqrt (2 * B))) *
          (141 * B ^ (1 / 20 : ℝ)) := by gcongr
    _ = (8 * 141 ^ 2 * Real.sqrt 2) * B ^ (31 / 10 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow B]
        have hBexp : B ^ (5 / 2 : ℝ) * B ^ (1 / 20 : ℝ) * B ^ (1 / 2 : ℝ) * B ^ (1 / 20 : ℝ) =
            B ^ (31 / 10 : ℝ) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          norm_num
        rw [← hBexp]
        ring

private lemma s2_inv_good_sum_bound_aux (C2 : ℝ) (hC2 : 0 < C2)
    (htau : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C2 * (m : ℝ) ^ (1 / 400 : ℝ))
    (B : ℝ) (hB : 2 ≤ B) (g v1' s1 k : ℕ)
    (hg : g ∈ Finset.Ico 1 (Nat.ceil (2 * B)))
    (hv1' : v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))))
    (hs1 : s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))))
    (hk : k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))))) :
    ∑ s2 ∈ Finset.Ico 1 (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
      (1 : ℝ) / ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
        p ^ s2.factorization p) : ℕ) : ℝ)
      ≤ (C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ) * 141) * B ^ (1 / 4 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  rw [Finset.mem_Ico] at hg hv1' hs1 hk
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg.1
  have hv1'_pos : (0 : ℝ) < (v1' : ℝ) := by exact_mod_cast hv1'.1
  have hs1_pos : (0 : ℝ) < (s1 : ℝ) := by exact_mod_cast hs1.1
  have hgs1_ge1 : (1 : ℝ) ≤ (g : ℝ) * (s1 : ℝ) := by
    have : 1 ≤ g * s1 := Nat.mul_pos hg.1 hs1.1
    exact_mod_cast this
  set N := g * k * s1
  have hN_ge1 : 1 ≤ N := Nat.mul_pos (Nat.mul_pos hg.1 hk.1) hs1.1
  have hN_lt : (N : ℝ) ≤ 16 * B ^ 4 := by
    have hgs1_lt : (g : ℝ) * (s1 : ℝ) < 16 * B ^ 3 := by
      have h := Nat.lt_ceil.mp hs1.2
      rwa [lt_div_iff₀ hg_pos, mul_comm] at h
    have hk_lt : (k : ℝ) < B := by
      have h := Nat.lt_ceil.mp hk.2
      have hv1's1 : (1 : ℝ) ≤ (v1' : ℝ) * (s1 : ℝ) := by
        have : 1 ≤ v1' * s1 := Nat.mul_pos hv1'.1 hs1.1
        exact_mod_cast this
      have hsq : 1 ≤ Real.sqrt ((v1' : ℝ) * (s1 : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hv1's1
      exact lt_of_lt_of_le h (div_le_self hBpos.le hsq)
    have hNcast : (N : ℝ) = ((g : ℝ) * (s1 : ℝ)) * (k : ℝ) := by
      simp only [N]
      push_cast
      ring
    rw [hNcast]
    have : ((g : ℝ) * (s1 : ℝ)) * (k : ℝ) < (16 * B ^ 3) * B :=
      mul_lt_mul'' hgs1_lt hk_lt (by positivity) (by positivity)
    linarith
  set X := 4 * B ^ (3 / 2 : ℝ)
  have hX_ge1 : 1 ≤ X := by
    have hBr : 1 ≤ B ^ (3 / 2 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    linarith
  have hX_le : X ≤ 16 * B ^ 3 := by
    have hBr : 1 ≤ B ^ (3 / 2 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    have hsq : B ^ (3 / 2 : ℝ) * B ^ (3 / 2 : ℝ) = B ^ 3 := by
      rw [← Real.rpow_add hBpos]
      norm_num
    nlinarith
  set I := Finset.Ico 1 (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))
  set b : ℕ → ℕ := fun s2 =>
    ∏ p ∈ s2.primeFactors.filter (fun p => p ∣ N), p ^ s2.factorization p
  set φ : ℕ → ℕ × ℕ := fun s2 => (b s2, s2 / b s2)
  set S_bad := (Finset.Icc 1 (Nat.floor X)).filter
    (fun m => ∀ p ∈ m.primeFactors, p ∈ N.primeFactors)
  set S_good := Finset.Icc 1 (Nat.floor X)
  have hφ_inj : Set.InjOn φ ↑I := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, I, Finset.mem_Ico] at hx hy
    have hdx := s2_good_decomp x N hx.1 hN_ge1
    have hdy := s2_good_decomp y N hy.1 hN_ge1
    have hb_eq : b x = b y := congrArg Prod.fst hxy
    have ha_eq : x / b x = y / b y := congrArg Prod.snd hxy
    calc x = b x * (x / b x) := hdx.2.2.1.symm
      _ = b y * (y / b y) := by rw [ha_eq, hb_eq]
      _ = y := hdy.2.2.1
  have hφ_sub : I.image φ ⊆ S_bad ×ˢ S_good := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨s2, hs2_mem, rfl⟩ := hz
    have hs2_ico : s2 ∈ I := hs2_mem
    rw [Finset.mem_Ico] at hs2_ico
    have hd := s2_good_decomp s2 N hs2_ico.1 hN_ge1
    have hs2_le_floor : s2 ≤ Nat.floor X := by
      have h1 : (s2 : ℝ) < Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))) :=
        Nat.lt_ceil.mp hs2_ico.2
      have h2 : Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))) ≤ X := by
        calc Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))
            ≤ Real.sqrt (16 * B ^ 3) :=
              Real.sqrt_le_sqrt (div_le_self (by positivity) hgs1_ge1)
          _ = X := sqrt_sixteen_mul_cube B hBpos.le
      exact Nat.le_floor (le_trans (le_of_lt h1) h2)
    have hb_le : b s2 ≤ s2 := by
      calc b s2 ≤ b s2 * (s2 / b s2) := Nat.le_mul_of_pos_right (b s2) hd.2.1
        _ = s2 := hd.2.2.1
    have ha_le : s2 / b s2 ≤ s2 := by
      calc s2 / b s2 ≤ b s2 * (s2 / b s2) := Nat.le_mul_of_pos_left (s2 / b s2) hd.1
        _ = s2 := hd.2.2.1
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd.1, le_trans hb_le hs2_le_floor⟩, hd.2.2.2⟩
    · rw [Finset.mem_Icc]
      exact ⟨hd.2.1, le_trans ha_le hs2_le_floor⟩
  have hsum_factor :
      ∑ s2 ∈ I, (1 : ℝ) / ((s2 / b s2 : ℕ) : ℝ) ≤
        (S_bad.card : ℝ) * ∑ a ∈ S_good, (1 : ℝ) / (a : ℝ) := by
    calc ∑ s2 ∈ I, (1 : ℝ) / ((s2 / b s2 : ℕ) : ℝ)
        = ∑ z ∈ I.image φ, (1 : ℝ) / (z.2 : ℝ) :=
          (Finset.sum_image (f := fun z : ℕ × ℕ => (1 : ℝ) / (z.2 : ℝ)) hφ_inj).symm
      _ ≤ ∑ z ∈ S_bad ×ˢ S_good, (1 : ℝ) / (z.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => by positivity)
      _ = ∑ _b ∈ S_bad, ∑ a ∈ S_good, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_product S_bad S_good (fun z => (1 : ℝ) / (z.2 : ℝ))
      _ = (S_bad.card : ℝ) * ∑ a ∈ S_good, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_card :
      (S_bad.card : ℝ) ≤
        (C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ)) * B ^ (1 / 5 : ℝ) := by
    have hrankin := (rankin_smooth_count N.primeFactors
      (fun _ => Nat.prime_of_mem_primeFactors)).2.1 (1 / 10 : ℝ) (by norm_num) X hX_ge1
    have hprod_le :
        ∏ p ∈ N.primeFactors, (1 - (p : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹ ≤
          (16 : ℝ) ^ smallOmega N := by
      have key : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) →
          (∀ p ∈ s, f p ≤ 16) → ∏ p ∈ s, f p ≤ (16 : ℝ) ^ s.card := by
        intro s f
        induction s using Finset.induction_on with
        | empty =>
            intro _ _
            simp
        | insert a s ha ih =>
            intro h0 hle
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
            have hlea : f a ≤ 16 := hle a (Finset.mem_insert_self a s)
            have ihs : ∏ p ∈ s, f p ≤ (16 : ℝ) ^ s.card :=
              ih (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
                (fun p hp => hle p (Finset.mem_insert_of_mem hp))
            calc f a * ∏ p ∈ s, f p ≤ f a * 16 ^ s.card := mul_le_mul_of_nonneg_left ihs h0a
              _ ≤ 16 * 16 ^ s.card := mul_le_mul_of_nonneg_right hlea (by positivity)
              _ = 16 ^ (s.card + 1) := by rw [pow_succ]; ring
      calc ∏ p ∈ N.primeFactors, (1 - (p : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹
          ≤ (16 : ℝ) ^ N.primeFactors.card :=
            key N.primeFactors (fun p => (1 - (p : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹)
              (fun p hp => (inv_one_sub_prime_rpow_le_16 p
                (Nat.prime_of_mem_primeFactors hp).two_le).1)
              (fun p hp => (inv_one_sub_prime_rpow_le_16 p
                (Nat.prime_of_mem_primeFactors hp).two_le).2)
        _ = (16 : ℝ) ^ smallOmega N := by
            rw [smallOmega]
    have h16om : (16 : ℝ) ^ smallOmega N ≤
        C2 ^ 4 * (16 : ℝ) ^ (1 / 100 : ℝ) * B ^ (1 / 25 : ℝ) := by
      have h1 : 16 ^ smallOmega N ≤ tau N ^ 4 :=
        pow_omega_le_tau_pow.1 N 16 4 hN_ge1 (by norm_num) (by norm_num)
      have h2 : (16 : ℝ) ^ smallOmega N ≤ (tau N : ℝ) ^ 4 := by exact_mod_cast h1
      have h3 : (tau N : ℝ) ≤ C2 * (N : ℝ) ^ (1 / 400 : ℝ) := htau N hN_ge1
      have h4 : (tau N : ℝ) ^ 4 ≤ (C2 * (N : ℝ) ^ (1 / 400 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h3 4
      have h5 : (C2 * (N : ℝ) ^ (1 / 400 : ℝ)) ^ 4 = C2 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 400 : ℝ)) 4,
            ← Real.rpow_mul (by positivity)]
        norm_num
      have h6 : (N : ℝ) ^ (1 / 100 : ℝ) ≤ (16 * B ^ 4) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hN_lt (by norm_num)
      have h7 : (16 * B ^ 4) ^ (1 / 100 : ℝ) = (16 : ℝ) ^ (1 / 100 : ℝ) * B ^ (1 / 25 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast B 4,
            ← Real.rpow_mul hBpos.le]
        norm_num
      calc (16 : ℝ) ^ smallOmega N ≤ (tau N : ℝ) ^ 4 := h2
        _ ≤ C2 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) := by rw [← h5]; exact h4
        _ ≤ C2 ^ 4 * ((16 : ℝ) ^ (1 / 100 : ℝ) * B ^ (1 / 25 : ℝ)) := by
            gcongr
            rw [← h7]
            exact h6
        _ = C2 ^ 4 * (16 : ℝ) ^ (1 / 100 : ℝ) * B ^ (1 / 25 : ℝ) := by ring
    have hX10 : X ^ (1 / 10 : ℝ) = (4 : ℝ) ^ (1 / 10 : ℝ) * B ^ (3 / 20 : ℝ) := by
      simp only [X]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hBpos.le]
      norm_num
    have hBexp : B ^ (3 / 20 : ℝ) * B ^ (1 / 25 : ℝ) ≤ B ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hBpos]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    calc (S_bad.card : ℝ)
        ≤ X ^ (1 / 10 : ℝ) * ∏ p ∈ N.primeFactors, (1 - (p : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹ := hrankin
      _ ≤ X ^ (1 / 10 : ℝ) * (C2 ^ 4 * (16 : ℝ) ^ (1 / 100 : ℝ) * B ^ (1 / 25 : ℝ)) := by
          gcongr
          exact le_trans hprod_le h16om
      _ = (C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ)) *
            (B ^ (3 / 20 : ℝ) * B ^ (1 / 25 : ℝ)) := by
          rw [hX10]
          ring
      _ ≤ (C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ)) * B ^ (1 / 5 : ℝ) := by
          gcongr
  have hgood_sum : ∑ a ∈ S_good, (1 : ℝ) / (a : ℝ) ≤ 141 * B ^ (1 / 20 : ℝ) := by
    calc ∑ a ∈ S_good, (1 : ℝ) / (a : ℝ)
        ≤ 1 + Real.log X := (harmonic_and_power_sum_bounds.1 X hX_ge1).2
      _ ≤ 141 * B ^ (1 / 20 : ℝ) := one_add_log_le_rpow B X hB hX_ge1 hX_le
  calc ∑ s2 ∈ I, (1 : ℝ) / ((s2 / b s2 : ℕ) : ℝ)
      ≤ (S_bad.card : ℝ) * ∑ a ∈ S_good, (1 : ℝ) / (a : ℝ) := hsum_factor
    _ ≤ ((C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ)) * B ^ (1 / 5 : ℝ)) *
          (141 * B ^ (1 / 20 : ℝ)) := by
        gcongr
    _ = (C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ) * 141) *
          B ^ (1 / 4 : ℝ) := by
        have hB14 : B ^ (1 / 5 : ℝ) * B ^ (1 / 20 : ℝ) = B ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hBpos]
          norm_num
        rw [← hB14]
        ring

private lemma main_sum_bound_aux (C2 : ℝ) (hC2 : 0 < C2)
    (htau : ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C2 * (m : ℝ) ^ (1 / 400 : ℝ))
    (B : ℝ) (hB : 2 ≤ B) :
    ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
      ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
        ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
          ∑ s2 ∈ Finset.Ico 1
              (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
            ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
              (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                  p ^ s2.factorization p) : ℕ) : ℝ))
      ≤ (4 * 141 ^ 2 *
          (C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ) * 141)) *
            B ^ (27 / 20 : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hB2 : 4 ≤ B ^ 2 := by nlinarith
  have hB3 : 8 ≤ B ^ 3 := by nlinarith
  have h16B3_ge : 1 ≤ 16 * B ^ 3 := by linarith
  have h2B_ge : 1 ≤ 2 * B := by linarith
  have h2B_le : 2 * B ≤ 16 * B ^ 3 := by nlinarith
  set C_in := C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ) * 141
  have hC_in_pos : 0 < C_in := by positivity
  have hstep1 :
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                  ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                    p ^ s2.factorization p) : ℕ) : ℝ))
      ≤ ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
          (2 * C_in * B ^ (1 / 4 : ℝ)) * (141 * B ^ (1 / 20 : ℝ)) * (141 * B ^ (1 / 20 : ℝ)) := by
    apply Finset.sum_le_sum
    intro g hg
    have hg_ico := hg
    rw [Finset.mem_Ico] at hg_ico
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ico.1
    have hv1'_step :
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                  ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                    p ^ s2.factorization p) : ℕ) : ℝ))
        ≤ ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
            ((2 * C_in * B ^ (1 / 4 : ℝ)) * (141 * B ^ (1 / 20 : ℝ))) *
              ((1 : ℝ) / (v1' : ℝ)) := by
      apply Finset.sum_le_sum
      intro v1' hv1'
      have hs1_step :
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                  ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                    p ^ s2.factorization p) : ℕ) : ℝ))
          ≤ ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
              ((2 * C_in * B ^ (1 / 4 : ℝ)) * ((1 : ℝ) / (v1' : ℝ))) *
                ((1 : ℝ) / (s1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro s1 hs1
        rw [Finset.sum_comm]
        have hk_step :
            ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
              ∑ s2 ∈ Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                  ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                    p ^ s2.factorization p) : ℕ) : ℝ))
            ≤ ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (C_in * B ^ (1 / 4 : ℝ) * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) *
                  ((1 : ℝ) / (k : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hrew :
              ∑ s2 ∈ Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                  ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                    p ^ s2.factorization p) : ℕ) : ℝ))
              = ((1 : ℝ) / (k : ℝ) ^ 2 * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) *
                  ∑ s2 ∈ Finset.Ico 1
                      (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                    (1 : ℝ) / ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                      p ^ s2.factorization p) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s2 _
            simp only [div_eq_mul_inv, one_mul, mul_inv, mul_assoc]
          rw [hrew]
          have hs2_bd := s2_inv_good_sum_bound_aux C2 hC2 htau B hB g v1' s1 k hg hv1' hs1 hk
          calc ((1 : ℝ) / (k : ℝ) ^ 2 * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) *
                ∑ s2 ∈ Finset.Ico 1
                    (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                  (1 : ℝ) / ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                    p ^ s2.factorization p) : ℕ) : ℝ)
              ≤ ((1 : ℝ) / (k : ℝ) ^ 2 * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) *
                  (C_in * B ^ (1 / 4 : ℝ)) := by gcongr
            _ = (C_in * B ^ (1 / 4 : ℝ) * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) *
                  ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
        refine le_trans hk_step ?_
        rw [← Finset.mul_sum]
        calc (C_in * B ^ (1 / 4 : ℝ) * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) *
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (1 : ℝ) / (k : ℝ) ^ 2
            ≤ (C_in * B ^ (1 / 4 : ℝ) * ((1 : ℝ) / (v1' : ℝ)) * ((1 : ℝ) / (s1 : ℝ))) * 2 := by
              gcongr
              exact sum_inv_sq_ico_le_two _
          _ = ((2 * C_in * B ^ (1 / 4 : ℝ)) * ((1 : ℝ) / (v1' : ℝ))) *
                ((1 : ℝ) / (s1 : ℝ)) := by ring
      refine le_trans hs1_step ?_
      rw [← Finset.mul_sum]
      have hs1_sum :
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))), (1 : ℝ) / (s1 : ℝ)
            ≤ 141 * B ^ (1 / 20 : ℝ) := by
        calc ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))), (1 : ℝ) / (s1 : ℝ)
            ≤ ∑ s1 ∈ Finset.Icc 1 (Nat.floor (16 * B ^ 3)), (1 : ℝ) / (s1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (ico_one_ceil_subset_icc_floor_of_le (div_le_self (by positivity) hg_ge1))
                (fun _ _ _ => by positivity)
          _ ≤ 1 + Real.log (16 * B ^ 3) :=
              (harmonic_and_power_sum_bounds.1 (16 * B ^ 3) h16B3_ge).2
          _ ≤ 141 * B ^ (1 / 20 : ℝ) :=
              one_add_log_le_rpow B (16 * B ^ 3) hB h16B3_ge le_rfl
      calc ((2 * C_in * B ^ (1 / 4 : ℝ)) * ((1 : ℝ) / (v1' : ℝ))) *
            ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))), (1 : ℝ) / (s1 : ℝ)
          ≤ ((2 * C_in * B ^ (1 / 4 : ℝ)) * ((1 : ℝ) / (v1' : ℝ))) *
              (141 * B ^ (1 / 20 : ℝ)) := by gcongr
        _ = ((2 * C_in * B ^ (1 / 4 : ℝ)) * (141 * B ^ (1 / 20 : ℝ))) *
              ((1 : ℝ) / (v1' : ℝ)) := by ring
    refine le_trans hv1'_step ?_
    rw [← Finset.mul_sum]
    have hv1'_sum :
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))), (1 : ℝ) / (v1' : ℝ)
          ≤ 141 * B ^ (1 / 20 : ℝ) := by
      calc ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))), (1 : ℝ) / (v1' : ℝ)
          ≤ ∑ v1' ∈ Finset.Icc 1 (Nat.floor (2 * B)), (1 : ℝ) / (v1' : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (ico_one_ceil_subset_icc_floor_of_le (div_le_self (by positivity) hg_ge1))
              (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (2 * B) := (harmonic_and_power_sum_bounds.1 (2 * B) h2B_ge).2
        _ ≤ 141 * B ^ (1 / 20 : ℝ) := one_add_log_le_rpow B (2 * B) hB h2B_ge h2B_le
    gcongr
  refine le_trans hstep1 ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.Ico 1 (Nat.ceil (2 * B))).card : ℝ) *
        ((2 * C_in * B ^ (1 / 4 : ℝ)) * (141 * B ^ (1 / 20 : ℝ)) * (141 * B ^ (1 / 20 : ℝ)))
      ≤ (2 * B) *
        ((2 * C_in * B ^ (1 / 4 : ℝ)) * (141 * B ^ (1 / 20 : ℝ)) * (141 * B ^ (1 / 20 : ℝ))) := by
        gcongr
        exact ico_one_ceil_card_le (2 * B) (by positivity)
    _ = (4 * 141 ^ 2 * C_in) * B ^ (27 / 20 : ℝ) := by
        have hBexp : B * B ^ (1 / 4 : ℝ) * B ^ (1 / 20 : ℝ) * B ^ (1 / 20 : ℝ) =
            B ^ (27 / 20 : ℝ) := by
          have h1 : B * B ^ (1 / 4 : ℝ) = B ^ (5 / 4 : ℝ) := by
            calc B * B ^ (1 / 4 : ℝ) = B ^ (1 : ℝ) * B ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
              _ = B ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hBpos _ _).symm
              _ = B ^ (5 / 4 : ℝ) := by norm_num
          rw [h1, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          norm_num
        rw [← hBexp]
        ring

theorem n_zero_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ (Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).filter
                (fun s2 => g ^ 2 * v1' ^ 3 ≠ s1 * s2 ^ 2),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                4 * (tauK 3 ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 -
                      (s1 : ℤ) * (s2 : ℤ) ^ 2)).natAbs : ℝ) *
                  (3 : ℝ) ^ smallOmega
                    (s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                      p ^ s2.factorization p)) *
                  (2 + 50 * B ^ 2 /
                    ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                      ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                        p ^ s2.factorization p) : ℕ) : ℝ)))
        ≤ C * B ^ (7 / 2 : ℝ) := by
  obtain ⟨C1, hC1_pos, htau1⟩ := tau_le_const_mul_rpow (1 / 120 : ℝ) (by norm_num)
  obtain ⟨C2, hC2_pos, htau2⟩ := tau_le_const_mul_rpow (1 / 400 : ℝ) (by norm_num)
  set C_fac := 4 * C1 ^ 4 * (4 : ℝ) ^ (1 / 60 : ℝ) * (24 : ℝ) ^ (1 / 60 : ℝ)
  set C_const := 8 * 141 ^ 2 * Real.sqrt 2
  set C_in := C2 ^ 4 * (4 : ℝ) ^ (1 / 10 : ℝ) * (16 : ℝ) ^ (1 / 100 : ℝ) * 141
  set C_main := 4 * 141 ^ 2 * C_in
  refine ⟨C_fac * (2 * C_const + 50 * C_main), by positivity, ?_⟩
  intro B hB
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hC_fac_pos : 0 < C_fac := by positivity
  have hstep_fac :
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ (Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).filter
                (fun s2 => g ^ 2 * v1' ^ 3 ≠ s1 * s2 ^ 2),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                4 * (tauK 3 ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 -
                      (s1 : ℤ) * (s2 : ℤ) ^ 2)).natAbs : ℝ) *
                  (3 : ℝ) ^ smallOmega
                    (s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                      p ^ s2.factorization p)) *
                  (2 + 50 * B ^ 2 /
                    ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                      ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                        p ^ s2.factorization p) : ℕ) : ℝ)))
      ≤ ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
          ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
            ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
              ∑ s2 ∈ (Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).filter
                  (fun s2 => g ^ 2 * v1' ^ 3 ≠ s1 * s2 ^ 2),
                ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                  (C_fac * B ^ (1 / 10 : ℝ)) *
                    (2 + 50 * B ^ 2 /
                      ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                        ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                          p ^ s2.factorization p) : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum; intro g hg
    apply Finset.sum_le_sum; intro v1' hv1'
    apply Finset.sum_le_sum; intro s1 hs1
    apply Finset.sum_le_sum; intro s2 hs2
    apply Finset.sum_le_sum; intro k hk
    exact mul_le_mul_of_nonneg_right
      (factor_bound_aux C1 hC1_pos htau1 B hB g v1' s1 s2 k hg hv1' hs1 hs2 hk) (by positivity)
  refine le_trans hstep_fac ?_
  have hdrop :
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ (Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).filter
                (fun s2 => g ^ 2 * v1' ^ 3 ≠ s1 * s2 ^ 2),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (C_fac * B ^ (1 / 10 : ℝ)) *
                  (2 + 50 * B ^ 2 /
                    ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                      ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                        p ^ s2.factorization p) : ℕ) : ℝ)))
      ≤ ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
          ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
            ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
              ∑ s2 ∈ Finset.Ico 1
                  (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                  (C_fac * B ^ (1 / 10 : ℝ)) *
                    (2 + 50 * B ^ 2 /
                      ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                        ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                          p ^ s2.factorization p) : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum; intro g _
    apply Finset.sum_le_sum; intro v1' _
    apply Finset.sum_le_sum; intro s1 _
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro s2 _ _
    apply Finset.sum_nonneg
    intro k _
    positivity
  refine le_trans hdrop ?_
  have hsplit :
      ∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
        ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
          ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
            ∑ s2 ∈ Finset.Ico 1
                (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
              ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                (C_fac * B ^ (1 / 10 : ℝ)) *
                  (2 + 50 * B ^ 2 /
                    ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                      ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                        p ^ s2.factorization p) : ℕ) : ℝ)))
      = (C_fac * B ^ (1 / 10 : ℝ)) *
          (2 * (∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
              ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
                ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
                  ∑ s2 ∈ Finset.Ico 1
                      (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                    ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                      (1 : ℝ)) +
           50 * B ^ 2 * (∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
              ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
                ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
                  ∑ s2 ∈ Finset.Ico 1
                      (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                    ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                      (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                        ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                          p ^ s2.factorization p) : ℕ) : ℝ)))) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    congr 1
    · congr 1
      simp only [Finset.mul_sum, mul_one]
    · congr 1
      simp only [Finset.mul_sum, mul_one_div]
  rw [hsplit]
  have hconst := const_sum_bound_aux B hB
  have hmain := main_sum_bound_aux C2 hC2_pos htau2 B hB
  have hBpow1 : B ^ (1 / 10 : ℝ) * B ^ (31 / 10 : ℝ) ≤ B ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_add hBpos]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hBpow2 : B ^ (1 / 10 : ℝ) * (B ^ 2 * B ^ (27 / 20 : ℝ)) ≤ B ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  calc (C_fac * B ^ (1 / 10 : ℝ)) *
        (2 * (∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
            ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
              ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
                ∑ s2 ∈ Finset.Ico 1
                    (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                  ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                    (1 : ℝ)) +
         50 * B ^ 2 * (∑ g ∈ Finset.Ico 1 (Nat.ceil (2 * B)),
            ∑ v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ))),
              ∑ s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ))),
                ∑ s2 ∈ Finset.Ico 1
                    (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ))))),
                  ∑ k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))),
                    (1 : ℝ) / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                      ((s2 / (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
                        p ^ s2.factorization p) : ℕ) : ℝ))))
      ≤ (C_fac * B ^ (1 / 10 : ℝ)) *
          (2 * (C_const * B ^ (31 / 10 : ℝ)) + 50 * B ^ 2 * (C_main * B ^ (27 / 20 : ℝ))) := by
        gcongr
    _ = C_fac * (2 * C_const) * (B ^ (1 / 10 : ℝ) * B ^ (31 / 10 : ℝ)) +
        C_fac * (50 * C_main) * (B ^ (1 / 10 : ℝ) * (B ^ 2 * B ^ (27 / 20 : ℝ))) := by ring
    _ ≤ C_fac * (2 * C_const) * B ^ (7 / 2 : ℝ) +
        C_fac * (50 * C_main) * B ^ (7 / 2 : ℝ) := by gcongr
    _ = C_fac * (2 * C_const + 50 * C_main) * B ^ (7 / 2 : ℝ) := by ring

end Cl3SecondMoment
end
