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
import Formal.Cl3DhN2Lattice.D_mobius_R

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma prime_not_dvd_prod {p : ℕ} {T : Finset ℕ}
    (hp : Nat.Prime p) (hT : ∀ r ∈ T, Nat.Prime r) (hpT : p ∉ T) :
    ¬ p ∣ T.prod id := by
  revert hT hpT
  refine Finset.induction_on T ?_ ?_
  · intro _ _
    rw [Finset.prod_empty]
    exact hp.not_dvd_one
  · intro r S hrS ih h_all hp_not_mem h_dvd
    rw [Finset.prod_insert hrS, id_eq] at h_dvd
    have hr : Nat.Prime r := h_all r (Finset.mem_insert_self r S)
    have hS : ∀ x ∈ S, Nat.Prime x := fun x hx => h_all x (Finset.mem_insert_of_mem hx)
    have hp_ne_r : p ≠ r := fun h => hp_not_mem (h ▸ Finset.mem_insert_self r S)
    have hpS : p ∉ S := fun h => hp_not_mem (Finset.mem_insert_of_mem h)
    rcases hp.dvd_mul.mp h_dvd with hpr | hp_prod
    · rcases (Nat.dvd_prime hr).mp hpr with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp_ne_r rfl
    · exact ih hS hpS hp_prod

private lemma squarefree_mul_prime_of_not_dvd {q d : ℕ}
    (hq : Nat.Prime q) (hqd : ¬ q ∣ d) (hd : Squarefree d) :
    Squarefree (q * d) := by
  intro x hx
  by_cases hx1 : x = 1
  · rw [hx1]
    exact isUnit_one
  · exfalso
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
    have hpp : p * p ∣ q * d := dvd_trans (mul_dvd_mul hpx hpx) hx
    by_cases hpq : p ∣ q
    · rcases (Nat.dvd_prime hq).mp hpq with rfl | rfl
      · exact hp.ne_one rfl
      · exact hqd (Nat.dvd_of_mul_dvd_mul_left hp.pos hpp)
    · have hcop : Nat.Coprime (p * p) q :=
        (hp.coprime_iff_not_dvd.mpr hpq).mul_left (hp.coprime_iff_not_dvd.mpr hpq)
      obtain ⟨u, hu⟩ := hd p (hcop.dvd_of_dvd_mul_left hpp)
      exact hp.not_dvd_one ⟨u.inv, by rw [← hu]; exact u.val_inv.symm⟩

private lemma prod_prime_set_props {D s : ℕ} (T : Finset ℕ)
    (hT : ∀ q ∈ T, Nat.Prime q ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D) :
    1 ≤ T.prod id ∧ Squarefree (T.prod id) ∧
      Nat.Coprime (T.prod id) (2 * s) ∧ (T.prod id) ^ 2 ∣ D := by
  revert hT
  refine Finset.induction_on T ?_ ?_
  · intro _
    rw [Finset.prod_empty]
    exact ⟨le_rfl, squarefree_one, Nat.coprime_one_left _, by simp⟩
  · intro q S hqS ih h_all
    rw [Finset.prod_insert hqS, id_eq]
    obtain ⟨hq_prime, hq_ndvd, hq_sq⟩ := h_all q (Finset.mem_insert_self q S)
    have hS_all : ∀ r ∈ S, Nat.Prime r ∧ ¬ r ∣ 2 * s ∧ r ^ 2 ∣ D :=
      fun r hr => h_all r (Finset.mem_insert_of_mem hr)
    obtain ⟨hS_pos, hS_sqf, hS_cop, hS_sq⟩ := ih hS_all
    have hq_not_dvd_S : ¬ q ∣ S.prod id :=
      prime_not_dvd_prod hq_prime (fun r hr => (hS_all r hr).1) hqS
    have hqS_cop : Nat.Coprime q (S.prod id) :=
      hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_S
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.mul_pos hq_prime.pos hS_pos
    · exact squarefree_mul_prime_of_not_dvd hq_prime hq_not_dvd_S hS_sqf
    · exact Nat.Coprime.mul_left (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd) hS_cop
    · rw [mul_pow]
      exact (hqS_cop.pow 2 2).mul_dvd_of_dvd_of_dvd hq_sq hS_sq

private lemma dvd_of_squarefree_of_prime_dvd {m : ℕ} :
    ∀ d : ℕ, Squarefree d → (∀ q : ℕ, Nat.Prime q → q ∣ d → q ∣ m) → d ∣ m := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih hsq hp_dvd
  by_cases hd1 : d = 1
  · rw [hd1]
    exact one_dvd m
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    rcases hpd with ⟨k, rfl⟩
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hsq
      obtain ⟨u, hu⟩ := hsq 0 ⟨0, rfl⟩
      have h1 : (u : ℕ) * u.inv = 1 := u.val_inv
      rw [hu, zero_mul] at h1
      exact zero_ne_one h1
    have hsq_k : Squarefree k := fun x hx =>
      hsq x (dvd_trans hx (dvd_mul_left k p))
    have hp_ndvd_k : ¬ p ∣ k := by
      rintro ⟨j, rfl⟩
      obtain ⟨u, hu⟩ := hsq p ⟨j, by ring⟩
      exact hp.not_dvd_one ⟨u.inv, by rw [← hu]; exact u.val_inv.symm⟩
    have hk_lt : k < p * k := by
      have hp2 : 2 ≤ p := hp.two_le
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne_zero
      nlinarith
    have hk_dvd_m : k ∣ m :=
      ih k hk_lt hsq_k (fun q hq hqk => hp_dvd q hq (dvd_trans hqk (dvd_mul_left k p)))
    have hp_dvd_m : p ∣ m := hp_dvd p hp (dvd_mul_right p k)
    exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_k).mul_dvd_of_dvd_of_dvd hp_dvd_m hk_dvd_m

private lemma exists_mid_subset_prod {D₁ : ℝ} (hD₁ : 1 ≤ D₁) (P : Finset ℕ)
    (hP_le : ∀ q ∈ P, (q : ℝ) ≤ D₁) :
    ∀ T : Finset ℕ, T ⊆ P → D₁ < ((T.prod id : ℕ) : ℝ) →
      ∃ T₀ : Finset ℕ, T₀ ⊆ P ∧
        D₁ < ((T₀.prod id : ℕ) : ℝ) ∧ ((T₀.prod id : ℕ) : ℝ) ≤ D₁ ^ 2 := by
  intro T
  refine Finset.induction_on T ?_ ?_
  · intro _ hgt
    rw [Finset.prod_empty, Nat.cast_one] at hgt
    linarith
  · intro q S hqS ih hsub hgt
    by_cases hS : D₁ < ((S.prod id : ℕ) : ℝ)
    · exact ih (Finset.Subset.trans (Finset.subset_insert q S) hsub) hS
    · refine ⟨insert q S, hsub, hgt, ?_⟩
      rw [Finset.prod_insert hqS, id_eq, Nat.cast_mul]
      have hq_le : (q : ℝ) ≤ D₁ := hP_le q (hsub (Finset.mem_insert_self q S))
      have hS_le : ((S.prod id : ℕ) : ℝ) ≤ D₁ := not_lt.mp hS
      have hS_nonneg : (0 : ℝ) ≤ ((S.prod id : ℕ) : ℝ) := Nat.cast_nonneg _
      calc (q : ℝ) * ((S.prod id : ℕ) : ℝ)
          ≤ D₁ * D₁ := mul_le_mul hq_le hS_le hS_nonneg (by linarith)
        _ = D₁ ^ 2 := (sq D₁).symm

theorem mobius_truncation_identity (D s : ℕ) (D₁ : ℝ)
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hD₁ : 1 ≤ D₁) :
    ((if sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 then (1 : ℤ) else 0) -
        ((Finset.Icc 1 (Nat.floor D₁)).filter
          (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D)).sum
          (fun d : ℕ => ArithmeticFunction.moebius d) =
      ((Nat.divisors (sqFactorBelow D s D₁)).filter (fun d : ℕ => D₁ < (d : ℝ))).sum
          (fun d : ℕ => ArithmeticFunction.moebius d) -
        (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℤ) else 0)) ∧
    |((Nat.divisors (sqFactorBelow D s D₁)).filter (fun d : ℕ => D₁ < (d : ℝ))).sum
        (fun d : ℕ => ArithmeticFunction.moebius d)| ≤
      ((Nat.divisors D).card : ℤ) *
        ((Finset.Ioc (Nat.floor D₁) (Nat.floor (D₁ ^ 2))).filter
          (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D)).sum
          (fun d : ℕ => (ArithmeticFunction.moebius d) ^ 2) := by
  let _ := hs
  let Pminus : Finset ℕ :=
    D.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ D₁ ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D)
  let Pplus : Finset ℕ :=
    D.primeFactors.filter (fun p : ℕ => D₁ < (p : ℝ) ∧ ¬ p ∣ 2 * s ∧ p ^ 2 ∣ D)
  have hPminus_props : ∀ q ∈ Pminus, Nat.Prime q ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D := by
    intro q hq
    obtain ⟨hq_pf, _, hq_ndvd, hq_sq⟩ := Finset.mem_filter.mp hq
    exact ⟨(Nat.mem_primeFactors.mp hq_pf).1, hq_ndvd, hq_sq⟩
  have hPplus_props : ∀ p ∈ Pplus, Nat.Prime p ∧ ¬ p ∣ 2 * s ∧ p ^ 2 ∣ D := by
    intro p hp
    obtain ⟨hp_pf, _, hp_ndvd, hp_sq⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hp_pf).1, hp_ndvd, hp_sq⟩
  obtain ⟨hRminus_pos, _, hRminus_cop, hRminus_sq_dvd⟩ :
      1 ≤ sqFactorBelow D s D₁ ∧ Squarefree (sqFactorBelow D s D₁) ∧
        Nat.Coprime (sqFactorBelow D s D₁) (2 * s) ∧ (sqFactorBelow D s D₁) ^ 2 ∣ D :=
    prod_prime_set_props Pminus hPminus_props
  have hRplus_pos : 1 ≤ sqFactorAbove D s D₁ :=
    (prod_prime_set_props Pplus hPplus_props).1
  have hRminus_dvd_D : sqFactorBelow D s D₁ ∣ D :=
    dvd_trans (dvd_pow_self (sqFactorBelow D s D₁) (by decide : 2 ≠ 0)) hRminus_sq_dvd
  let S_trunc : Finset ℕ :=
    (Finset.Icc 1 (Nat.floor D₁)).filter (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D)
  let S_div_le : Finset ℕ :=
    (Nat.divisors (sqFactorBelow D s D₁)).filter (fun d : ℕ => (d : ℝ) ≤ D₁)
  let S_div_gt : Finset ℕ :=
    (Nat.divisors (sqFactorBelow D s D₁)).filter (fun d : ℕ => D₁ < (d : ℝ))
  refine ⟨?_, ?_⟩
  · have h_sub : S_div_le ⊆ S_trunc := by
      intro d hd
      obtain ⟨hd_div, hd_le⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_div
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hRminus_pos
      have hd_floor : d ≤ Nat.floor D₁ := Nat.le_floor hd_le
      have hd_cop : Nat.gcd d (2 * s) = 1 := hRminus_cop.coprime_dvd_left hd_dvd
      have hd_sq : d ^ 2 ∣ D := dvd_trans (pow_dvd_pow_of_dvd hd_dvd 2) hRminus_sq_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_floor⟩, hd_cop, hd_sq⟩
    have h_zero_off :
        ∀ d ∈ S_trunc, d ∉ S_div_le → ArithmeticFunction.moebius d = 0 := by
      intro d hd hd_not_mem
      by_cases hsq : Squarefree d
      · exfalso
        apply hd_not_mem
        obtain ⟨hd_Icc, hd_cop, hd_sq_dvd⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd_pos, hd_le_floor⟩ := Finset.mem_Icc.mp hd_Icc
        have hd_le_real : (d : ℝ) ≤ D₁ :=
          le_trans (Nat.cast_le.mpr hd_le_floor) (Nat.floor_le (by linarith))
        have hd_dvd_R : d ∣ sqFactorBelow D s D₁ := by
          refine dvd_of_squarefree_of_prime_dvd d hsq ?_
          intro q hq_prime hqd
          have hq_le_d : q ≤ d := Nat.le_of_dvd hd_pos hqd
          have hq_le_D₁ : (q : ℝ) ≤ D₁ := le_trans (Nat.cast_le.mpr hq_le_d) hd_le_real
          have hq_ndvd : ¬ q ∣ 2 * s := by
            intro hq2s
            have hq_gcd : q ∣ Nat.gcd d (2 * s) := Nat.dvd_gcd hqd hq2s
            rw [hd_cop] at hq_gcd
            exact hq_prime.not_dvd_one hq_gcd
          have hq_sq_D : q ^ 2 ∣ D := dvd_trans (pow_dvd_pow_of_dvd hqd 2) hd_sq_dvd
          have hq_dvd_D : q ∣ D :=
            dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq_sq_D
          have hq_mem_P : q ∈ Pminus :=
            Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_D, by omega⟩,
                hq_le_D₁, hq_ndvd, hq_sq_D⟩
          exact Finset.dvd_prod_of_mem id hq_mem_P
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hd_dvd_R, by omega⟩, hd_le_real⟩
      · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    have h_eq_sums :
        S_div_le.sum (fun d : ℕ => ArithmeticFunction.moebius d) =
          S_trunc.sum (fun d : ℕ => ArithmeticFunction.moebius d) :=
      Finset.sum_subset h_sub h_zero_off
    have h_split :
        S_div_le.sum (fun d : ℕ => ArithmeticFunction.moebius d) +
          S_div_gt.sum (fun d : ℕ => ArithmeticFunction.moebius d) =
          if sqFactorBelow D s D₁ = 1 then 1 else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      have h_pointwise :
          ∀ d ∈ Nat.divisors (sqFactorBelow D s D₁),
            (if (d : ℝ) ≤ D₁ then ArithmeticFunction.moebius d else 0) +
              (if D₁ < (d : ℝ) then ArithmeticFunction.moebius d else 0) =
              ArithmeticFunction.moebius d := by
        intro d _
        by_cases h : (d : ℝ) ≤ D₁
        · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
        · rw [if_neg h, if_pos (not_le.mp h), zero_add]
      rw [Finset.sum_congr rfl h_pointwise]
      have h_mul := congr_arg (fun f : ArithmeticFunction ℤ => f (sqFactorBelow D s D₁))
        ArithmeticFunction.moebius_mul_coe_zeta
      rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h_mul
    have h_ind :
        (if sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 then (1 : ℤ) else 0) -
          (if sqFactorBelow D s D₁ = 1 then (1 : ℤ) else 0) =
        -(if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℤ) else 0) := by
      by_cases h1 : sqFactorBelow D s D₁ = 1
      · by_cases h2 : sqFactorAbove D s D₁ = 1
        · have h_mul : sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 := by
            rw [h1, h2, mul_one]
          have h_not_and : ¬ (sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁) := by
            omega
          rw [if_pos h_mul, if_pos h1, if_neg h_not_and]
          norm_num
        · have h_mul : sqFactorBelow D s D₁ * sqFactorAbove D s D₁ ≠ 1 := by
            rw [h1, one_mul]
            exact h2
          have h_and : sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ :=
            ⟨h1, by omega⟩
          rw [if_neg h_mul, if_pos h1, if_pos h_and]
          norm_num
      · have h_mul : sqFactorBelow D s D₁ * sqFactorAbove D s D₁ ≠ 1 := by
          have hR1 : 2 ≤ sqFactorBelow D s D₁ := by omega
          have h_prod : 2 ≤ sqFactorBelow D s D₁ * sqFactorAbove D s D₁ := by nlinarith
          omega
        have h_not_and : ¬ (sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁) :=
          fun h => h1 h.1
        rw [if_neg h_mul, if_neg h1, if_neg h_not_and]
        norm_num
    change (if sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 then (1 : ℤ) else 0) -
        S_trunc.sum (fun d : ℕ => ArithmeticFunction.moebius d) =
      S_div_gt.sum (fun d : ℕ => ArithmeticFunction.moebius d) -
        (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℤ) else 0)
    linarith
  · let S_mid : Finset ℕ :=
      (Finset.Ioc (Nat.floor D₁) (Nat.floor (D₁ ^ 2))).filter
        (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D)
    change |S_div_gt.sum (fun d : ℕ => ArithmeticFunction.moebius d)| ≤
      ((Nat.divisors D).card : ℤ) *
        S_mid.sum (fun d : ℕ => (ArithmeticFunction.moebius d) ^ 2)
    by_cases hR_gt : D₁ < ((sqFactorBelow D s D₁ : ℕ) : ℝ)
    · have h_abs_moebius : ∀ d : ℕ, |ArithmeticFunction.moebius d| ≤ 1 := by
        intro d
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow]
          norm_num
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          norm_num
      have h_sub_divD : S_div_gt ⊆ Nat.divisors D := by
        intro d hd
        have hd_div : d ∈ Nat.divisors (sqFactorBelow D s D₁) := (Finset.mem_filter.mp hd).1
        have hd_dvd : d ∣ sqFactorBelow D s D₁ := (Nat.mem_divisors.mp hd_div).1
        exact Nat.mem_divisors.mpr ⟨dvd_trans hd_dvd hRminus_dvd_D, by omega⟩
      have h_lhs_le :
          |S_div_gt.sum (fun d : ℕ => ArithmeticFunction.moebius d)| ≤
            ((Nat.divisors D).card : ℤ) := by
        calc |S_div_gt.sum (fun d : ℕ => ArithmeticFunction.moebius d)|
            ≤ S_div_gt.sum (fun d : ℕ => |ArithmeticFunction.moebius d|) :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ S_div_gt.sum (fun _ : ℕ => (1 : ℤ)) :=
              Finset.sum_le_sum (fun d _ => h_abs_moebius d)
          _ = (S_div_gt.card : ℤ) := by simp
          _ ≤ ((Nat.divisors D).card : ℤ) :=
              Nat.cast_le.mpr (Finset.card_le_card h_sub_divD)
      have hPminus_le : ∀ q ∈ Pminus, (q : ℝ) ≤ D₁ :=
        fun q hq => (Finset.mem_filter.mp hq).2.1
      obtain ⟨T₀, hT₀_sub, hT₀_gt, hT₀_le⟩ :=
        exists_mid_subset_prod hD₁ Pminus hPminus_le Pminus (Finset.Subset.refl _) hR_gt
      let d₀ : ℕ := T₀.prod id
      change D₁ < (d₀ : ℝ) at hT₀_gt
      change (d₀ : ℝ) ≤ D₁ ^ 2 at hT₀_le
      obtain ⟨_, hd₀_sqf, hd₀_cop, hd₀_sq_dvd⟩ :=
        prod_prime_set_props T₀ (fun q hq => hPminus_props q (hT₀_sub hq))
      have hd₀_gt_floor : Nat.floor D₁ < d₀ := by
        by_contra! h
        have h1 : (d₀ : ℝ) ≤ (Nat.floor D₁ : ℝ) := Nat.cast_le.mpr h
        have h2 : (Nat.floor D₁ : ℝ) ≤ D₁ := Nat.floor_le (by linarith)
        linarith
      have hd₀_le_floor : d₀ ≤ Nat.floor (D₁ ^ 2) := Nat.le_floor hT₀_le
      have hd₀_mem : d₀ ∈ S_mid :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hd₀_gt_floor, hd₀_le_floor⟩, hd₀_cop, hd₀_sq_dvd⟩
      have hd₀_moebius_sq : (ArithmeticFunction.moebius d₀) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd₀_sqf, ← pow_mul, mul_comm, pow_mul]
        norm_num
      have h_mid_ge_one :
          (1 : ℤ) ≤ S_mid.sum (fun d : ℕ => (ArithmeticFunction.moebius d) ^ 2) := by
        rw [← hd₀_moebius_sq]
        exact Finset.single_le_sum (fun d _ => sq_nonneg _) hd₀_mem
      calc |S_div_gt.sum (fun d : ℕ => ArithmeticFunction.moebius d)|
          ≤ ((Nat.divisors D).card : ℤ) := h_lhs_le
        _ = ((Nat.divisors D).card : ℤ) * 1 := (mul_one _).symm
        _ ≤ ((Nat.divisors D).card : ℤ) *
              S_mid.sum (fun d : ℕ => (ArithmeticFunction.moebius d) ^ 2) :=
            mul_le_mul_of_nonneg_left h_mid_ge_one (Nat.cast_nonneg _)
    · have hR_le : ((sqFactorBelow D s D₁ : ℕ) : ℝ) ≤ D₁ := not_lt.mp hR_gt
      have h_empty : S_div_gt = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd
        have hd_dvd : d ∣ sqFactorBelow D s D₁ := (Nat.mem_divisors.mp hd).1
        have hd_le_R : d ≤ sqFactorBelow D s D₁ := Nat.le_of_dvd hRminus_pos hd_dvd
        have hd_le_D₁ : (d : ℝ) ≤ D₁ := le_trans (Nat.cast_le.mpr hd_le_R) hR_le
        exact not_lt.mpr hd_le_D₁
      rw [h_empty, Finset.sum_empty, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end Cl3DhN2Lattice
end
