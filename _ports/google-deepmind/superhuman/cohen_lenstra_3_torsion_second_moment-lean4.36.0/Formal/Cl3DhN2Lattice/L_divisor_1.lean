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
namespace Cl3DhN2Lattice

theorem tau_le_const_rpow :
    (∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε) ∧
    (∀ n : ℕ, 1 ≤ n → 2 ^ n.primeFactors.card ≤ (Nat.divisors n).card) := by
  constructor
  · intro ε hε
    let M : ℝ := max 1 (ε * Real.log 2)⁻¹
    let S : Finset ℕ := Finset.range ⌈(2 : ℝ) ^ ε⁻¹⌉₊
    have hM : 1 ≤ M := le_max_left _ _
    refine ⟨M ^ S.card, one_le_pow₀ hM, ?_⟩
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hcard : ((Nat.divisors n).card : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      simp only [Nat.card_divisors hn0, Nat.support_factorization, Nat.cast_prod,
        Nat.cast_add, Nat.cast_one]
    have hpow : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
      simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow]
    have hprod_rpow : ∀ s : Finset ℕ,
        (∏ p ∈ s, (p : ℝ) ^ n.factorization p) ^ ε =
          ∏ p ∈ s, ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons p s hps ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ => by positivity), ih]
    have hrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε := by
      rw [hpow, hprod_rpow]
    have hlocal : ∀ p ∈ n.primeFactors,
        ((n.factorization p : ℝ) + 1) ≤
          (if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      set a : ℕ := n.factorization p
      have hpa : ((p : ℝ) ^ a) ^ ε = (p : ℝ) ^ ((a : ℝ) * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS, hpa]
        have h2a : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ (p : ℝ) ^ ((a : ℝ) * ε) :=
          Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
        have hexp : 1 + (a : ℝ) * (ε * Real.log 2) ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h := Real.add_one_le_exp (Real.log 2 * ((a : ℝ) * ε))
          have hring : Real.log 2 * ((a : ℝ) * ε) + 1 = 1 + (a : ℝ) * (ε * Real.log 2) := by ring
          linarith
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hc : 0 < ε * Real.log 2 := mul_pos hε hlog2
        have hMc : 1 ≤ M * (ε * Real.log 2) := by
          have : (ε * Real.log 2)⁻¹ ≤ M := le_max_right _ _
          calc (1 : ℝ) = (ε * Real.log 2)⁻¹ * (ε * Real.log 2) := (inv_mul_cancel₀ hc.ne').symm
            _ ≤ M * (ε * Real.log 2) := mul_le_mul_of_nonneg_right this hc.le
        have hlin : (a : ℝ) + 1 ≤ M * (1 + (a : ℝ) * (ε * Real.log 2)) := by
          have h1 : (a : ℝ) ≤ (a : ℝ) * (M * (ε * Real.log 2)) := by
            simpa using mul_le_mul_of_nonneg_left hMc (Nat.cast_nonneg a)
          calc (a : ℝ) + 1
              ≤ (a : ℝ) * (M * (ε * Real.log 2)) + M := add_le_add h1 hM
            _ = M * (1 + (a : ℝ) * (ε * Real.log 2)) := by ring
        calc (a : ℝ) + 1
            ≤ M * (1 + (a : ℝ) * (ε * Real.log 2)) := hlin
          _ ≤ M * (2 : ℝ) ^ ((a : ℝ) * ε) :=
              mul_le_mul_of_nonneg_left hexp (by linarith)
          _ ≤ M * (p : ℝ) ^ ((a : ℝ) * ε) :=
              mul_le_mul_of_nonneg_left h2a (by linarith)
      · rw [if_neg hpS, one_mul, hpa]
        have hge : (2 : ℝ) ^ ε⁻¹ ≤ (p : ℝ) := by
          have hceil : ⌈(2 : ℝ) ^ ε⁻¹⌉₊ ≤ p := by
            simpa [S] using hpS
          exact Nat.ceil_le.mp hceil
        have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
          calc (2 : ℝ) = (2 : ℝ) ^ (ε⁻¹ * ε) := by rw [inv_mul_cancel₀ hε.ne', Real.rpow_one]
            _ = ((2 : ℝ) ^ ε⁻¹) ^ ε := Real.rpow_mul (by norm_num) ε⁻¹ ε
            _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hge hε.le
        have h2a : (2 : ℝ) ^ a ≤ (p : ℝ) ^ ((a : ℝ) * ε) := by
          calc (2 : ℝ) ^ a
              ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h2le a
            _ = ((p : ℝ) ^ ε) ^ (a : ℝ) := (Real.rpow_natCast _ _).symm
            _ = (p : ℝ) ^ (ε * (a : ℝ)) := (Real.rpow_mul hp0 ε (a : ℝ)).symm
            _ = (p : ℝ) ^ ((a : ℝ) * ε) := by rw [mul_comm]
        have ha2_nat : a + 1 ≤ 2 ^ a := Nat.succ_le_of_lt Nat.lt_two_pow_self
        have ha2 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by exact_mod_cast ha2_nat
        exact ha2.trans h2a
    have hprod_M : (∏ p ∈ n.primeFactors, if p ∈ S then M else 1) ≤ M ^ S.card := by
      rw [Finset.prod_ite_mem, Finset.prod_const]
      exact pow_le_pow_right₀ hM (Finset.card_le_card Finset.inter_subset_right)
    have hA0 : ∀ p ∈ n.primeFactors, (0 : ℝ) ≤ (n.factorization p : ℝ) + 1 :=
      fun _ _ => by positivity
    have hB0 : ∀ p ∈ n.primeFactors,
        (0 : ℝ) ≤ (if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε :=
      fun p hp => le_trans (hA0 p hp) (hlocal p hp)
    have key : ∀ t : Finset ℕ,
        (∀ p ∈ t, ((n.factorization p : ℝ) + 1) ≤
          ((if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε)) →
        (∀ p ∈ t, (0 : ℝ) ≤
          ((if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε)) →
        ∏ p ∈ t, ((n.factorization p : ℝ) + 1) ≤
          ∏ p ∈ t, ((if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => intro _ _; simp
      | cons q u hqu ih =>
        intro hle hnn
        rw [Finset.prod_cons, Finset.prod_cons]
        have hq : q ∈ Finset.cons q u hqu := by
          first
            | simp
            | exact Finset.mem_cons.mpr (Or.inl rfl)
        have hru : ∀ r ∈ u, r ∈ Finset.cons q u hqu := by
          intro r hr
          first
            | simp [hr]
            | exact Finset.mem_cons.mpr (Or.inr hr)
        exact le_trans
          (mul_le_mul_of_nonneg_right (hle q hq)
            (Finset.prod_nonneg fun p _ => by positivity))
          (mul_le_mul_of_nonneg_left
            (ih (fun r hr => hle r (hru r hr)) (fun r hr => hnn r (hru r hr)))
            (hnn q hq))
    have hstep : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
        ∏ p ∈ n.primeFactors,
          ((if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε) :=
      key n.primeFactors hlocal hB0
    calc ((Nat.divisors n).card : ℝ)
        = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hcard
      _ ≤ ∏ p ∈ n.primeFactors,
            ((if p ∈ S then M else 1) * ((p : ℝ) ^ n.factorization p) ^ ε) := hstep
      _ = (∏ p ∈ n.primeFactors, if p ∈ S then M else 1) *
            ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε :=
          Finset.prod_mul_distrib
      _ = (∏ p ∈ n.primeFactors, if p ∈ S then M else 1) * (n : ℝ) ^ ε := by
          rw [hrpow]
      _ ≤ M ^ S.card * (n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hprod_M (by positivity)
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    have hpt : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p + 1 := by
      intro p hp
      have hpos : 0 < n.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      omega
    have key2 : ∀ t : Finset ℕ, (∀ p ∈ t, 2 ≤ n.factorization p + 1) →
        (∏ _p ∈ t, 2) ≤ ∏ p ∈ t, (n.factorization p + 1) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => intro _; simp
      | cons q u hqu ih =>
        intro hle
        rw [Finset.prod_cons, Finset.prod_cons]
        have hq : q ∈ Finset.cons q u hqu := by
          first
            | simp
            | exact Finset.mem_cons.mpr (Or.inl rfl)
        have hru : ∀ r ∈ u, r ∈ Finset.cons q u hqu := by
          intro r hr
          first
            | simp [hr]
            | exact Finset.mem_cons.mpr (Or.inr hr)
        first
          | exact Nat.mul_le_mul (hle q hq) (ih (fun r hr => hle r (hru r hr)))
          | exact mul_le_mul (hle q hq) (ih (fun r hr => hle r (hru r hr)))
              (Nat.zero_le _) (Nat.zero_le _)
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := key2 _ hpt
      _ = (Nat.divisors n).card := by
          simp only [Nat.card_divisors hn0, Nat.support_factorization]

end Cl3DhN2Lattice
end
