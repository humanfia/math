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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem tau_le_const_mul_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (tau m : ℝ) ≤ C * (m : ℝ) ^ η := by
  let δ : ℝ := (2 : ℝ) ^ η - 1
  have h2η : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
  have hδ : 0 < δ := sub_pos.mpr h2η
  let N : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  let S : Finset ℕ := (Finset.range N).filter Nat.Prime
  let C : ℝ := ∏ _p ∈ S, (1 + δ⁻¹)
  refine ⟨C, Finset.prod_pos (fun _ _ => by positivity), ?_⟩
  intro m hm1
  have hm0 : m ≠ 0 := by omega
  have htau : (tau m : ℝ) = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    have h : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hm0
    rw [tau, h, Nat.cast_prod]
  have hm_prod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    haveI : NeZero m := ⟨hm0⟩
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hm_rpow :
      (m : ℝ) ^ η = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) ^ η := by
    conv_lhs => rw [← hm_prod, Nat.cast_prod]
    rw [Real.finsetProd_rpow]
    intro p _
    positivity
  have hpow : ∀ (p e : ℕ), ((p ^ e : ℕ) : ℝ) ^ η = ((p : ℝ) ^ η) ^ e := fun p e => by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have h2_eq : (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne', Real.rpow_one]
  have hlarge : ∀ p ∈ m.primeFactors.filter (fun p => ¬ p < N),
      ((m.factorization p + 1 : ℕ) : ℝ) ≤ ((p ^ m.factorization p : ℕ) : ℝ) ^ η := by
    intro p hp
    have hpN : N ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      rw [h2_eq]
      exact Real.rpow_le_rpow (by positivity)
        (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hpN)) hη.le
    have he : ((m.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m.factorization p) := by
      exact_mod_cast (Nat.lt_two_pow_self : m.factorization p < 2 ^ m.factorization p)
    calc
      ((m.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m.factorization p) := he
      _ ≤ ((p : ℝ) ^ η) ^ (m.factorization p) := pow_le_pow_left₀ (by positivity) hp2 _
      _ = ((p ^ m.factorization p : ℕ) : ℝ) ^ η := (hpow p (m.factorization p)).symm
  have hsmall : ∀ p ∈ m.primeFactors.filter (· < N),
      ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (1 + δ⁻¹) * ((p ^ m.factorization p : ℕ) : ℝ) ^ η := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ^ η ≤ (p : ℝ) ^ η :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_prime.two_le) hη.le
    have hbern : 1 + (m.factorization p : ℝ) * δ ≤ (1 + δ) ^ (m.factorization p) :=
      one_add_mul_le_pow (by linarith) _
    have h1δ : 1 + δ = (2 : ℝ) ^ η := by simp [δ]
    have hpow_ge : 1 + (m.factorization p : ℝ) * δ ≤ ((p ^ m.factorization p : ℕ) : ℝ) ^ η := by
      calc
        1 + (m.factorization p : ℝ) * δ ≤ (1 + δ) ^ (m.factorization p) := hbern
        _ = ((2 : ℝ) ^ η) ^ (m.factorization p) := by rw [h1δ]
        _ ≤ ((p : ℝ) ^ η) ^ (m.factorization p) := pow_le_pow_left₀ (by positivity) hp2 _
        _ = ((p ^ m.factorization p : ℕ) : ℝ) ^ η := (hpow p (m.factorization p)).symm
    have halg : ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (1 + δ⁻¹) * (1 + (m.factorization p : ℝ) * δ) := by
      have hexp : (1 + δ⁻¹) * (1 + (m.factorization p : ℝ) * δ) =
          (m.factorization p : ℝ) + 1 + (m.factorization p : ℝ) * δ + δ⁻¹ := by
        have hδne : δ ≠ 0 := hδ.ne'
        field_simp
        ring
      push_cast
      rw [hexp]
      have h1 : 0 ≤ (m.factorization p : ℝ) * δ := by positivity
      have h2 : 0 ≤ δ⁻¹ := by positivity
      linarith
    exact le_trans halg (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
  have hsub : m.primeFactors.filter (· < N) ⊆ S := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hC_ge : ∏ _p ∈ m.primeFactors.filter (· < N), (1 + δ⁻¹) ≤ C := by
    simp only [C, Finset.prod_const]
    exact pow_le_pow_right₀ (by linarith [inv_pos.mpr hδ]) (Finset.card_le_card hsub)
  have key : ∀ (s : Finset ℕ) (G : ℕ → ℝ),
      (∀ i ∈ s, ((m.factorization i + 1 : ℕ) : ℝ) ≤ G i) →
      ∏ i ∈ s, ((m.factorization i + 1 : ℕ) : ℝ) ≤ ∏ i ∈ s, G i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro G _
      simp
    | insert a s ha ih =>
      intro G hG
      have h1 : (0 : ℝ) ≤ ∏ i ∈ s, ((m.factorization i + 1 : ℕ) : ℝ) :=
        Finset.prod_nonneg (fun i _ => by positivity)
      have h3 : ((m.factorization a + 1 : ℕ) : ℝ) ≤ G a :=
        hG a (Finset.mem_insert_self a s)
      have h2 : (0 : ℝ) ≤ G a :=
        le_trans (show (0 : ℝ) ≤ ((m.factorization a + 1 : ℕ) : ℝ) by positivity) h3
      have h4 : ∏ i ∈ s, ((m.factorization i + 1 : ℕ) : ℝ) ≤ ∏ i ∈ s, G i :=
        ih G (fun i hi => hG i (Finset.mem_insert_of_mem hi))
      have h5 : ∏ i ∈ insert a s, ((m.factorization i + 1 : ℕ) : ℝ) =
          ((m.factorization a + 1 : ℕ) : ℝ) *
            ∏ i ∈ s, ((m.factorization i + 1 : ℕ) : ℝ) :=
        Finset.prod_insert ha
      have h6 : ∏ i ∈ insert a s, G i = G a * ∏ i ∈ s, G i :=
        Finset.prod_insert ha
      rw [h5, h6]
      exact mul_le_mul h3 h4 h1 h2
  have hprod_small :
      ∏ p ∈ m.primeFactors.filter (· < N), ((m.factorization p + 1 : ℕ) : ℝ) ≤
        C * ∏ p ∈ m.primeFactors.filter (· < N), ((p ^ m.factorization p : ℕ) : ℝ) ^ η := by
    calc
      ∏ p ∈ m.primeFactors.filter (· < N), ((m.factorization p + 1 : ℕ) : ℝ)
          ≤ ∏ p ∈ m.primeFactors.filter (· < N),
              ((1 + δ⁻¹) * ((p ^ m.factorization p : ℕ) : ℝ) ^ η) :=
        key (m.primeFactors.filter (· < N))
          (fun p => (1 + δ⁻¹) * ((p ^ m.factorization p : ℕ) : ℝ) ^ η) hsmall
      _ = (∏ _p ∈ m.primeFactors.filter (· < N), (1 + δ⁻¹)) *
            ∏ p ∈ m.primeFactors.filter (· < N), ((p ^ m.factorization p : ℕ) : ℝ) ^ η :=
        Finset.prod_mul_distrib
      _ ≤ C * ∏ p ∈ m.primeFactors.filter (· < N), ((p ^ m.factorization p : ℕ) : ℝ) ^ η :=
        mul_le_mul_of_nonneg_right hC_ge (Finset.prod_nonneg (fun _ _ => by positivity))
  have hprod_large :
      ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < N), ((m.factorization p + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < N),
          ((p ^ m.factorization p : ℕ) : ℝ) ^ η := by
    exact key (m.primeFactors.filter (fun p => ¬ p < N))
      (fun p => ((p ^ m.factorization p : ℕ) : ℝ) ^ η) hlarge
  rw [htau, hm_rpow]
  rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < N)
        (fun p => ((m.factorization p + 1 : ℕ) : ℝ))]
  rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < N)
        (fun p => ((p ^ m.factorization p : ℕ) : ℝ) ^ η)]
  rw [← mul_assoc]
  exact mul_le_mul hprod_small hprod_large
    (Finset.prod_nonneg (fun _ _ => by positivity))
    (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
      (Finset.prod_nonneg (fun _ _ => by positivity)))

end Cl3SecondMoment
end
