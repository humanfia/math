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

private lemma prod_primes_dvd (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ m) : (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, Nat.Prime p ∧ p ∣ m :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp' := hs' p hp
      exact (Nat.coprime_primes ha'.1 hp'.1).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ih hs')

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : Nat.Prime q) (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p) (hdvd : q ∣ ∏ p ∈ T, p) : q ∈ T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · have hEq := (Nat.prime_dvd_prime_iff_eq hq (hT a (Finset.mem_insert_self a s))).mp hqa
      subst hEq
      exact Finset.mem_insert_self q s
    · exact Finset.mem_insert_of_mem (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp)) hqs)

private lemma two_pow_smallOmega_le_tau (m : ℕ) (hm : 1 ≤ m) :
    2 ^ smallOmega m ≤ tau m := by
  have hm0 : m ≠ 0 := by omega
  unfold smallOmega tau
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p) ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨prod_primes_dvd S m fun p hp => ?_, hm0⟩
    have hpm := Nat.mem_primeFactors.mp (hS hp)
    exact ⟨hpm.1, hpm.2.1⟩
  · intro S hS T hT hEq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS hT
    dsimp only at hEq
    have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS hp)).1
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hT hp)).1
    refine Finset.Subset.antisymm ?_ ?_
    · intro q hq
      have hqdvd : q ∣ ∏ p ∈ T, p := hEq ▸ Finset.dvd_prod_of_mem _ hq
      exact mem_of_prime_dvd_prod (hSp q hq) T hTp hqdvd
    · intro q hq
      have hqdvd : q ∣ ∏ p ∈ S, p := hEq.symm ▸ Finset.dvd_prod_of_mem _ hq
      exact mem_of_prime_dvd_prod (hTp q hq) S hSp hqdvd

private lemma tauK_zero_right (k : ℕ) : tauK k 0 = 0 := by
  cases k with
  | zero => simp [tauK]
  | succ k => simp [tauK]

private lemma tauK_one_right (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK]
  | succ k ih => simp [tauK, ih]

private lemma tauK_succ_eq_sum (k m : ℕ) :
    tauK (k + 1) m = ∑ d ∈ m.divisors, tauK k d := by
  simp only [tauK]
  refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd'.1, hd'.2⟩
  · intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := Nat.mem_divisors.mp hd₁
    have h2 := Nat.mem_divisors.mp hd₂
    have hm1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' h1.1
    have hm2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' h2.1
    have hpos : 0 < m / d₁ := by
      rcases Nat.eq_zero_or_pos (m / d₁) with h0 | hpos
      · rw [h0, mul_zero] at hm1
        exact absurd hm1.symm h1.2
      · exact hpos
    rw [← hEq] at hm2
    exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans hm2.symm)
  · intro e he
    have he' := Nat.mem_divisors.mp he
    refine ⟨m / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he'.1, he'.2⟩, ?_⟩
    have hmul : (m / e) * e = m := by rw [mul_comm]; exact Nat.mul_div_cancel' he'.1
    have hpos : 0 < m / e := by
      rcases Nat.eq_zero_or_pos (m / e) with h0 | hpos
      · rw [h0, zero_mul] at hmul
        exact absurd hmul.symm he'.2
      · exact hpos
    calc m / (m / e) = (m / e) * e / (m / e) := by rw [hmul]
      _ = e := Nat.mul_div_cancel_left e hpos
  · intro d _
    rfl

private lemma tauK_one_left (m : ℕ) (hm : 1 ≤ m) : tauK 1 m = 1 := by
  rw [tauK_succ_eq_sum]
  simp only [tauK]
  rw [Finset.sum_ite_eq']
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
  simp [h1]

private lemma tauK_mul_of_coprime (k : ℕ) :
    ∀ a b : ℕ, Nat.Coprime a b → tauK k (a * b) = tauK k a * tauK k b := by
  induction k with
  | zero =>
    intro a b _
    simp only [tauK, mul_eq_one]
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]
  | succ k ih =>
    intro a b hcop
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [tauK_zero_right]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [tauK_zero_right]
    rw [tauK_succ_eq_sum, tauK_succ_eq_sum, tauK_succ_eq_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 := Nat.mem_divisors.mp hp1
      have h2 := Nat.mem_divisors.mp hp2
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul h1.1 h2.1, mul_ne_zero ha0 hb0⟩
    · intro p hp q hq hEq
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      have hp1d := (Nat.mem_divisors.mp hp1).1
      have hp2d := (Nat.mem_divisors.mp hp2).1
      have hq1d := (Nat.mem_divisors.mp hq1).1
      have hq2d := (Nat.mem_divisors.mp hq2).1
      have h1 : p.1 = q.1 := by
        apply Nat.dvd_antisymm
        · have hd : p.1 ∣ q.1 * q.2 := hEq ▸ dvd_mul_right p.1 p.2
          exact ((hcop.coprime_dvd_left hp1d).coprime_dvd_right hq2d).dvd_of_dvd_mul_right hd
        · have hd : q.1 ∣ p.1 * p.2 := hEq.symm ▸ dvd_mul_right q.1 q.2
          exact ((hcop.coprime_dvd_left hq1d).coprime_dvd_right hp2d).dvd_of_dvd_mul_right hd
      have h2 : p.2 = q.2 := by
        apply Nat.dvd_antisymm
        · have hd : p.2 ∣ q.1 * q.2 := hEq ▸ dvd_mul_left p.2 p.1
          exact ((hcop.coprime_dvd_left hq1d).coprime_dvd_right hp2d).symm.dvd_of_dvd_mul_left hd
        · have hd : q.2 ∣ p.1 * p.2 := hEq.symm ▸ dvd_mul_left q.2 q.1
          exact ((hcop.coprime_dvd_left hp1d).coprime_dvd_right hq2d).symm.dvd_of_dvd_mul_left hd
      exact Prod.ext h1 h2
    · intro d hd
      have hd' := (Nat.mem_divisors.mp hd).1
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd'
      refine ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩,
        Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩, rfl⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hcop' : Nat.Coprime p.1 p.2 :=
        (hcop.coprime_dvd_left (Nat.mem_divisors.mp hp1).1).coprime_dvd_right
          (Nat.mem_divisors.mp hp2).1
      exact (ih p.1 p.2 hcop').symm

private lemma sum_range_choose_add (k e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), Nat.choose (i + k) k = Nat.choose (e + k + 1) (k + 1) := by
  induction e with
  | zero =>
    simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : e + 1 + k = e + k + 1 := by omega
    rw [h1, add_comm]
    exact (Nat.choose_succ_succ (e + k + 1) k).symm

private lemma tauK_prime_pow (k p e : ℕ) (hp : Nat.Prime p) :
    tauK (k + 1) (p ^ e) = Nat.choose (e + k) k := by
  induction k generalizing e with
  | zero =>
    rw [tauK_one_left (p ^ e) (Nat.one_le_pow e p hp.pos)]
    simp
  | succ k ih =>
    rw [tauK_succ_eq_sum]
    have hsum : ∑ d ∈ (p ^ e).divisors, tauK (k + 1) d =
        ∑ i ∈ Finset.range (e + 1), tauK (k + 1) (p ^ i) := by
      symm
      refine Finset.sum_bij (fun i _ => p ^ i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
      · intro i _ j _ hEq
        exact Nat.pow_right_injective hp.two_le hEq
      · intro d hd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
        exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      · intro i _
        rfl
    rw [hsum]
    simp_rw [ih]
    exact sum_range_choose_add k e

private lemma tauK_le_tau_pow (k : ℕ) :
    ∀ m : ℕ, 1 ≤ m → tauK (k + 1) m ≤ tau m ^ k := by
  induction k with
  | zero =>
    intro m hm
    rw [tauK_one_left m hm, pow_zero]
  | succ k ih =>
    intro m hm
    have hm0 : m ≠ 0 := by omega
    rw [tauK_succ_eq_sum]
    calc ∑ d ∈ m.divisors, tauK (k + 1) d
        ≤ ∑ d ∈ m.divisors, tau d ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : d ≠ 0 := by
            intro h0
            have h := (Nat.mem_divisors.mp hd).1
            rw [h0, zero_dvd_iff] at h
            exact hm0 h
          exact ih d (by omega)
      _ ≤ ∑ _d ∈ m.divisors, tau m ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hsub : d.divisors ⊆ m.divisors := by
            intro x hx
            have hx' := Nat.mem_divisors.mp hx
            exact Nat.mem_divisors.mpr ⟨dvd_trans hx'.1 (Nat.mem_divisors.mp hd).1, hm0⟩
          exact Nat.pow_le_pow_left (Finset.card_le_card hsub) k
      _ = tau m * tau m ^ k := by
          rw [Finset.sum_const, smul_eq_mul, tau]
      _ = tau m ^ (k + 1) := by
          rw [pow_succ']

private def divTuples (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => m.divisors)).filter (fun d => (∏ i : Fin k, d i) = m)

private lemma coe_divTuples (k m : ℕ) (hm : 1 ≤ m) :
    (divTuples k m : Set (Fin k → ℕ)) =
      {d : Fin k → ℕ | (∀ i : Fin k, 1 ≤ d i) ∧ (∏ i : Fin k, d i) = m} := by
  have hm0 : m ≠ 0 := by omega
  ext d
  simp only [divTuples, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
    Nat.mem_divisors, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, hprod⟩
    refine ⟨fun i => ?_, hprod⟩
    have hne : d i ≠ 0 := by
      intro h0
      have h := (hd i).1
      rw [h0, zero_dvd_iff] at h
      exact hm0 h
    omega
  · rintro ⟨hd, hprod⟩
    refine ⟨fun i => ⟨?_, hm0⟩, hprod⟩
    rw [← hprod]
    exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)

private lemma tauK_eq_card_divTuples (k : ℕ) :
    ∀ m : ℕ, 1 ≤ m → tauK k m = (divTuples k m).card := by
  induction k with
  | zero =>
    intro m _
    simp only [tauK, divTuples]
    by_cases hm1 : m = 1
    · subst hm1
      have hfilt : (Fintype.piFinset (fun _ : Fin 0 => (1 : ℕ).divisors)).filter
          (fun d : Fin 0 → ℕ => (∏ i : Fin 0, d i) = 1) = Finset.univ := by
        ext d
        simp
      rw [if_pos rfl, hfilt, Finset.card_univ, Fintype.card_unique]
    · have hfilt : (Fintype.piFinset (fun _ : Fin 0 => m.divisors)).filter
          (fun d : Fin 0 → ℕ => (∏ i : Fin 0, d i) = m) = ∅ := by
        ext d
        simp [Ne.symm hm1]
      rw [if_neg hm1, hfilt, Finset.card_empty]
  | succ k ih =>
    intro m hm
    have hm0 : m ≠ 0 := by omega
    simp only [tauK]
    have hsum : ∑ a ∈ m.divisors, tauK k (m / a) =
        ∑ a ∈ m.divisors, (divTuples k (m / a)).card := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Nat.mem_divisors.mp ha
      have hpos : 1 ≤ m / a := by
        have hmul : a * (m / a) = m := Nat.mul_div_cancel' ha'.1
        rcases Nat.eq_zero_or_pos (m / a) with h0 | hpos
        · rw [h0, mul_zero] at hmul
          exact absurd hmul.symm hm0
        · omega
      exact ih (m / a) hpos
    rw [hsum, ← Finset.card_sigma]
    refine Finset.card_bij (fun (x : Σ _ : ℕ, (Fin k → ℕ)) _ => Fin.cons x.1 x.2) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      have hx1' := Nat.mem_divisors.mp hx1
      simp only [divTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx2 ⊢
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ ?_ i
        · simpa using hx1
        · intro j
          simp only [Fin.cons_succ]
          have hj := Nat.mem_divisors.mp (hx2.1 j)
          exact Nat.mem_divisors.mpr ⟨dvd_trans hj.1 (Nat.div_dvd_of_dvd hx1'.1), hm0⟩
      · rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hx2.2, Nat.mul_div_cancel' hx1'.1]
    · intro x₁ _ x₂ _ hEq
      have h1 : x₁.1 = x₂.1 := by
        have := congrFun hEq 0
        simpa using this
      have h2 : x₁.2 = x₂.2 := by
        ext j
        have := congrFun hEq j.succ
        simpa using this
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro f hf
      simp only [divTuples, Finset.mem_filter, Fintype.mem_piFinset] at hf
      have hf0 : f 0 ∈ m.divisors := hf.1 0
      have hf0_ne : f 0 ≠ 0 := by
        intro h0
        have h := (Nat.mem_divisors.mp hf0).1
        rw [h0, zero_dvd_iff] at h
        exact hm0 h
      have hprod_tail : (∏ j : Fin k, f j.succ) = m / f 0 := by
        have hmul : f 0 * (∏ j : Fin k, f j.succ) = m := by
          rw [← Fin.prod_univ_succ]
          exact hf.2
        rw [← hmul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf0_ne)]
      have hdiv_ne : m / f 0 ≠ 0 := by
        intro h0
        have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hf0).1
        rw [h0, mul_zero] at hmul
        exact hm0 hmul.symm
      refine ⟨⟨f 0, fun j => f j.succ⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨hf0, ?_⟩
        simp only [divTuples, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun j => Nat.mem_divisors.mpr ⟨?_, hdiv_ne⟩, hprod_tail⟩
        rw [← hprod_tail]
        exact Finset.dvd_prod_of_mem (fun j => f j.succ) (Finset.mem_univ j)
      · ext i
        refine Fin.cases ?_ ?_ i <;> simp

theorem pow_omega_le_tau_pow :
    (∀ m k r : ℕ, 1 ≤ m → 1 ≤ k → k ≤ 2 ^ r →
      k ^ smallOmega m ≤ tau m ^ r) ∧
    (∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      k ^ smallOmega m ≤ tau m ^ Nat.ceil (Real.logb 2 (k : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k →
      tauK k 1 = 1 ∧
      (∀ a b : ℕ, Nat.Coprime a b → tauK k (a * b) = tauK k a * tauK k b)) ∧
    (∀ k p e : ℕ, 1 ≤ k → Nat.Prime p →
      tauK k (p ^ e) = Nat.choose (e + k - 1) (k - 1)) ∧
    (∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      tauK k m ≤ tau m ^ (k - 1)) ∧
    (∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      tauK k m = Set.ncard {d : Fin k → ℕ | (∀ i : Fin k, 1 ≤ d i) ∧ (∏ i : Fin k, d i) = m}) := by
  have h1 : ∀ m k r : ℕ, 1 ≤ m → 1 ≤ k → k ≤ 2 ^ r → k ^ smallOmega m ≤ tau m ^ r := by
    intro m k r hm _ hkr
    calc k ^ smallOmega m
        ≤ (2 ^ r) ^ smallOmega m := Nat.pow_le_pow_left hkr _
      _ = (2 ^ smallOmega m) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ tau m ^ r := Nat.pow_le_pow_left (two_pow_smallOmega_le_tau m hm) r
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k hm hk
    refine h1 m k (Nat.ceil (Real.logb 2 (k : ℝ))) hm hk ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hceil : Real.logb 2 (k : ℝ) ≤ (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) := Nat.le_ceil _
    have hpow : (2 : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    rw [Real.rpow_logb (by norm_num) (by norm_num) hk_pos, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  · intro k _
    exact ⟨tauK_one_right k, tauK_mul_of_coprime k⟩
  · intro k p e hk hp
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [Nat.add_sub_assoc] using tauK_prime_pow k' p e hp
  · intro m k hm hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa using tauK_le_tau_pow k' m hm
  · intro m k hm _
    rw [← coe_divTuples k m hm, Set.ncard_coe_finset]
    exact tauK_eq_card_divTuples k m hm

end Cl3SecondMoment
end
