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
import Formal.Cl3SecondMoment.D_shiu_split
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L1_rankin_smooth
import Formal.Cl3SecondMoment.L2_3a

set_option autoImplicit false
set_option maxRecDepth 10000
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma shiuSmoothPart_pos (n y : ℕ) : 0 < shiuSmoothPart n y := by
  unfold shiuSmoothPart
  refine Finset.prod_pos (fun p hp => ?_)
  have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hp'.pos _

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  try rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma prod_nonneg_aux {f : ℕ → ℝ} {s : Finset ℕ} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    norm_num
  | @insert a s ha ih =>
    have h' : ∀ i ∈ s, 0 ≤ f i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfa : 0 ≤ f a := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    simpa using (mul_le_mul_of_nonneg_right hfa (ih h'))

private lemma prod_le_prod_aux {f g : ℕ → ℝ} {s : Finset ℕ}
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h' : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfa : 0 ≤ f a := (h a (Finset.mem_insert_self a s)).1
    have hle : f a ≤ g a := (h a (Finset.mem_insert_self a s)).2
    have hga : 0 ≤ g a := le_trans hfa hle
    have h0s : 0 ≤ ∏ i ∈ s, f i := prod_nonneg_aux (fun i hi => (h' i hi).1)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc
      f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hle h0s
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left (ih h') hga

private lemma shiuSmoothPart_mul_compl (n y : ℕ) (hn : n ≠ 0) :
    shiuSmoothPart n y *
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ n.factorization p) = n := by
  unfold shiuSmoothPart
  rw [Finset.prod_filter_mul_prod_filter_not, prod_primeFactors_pow_factorization hn]

private lemma shiuSplit_props (z : ℝ) (hz : 1 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ shiuSplitA z n ∧
    shiuSplitA z n ≤ Nat.floor z ∧
    1 ≤ shiuSplitB z n ∧
    shiuSplitA z n * shiuSplitB z n = n ∧
    Nat.Coprime (shiuSplitA z n) (shiuSplitB z n) := by
  have hn0 : n ≠ 0 := by omega
  set k := shiuSplitCutoff z n with hk_def
  set B := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ k), p ^ n.factorization p with hB_def
  have hApos : 0 < shiuSplitA z n := shiuSmoothPart_pos n k
  have hmul : shiuSplitA z n * B = n := shiuSmoothPart_mul_compl n k hn0
  have hB_eq : shiuSplitB z n = B := by
    calc
      shiuSplitB z n = (shiuSplitA z n * B) / shiuSplitA z n := by rw [shiuSplitB, hmul]
      _ = B := Nat.mul_div_cancel_left B hApos
  have hBpos : 0 < B := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_pos hp'.pos _
  have hAle : shiuSplitA z n ≤ Nat.floor z := by
    have hk_mem : k ∈ insert 0
        (n.primeFactors.filter (fun p => shiuSmoothPart n p ≤ Nat.floor z)) :=
      Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hk_mem with hk0 | hk_flt
    · change shiuSmoothPart n k ≤ Nat.floor z
      rw [hk0]
      have hemp : n.primeFactors.filter (fun p => p ≤ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have := hp'.two_le
        omega
      unfold shiuSmoothPart
      rw [hemp, Finset.prod_empty]
      exact Nat.le_floor (by exact_mod_cast hz)
    · exact (Finset.mem_filter.mp hk_flt).2
  have hcop : Nat.Coprime (shiuSplitA z n) B := by
    change Nat.Coprime (∏ p ∈ n.primeFactors.filter (fun p => p ≤ k), p ^ n.factorization p)
      (∏ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ k), q ^ n.factorization q)
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    have hp_mem := Finset.mem_filter.mp hp
    have hr_mem := Finset.mem_filter.mp hr
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have hr_prime := Nat.prime_of_mem_primeFactors hr_mem.1
    have hne : p ≠ r := by
      intro heq
      exact hr_mem.2 (heq ▸ hp_mem.2)
    exact ((Nat.coprime_primes hp_prime hr_prime).mpr hne).pow _ _
  refine ⟨hApos, hAle, ?_, ?_, ?_⟩
  · rw [hB_eq]; exact hBpos
  · rw [hB_eq]; exact hmul
  · rw [hB_eq]; exact hcop

private lemma mult_prod_prime_pow (g : ℕ → ℝ) (h1 : g 1 = 1)
    (hmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) :
    g (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, g (p ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h1]
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ S, q ^ e q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact ((Nat.coprime_primes hp_prime (hS' q hq)).mpr hne).pow _ _
    rw [hmul hcop, ih hS']

private lemma mult_eq_prod_primeFactors (g : ℕ → ℝ) (h1 : g 1 = 1)
    (hmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b)
    {m : ℕ} (hm : 1 ≤ m) :
    g m = ∏ p ∈ m.primeFactors, g (p ^ m.factorization p) := by
  conv_lhs => rw [← prod_primeFactors_pow_factorization (by omega : m ≠ 0)]
  exact mult_prod_prime_pow g h1 hmul m.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) _

private lemma shiuMult_le_three_pow_smallOmega {f : ℕ → ℝ} (hf : IsShiuMult f)
    {m : ℕ} (hm : 1 ≤ m) :
    f m ≤ (3 : ℝ) ^ m.primeFactors.card := by
  rw [mult_eq_prod_primeFactors f hf.map_one hf.map_mul_of_coprime hm]
  calc
    ∏ p ∈ m.primeFactors, f (p ^ m.factorization p)
        ≤ ∏ _p ∈ m.primeFactors, (3 : ℝ) := by
          have hA : ∀ p ∈ m.primeFactors, 0 ≤ f (p ^ m.factorization p) :=
            fun p _ => hf.nonneg _
          have hB : ∀ p ∈ m.primeFactors, f (p ^ m.factorization p) ≤ (3 : ℝ) := by
            intro p hp
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            have hfac : 1 ≤ m.factorization p :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
            rcases eq_or_lt_of_le hfac with h1 | h2
            · rw [← h1, pow_one]
              exact hf.prime_le_three hp_prime
            · rw [hf.prime_pow_eq_one hp_prime (by omega)]
              norm_num
          first
          | exact prod_le_prod_aux (fun p hp => ⟨hA p hp, hB p hp⟩)
          | exact Finset.prod_le_prod' (fun p hp => hB p hp)
          | exact Finset.prod_le_prod' hA hB
          | exact Finset.prod_le_prod' hB hA
    _ = (3 : ℝ) ^ m.primeFactors.card := by rw [Finset.prod_const]

private lemma shiuMult_le_tauK_three {f : ℕ → ℝ} (hf : IsShiuMult f)
    {m : ℕ} (hm : 1 ≤ m) :
    f m ≤ (tauK 3 m : ℝ) := by
  have htau3 := pow_omega_le_tau_pow.2.2.1 3 (by omega)
  have htau3_pow := pow_omega_le_tau_pow.2.2.2.1 3
  rw [mult_eq_prod_primeFactors f hf.map_one hf.map_mul_of_coprime hm]
  rw [mult_eq_prod_primeFactors (fun k => (tauK 3 k : ℝ))
    (by exact_mod_cast htau3.1)
    (fun {a b} hab => by exact_mod_cast htau3.2 a b hab) hm]
  have hA : ∀ p ∈ m.primeFactors, 0 ≤ f (p ^ m.factorization p) := fun p _ => hf.nonneg _
  have hB : ∀ p ∈ m.primeFactors,
      f (p ^ m.factorization p) ≤ (tauK 3 (p ^ m.factorization p) : ℝ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hfac : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
    rw [htau3_pow p (m.factorization p) (by omega) hp_prime]
    rcases eq_or_lt_of_le hfac with h1 | h2
    · rw [← h1, pow_one]
      have hc : Nat.choose (1 + 3 - 1) (3 - 1) = 3 := by decide
      rw [hc]
      exact_mod_cast hf.prime_le_three hp_prime
    · rw [hf.prime_pow_eq_one hp_prime (by omega)]
      have hc : 1 ≤ Nat.choose (m.factorization p + 3 - 1) (3 - 1) :=
        Nat.choose_pos (by omega)
      exact_mod_cast hc
  first
  | exact prod_le_prod_aux (fun p hp => ⟨hA p hp, hB p hp⟩)
  | exact Finset.prod_le_prod' (fun p hp => hB p hp)
  | exact Finset.prod_le_prod' hA hB
  | exact Finset.prod_le_prod' hB hA

private lemma tauK_one_eq_one {m : ℕ} (hm : 1 ≤ m) : tauK 1 m = 1 := by
  simp only [tauK]
  have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsum : ∑ d ∈ m.divisors, (if m / d = 1 then 1 else 0) =
      ∑ d ∈ m.divisors, (if d = m then 1 else 0) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hiff : m / d = 1 ↔ d = m := by
      constructor
      · intro h
        have := Nat.mul_div_cancel' hd_dvd
        rw [h, mul_one] at this
        exact this
      · intro h
        rw [h, Nat.div_self (by omega)]
    simp [hiff]
  rw [hsum, Finset.sum_ite_eq', if_pos hmem]

private lemma tauK_two_eq_tau {m : ℕ} (hm : 1 ≤ m) : tauK 2 m = tau m := by
  change ∑ d ∈ m.divisors, tauK 1 (m / d) = m.divisors.card
  calc
    ∑ d ∈ m.divisors, tauK 1 (m / d) = ∑ _d ∈ m.divisors, 1 := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hdiv_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      exact tauK_one_eq_one hdiv_pos
    _ = m.divisors.card := by simp

private lemma tauK_three_eq_sum_tau {m : ℕ} (hm : 1 ≤ m) :
    tauK 3 m = ∑ d ∈ m.divisors, tau d := by
  change ∑ d ∈ m.divisors, tauK 2 (m / d) = ∑ d ∈ m.divisors, tau d
  have h1 : ∑ d ∈ m.divisors, tauK 2 (m / d) = ∑ d ∈ m.divisors, tau (m / d) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hdiv_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    exact tauK_two_eq_tau hdiv_pos
  rw [h1]
  refine Finset.sum_nbij' (fun d => m / d) (fun d => m / d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩
  · intro d hd
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)

private lemma sum_shiuMult_le {f : ℕ → ℝ} (hf : IsShiuMult f) {z : ℝ} (hz : 1 ≤ z) :
    ∑ m ∈ Finset.Icc 1 (Nat.floor z), f m ≤ z * (1 + Real.log z) ^ 2 := by
  set N := Nat.floor z
  have hstep1 : ∑ m ∈ Finset.Icc 1 N, f m ≤ ∑ m ∈ Finset.Icc 1 N, (tauK 3 m : ℝ) := by
    refine Finset.sum_le_sum (fun m hm => shiuMult_le_tauK_three hf (Finset.mem_Icc.mp hm).1)
  have hstep2 : ∑ m ∈ Finset.Icc 1 N, (tauK 3 m : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) * (tau d : ℝ) := by
    have hrew : ∀ m ∈ Finset.Icc 1 N,
        (tauK 3 m : ℝ) = ∑ d ∈ Finset.Icc 1 N, if d ∣ m then (tau d : ℝ) else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      rw [tauK_three_eq_sum_tau hm1, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd_dvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd_dvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hd_dvd) hmN⟩, hd_dvd⟩
      · rintro ⟨_, hd_dvd⟩
        exact ⟨hd_dvd, by omega⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hstep3 :
      ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) * (tau d : ℝ) ≤
        z * ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hcard : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤ N / d := by
      have hle : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤
          (Finset.Icc 1 (N / d)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m / d) ?_ ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) (by omega),
            Nat.div_le_div_right hm.1.2⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          calc
            m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' hm₁.2).symm
            _ = d * (m₂ / d) := by rw [heq]
            _ = m₂ := Nat.mul_div_cancel' hm₂.2
      simpa using hle
    have hdiv : (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) ≤ z / (d : ℝ) := by
      have h1 : (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
        exact_mod_cast hcard
      have h2 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ z := by
        have hnat : (N / d) * d ≤ N := Nat.div_mul_le_self N d
        have hreal : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
        exact le_trans hreal (Nat.floor_le (by linarith))
      exact le_trans h1 ((le_div_iff₀ hd_pos).mpr h2)
    calc
      (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) * (tau d : ℝ)
          ≤ (z / (d : ℝ)) * (tau d : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = z * ((tau d : ℝ) / (d : ℝ)) := by ring
  have hstep4 := (harmonic_and_power_sum_bounds.2.2.2 z hz).2
  calc
    ∑ m ∈ Finset.Icc 1 N, f m
        ≤ ∑ m ∈ Finset.Icc 1 N, (tauK 3 m : ℝ) := hstep1
    _ = ∑ d ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) * (tau d : ℝ) := hstep2
    _ ≤ z * ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) / (d : ℝ) := hstep3
    _ ≤ z * (1 + Real.log z) ^ 2 := mul_le_mul_of_nonneg_left hstep4 (by linarith)

private lemma sum_inv_mul_pred_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  have hformula : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hins : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hins, Finset.sum_insert hnotmem, ih]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
      push_cast
      have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
      rw [hsub]
      field_simp
      ring
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [hformula N hN]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma sum_shiuMult_div_le {f : ℕ → ℝ} (hf : IsShiuMult f)
    {z : ℝ} (hz : 1 ≤ z) (q : ℕ) :
    ∑ a' ∈ (Finset.Icc 1 (Nat.floor z)).filter (fun a' => Nat.Coprime a' q),
      f a' / (a' : ℝ) ≤ Real.exp 1 * shiuEulerExp f z q := by
  set P := (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q)
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  let g : ℕ → ℝ := fun m => f m / (m : ℝ)
  have hg_nonneg : ∀ m : ℕ, 0 < m → 0 ≤ g m := fun m _ =>
    div_nonneg (hf.nonneg m) (Nat.cast_nonneg m)
  have hg_one : g 1 = 1 := by simp [g, hf.map_one]
  have hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b _ _ hab
    simp only [g, hf.map_mul_of_coprime hab, Nat.cast_mul]
    ring
  have htsum_eq : ∀ p ∈ P, Summable (fun e : ℕ => g (p ^ e)) ∧
      (∑' e : ℕ, g (p ^ e)) = 1 + f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp_prime : Nat.Prime p := hP p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
    have hinv_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have htail_eq : ∀ e : ℕ, g (p ^ (e + 2)) = (p : ℝ)⁻¹ ^ 2 * ((p : ℝ)⁻¹) ^ e := by
      intro e
      simp only [g, hf.prime_pow_eq_one hp_prime (by omega : 2 ≤ e + 2), Nat.cast_pow]
      rw [one_div, ← inv_pow, pow_add, mul_comm]
    have hgeom : Summable (fun e : ℕ => ((p : ℝ)⁻¹) ^ e) :=
      summable_geometric_of_lt_one hinv_nonneg hinv_lt
    have hshift : Summable (fun e : ℕ => g (p ^ (e + 2))) := by
      simpa only [htail_eq] using hgeom.mul_left ((p : ℝ)⁻¹ ^ 2)
    have hsumm : Summable (fun e : ℕ => g (p ^ e)) :=
      (summable_nat_add_iff 2).mp hshift
    refine ⟨hsumm, ?_⟩
    rw [← hsumm.sum_add_tsum_nat_add 2]
    have hfin : ∑ i ∈ Finset.range 2, g (p ^ i) = 1 + f p / (p : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [g, hf.map_one]
    have htail_val : ∑' e : ℕ, g (p ^ (e + 2)) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      simp_rw [htail_eq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hfin, htail_val]
  set A := (Finset.Icc 1 (Nat.floor z)).filter (fun a' => Nat.Coprime a' q)
  have hA_supp : ∀ m ∈ A, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P := by
    intro m hm
    have hm_mem := Finset.mem_filter.mp hm
    have hm_icc := Finset.mem_Icc.mp hm_mem.1
    refine ⟨by omega, fun p hp => ?_⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ Nat.floor z := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hm_icc.2
    have hp_ndvd : ¬ p ∣ q := by
      intro hpq
      have h1 : p ∣ Nat.gcd m q := Nat.dvd_gcd hp_dvd hpq
      rw [hm_mem.2.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime, hp_ndvd⟩
  have hrankin := (rankin_smooth_count P hP).2.2 g hg_nonneg hg_one hg_mul
    (fun p hp => (htsum_eq p hp).1) A hA_supp
  have hprod_le :
      ∏ p ∈ P, (∑' e : ℕ, g (p ^ e)) ≤
        Real.exp (∑ p ∈ P, (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    have hA : ∀ p ∈ P, 0 ≤ ∑' e : ℕ, g (p ^ e) := by
      intro p hp
      rw [(htsum_eq p hp).2]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hf0 : 0 ≤ f p := hf.nonneg p
      positivity
    have hB : ∀ p ∈ P, (∑' e : ℕ, g (p ^ e)) ≤
        Real.exp (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      rw [(htsum_eq p hp).2]
      have h := Real.add_one_le_exp (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
      linarith
    first
    | exact prod_le_prod_aux (fun p hp => ⟨hA p hp, hB p hp⟩)
    | exact Finset.prod_le_prod' (fun p hp => hB p hp)
    | exact Finset.prod_le_prod' hA hB
    | exact Finset.prod_le_prod' hB hA
  have htail_sum : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 2 (Nat.floor z) := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hp_mem.2.1.two_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem.1)⟩
    calc
      ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ n ∈ Finset.Icc 2 (Nat.floor z), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_)
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            positivity
      _ ≤ 1 := sum_inv_mul_pred_le_one (Nat.floor z)
  calc
    ∑ a' ∈ A, f a' / (a' : ℝ)
        ≤ ∏ p ∈ P, (∑' e : ℕ, g (p ^ e)) := hrankin
    _ ≤ Real.exp (∑ p ∈ P, (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := hprod_le
    _ = Real.exp (∑ p ∈ P, f p / (p : ℝ)) *
          Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.sum_add_distrib, Real.exp_add]
    _ = shiuEulerExp f z q * Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := rfl
    _ ≤ shiuEulerExp f z q * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail_sum) (Real.exp_pos _).le
    _ = Real.exp 1 * shiuEulerExp f z q := mul_comm _ _

private lemma shiuSplitB_primeFactors_card_le {x z₁ : ℝ} {b : ℕ}
    (hx : 1 < x) (hz₁_ge : x ^ (1 / 160 : ℝ) ≤ z₁)
    (hb1 : 1 ≤ b) (hbx : (b : ℝ) ≤ x)
    (hmin : (Nat.floor z₁ : WithTop ℕ) < minPrimeFac b) :
    b.primeFactors.card ≤ 159 := by
  by_contra hlt
  have hlt : 160 ≤ b.primeFactors.card := by omega
  have hne : b.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hb_ne1 : b ≠ 1 := by
    intro h1
    rw [h1] at hne
    simp at hne
  have hmin' : Nat.floor z₁ < b.minFac := by
    unfold minPrimeFac at hmin
    rw [if_neg hb_ne1] at hmin
    exact WithTop.coe_lt_coe.mp hmin
  have h1_le_rpow : 1 ≤ x ^ (1 / 160 : ℝ) := Real.one_le_rpow hx.le (by norm_num)
  have hz₁_ge1 : 1 ≤ z₁ := le_trans h1_le_rpow hz₁_ge
  have hprod_lt : z₁ ^ b.primeFactors.card < ∏ p ∈ b.primeFactors, (p : ℝ) := by
    have hlt1 : z₁ < ((Nat.floor z₁ + 1 : ℕ) : ℝ) :=
      (Nat.floor_lt (by linarith : (0 : ℝ) ≤ z₁)).mp (by omega)
    have hne0 : b.primeFactors.card ≠ 0 := by omega
    have hpow : z₁ ^ b.primeFactors.card <
        ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ b.primeFactors.card := by
      have hzpos : (0 : ℝ) < z₁ := by linarith
      first
      | have hcardpos : (0 : ℝ) < ((b.primeFactors.card : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hne0)
        rw [← Real.rpow_natCast]
        exact Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ z₁) hlt1 hcardpos
      | have hmono : ∀ k : ℕ,
            z₁ ^ (k + 1) < ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1) := by
          intro k
          induction k with
          | zero => simpa using hlt1
          | succ k ih =>
            have hBpos : (0 : ℝ) < ((Nat.floor z₁ + 1 : ℕ) : ℝ) := by linarith
            have h1 : z₁ ^ (k + 1) * z₁ <
                ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1) * z₁ :=
              mul_lt_mul_of_pos_right ih hzpos
            have h2 : ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1) * z₁ <
                ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1) *
                  ((Nat.floor z₁ + 1 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left hlt1 (pow_pos hBpos (k + 1))
            calc
              z₁ ^ (k + 1 + 1) = z₁ ^ (k + 1) * z₁ := pow_succ z₁ (k + 1)
              _ < ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1) * z₁ := h1
              _ < ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1) *
                    ((Nat.floor z₁ + 1 : ℕ) : ℝ) := h2
              _ = ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ (k + 1 + 1) :=
                (pow_succ ((Nat.floor z₁ + 1 : ℕ) : ℝ) (k + 1)).symm
        rcases Nat.exists_eq_succ_of_ne_zero hne0 with ⟨k, hk⟩
        rw [hk]
        exact hmono k
      | exact pow_lt_pow_left₀ hlt1 hzpos.le hne0
      | exact pow_lt_pow_left₀ hlt1 hzpos.le (by omega : 0 < b.primeFactors.card)
      | haveI : NeZero (b.primeFactors.card) := ⟨hne0⟩
        exact pow_lt_pow_left₀ hlt1 hzpos.le
      | exact pow_lt_pow_left₀ hzpos.le hlt1 (by omega : 0 < b.primeFactors.card)
    have hconst : ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ b.primeFactors.card =
        ∏ _p ∈ b.primeFactors, ((Nat.floor z₁ + 1 : ℕ) : ℝ) := by
      rw [Finset.prod_const]
    have hcle : ∏ _p ∈ b.primeFactors, ((Nat.floor z₁ + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ b.primeFactors, (p : ℝ) := by
      refine prod_le_prod_aux (fun p hp => ⟨?_, ?_⟩)
      · positivity
      · have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hmin_le : b.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd
        have hnat : Nat.floor z₁ + 1 ≤ p := by omega
        exact_mod_cast hnat
    calc
      z₁ ^ b.primeFactors.card
          < ((Nat.floor z₁ + 1 : ℕ) : ℝ) ^ b.primeFactors.card := hpow
      _ = ∏ _p ∈ b.primeFactors, ((Nat.floor z₁ + 1 : ℕ) : ℝ) := hconst
      _ ≤ ∏ p ∈ b.primeFactors, (p : ℝ) := hcle
  have hprod_le_b : ∏ p ∈ b.primeFactors, (p : ℝ) ≤ (b : ℝ) := by
    have hnat : ∏ p ∈ b.primeFactors, p ≤ b := by
      calc
        ∏ p ∈ b.primeFactors, p
            ≤ ∏ p ∈ b.primeFactors, p ^ b.factorization p := by
              refine Finset.prod_le_prod' (fun p hp => ?_)
              have hp_prime := Nat.prime_of_mem_primeFactors hp
              have hfac : 1 ≤ b.factorization p :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization b ▸ hp))
              calc
                p = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ b.factorization p := Nat.pow_le_pow_right hp_prime.pos hfac
        _ = b := prod_primeFactors_pow_factorization (by omega)
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have hx_le : x ≤ z₁ ^ b.primeFactors.card := by
    calc
      x = x ^ ((1 / 160 : ℝ) * (160 : ℝ)) := by norm_num
      _ = (x ^ (1 / 160 : ℝ)) ^ (160 : ℕ) := by
            rw [Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
      _ ≤ z₁ ^ (160 : ℕ) := pow_le_pow_left₀ (by linarith) hz₁_ge 160
      _ ≤ z₁ ^ b.primeFactors.card := pow_le_pow_right₀ hz₁_ge1 hlt
  linarith

private lemma shiuSplitB_coprime_prod {z₁ : ℝ} {b q : ℕ}
    (hmin : (Nat.floor z₁ : WithTop ℕ) < minPrimeFac b) :
    Nat.Coprime b
      (∏ p ∈ (Finset.Iic (Nat.floor z₁)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), p) := by
  by_cases hb1 : b = 1
  · rw [hb1]; exact Nat.coprime_one_left _
  · have hmin' : Nat.floor z₁ < b.minFac := by
      unfold minPrimeFac at hmin
      rw [if_neg hb1] at hmin
      exact WithTop.coe_lt_coe.mp hmin
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : Nat.Prime p := hp_mem.2.1
    have hp_le : p ≤ Nat.floor z₁ := Finset.mem_Iic.mp hp_mem.1
    rw [Nat.coprime_comm]
    refine hp_prime.coprime_iff_not_dvd.mpr (fun hpdvd => ?_)
    have := Nat.minFac_le_of_dvd hp_prime.two_le hpdvd
    omega

theorem shiu_class_I :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ) (q : ℕ) (a : ℤ) (z z₁ : ℝ) (f : ℕ → ℝ),
        Real.exp ((2 : ℝ) ^ 95) ≤ x →
        x ^ (1 / 2 : ℝ) ≤ y →
        y ≤ x →
        1 ≤ q →
        (q : ℝ) ≤ y ^ (3 / 4 : ℝ) →
        Int.gcd a (q : ℤ) = 1 →
        z = (y / (q : ℝ)) ^ (1 / 10 : ℝ) →
        z₁ = z ^ (1 / 2 : ℝ) →
        IsShiuMult f →
        (∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
            (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
              (Nat.floor z₁ : WithTop ℕ) < minPrimeFac (shiuSplitB z n)),
          f n) ≤
          C * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
  refine ⟨(3 : ℝ) ^ 159 * (160 * Real.exp 1 + 24000), by positivity, ?_⟩
  intro x y q a z z₁ f hx hxy_lo hxy_hi hq1 hq_hi haq hz hz₁ hf
  -- Basic positivity and log / parameter bounds
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : (2 : ℝ) ^ 95 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ 95 := by norm_num
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_gt1 : 1 < x := by
    have : Real.exp 0 < Real.exp ((2 : ℝ) ^ 95) := Real.exp_lt_exp.mpr (by positivity)
    rw [Real.exp_zero] at this
    linarith
  have hy_ge1 : 1 ≤ y := le_trans (Real.one_le_rpow hx_gt1.le (by norm_num)) hxy_lo
  have hy_pos : 0 < y := by linarith
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hyq_ge : x ^ (1 / 8 : ℝ) ≤ y / (q : ℝ) := by
    calc
      x ^ (1 / 8 : ℝ) = (x ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hx_pos.le]; norm_num
      _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx_pos _).le hxy_lo (by norm_num)
      _ = y / y ^ (3 / 4 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hy_pos _).ne', ← Real.rpow_add hy_pos,
          show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      _ ≤ y / (q : ℝ) := div_le_div_of_nonneg_left hy_pos.le hq_pos hq_hi
  have hyq_pos : 0 < y / (q : ℝ) := by positivity
  have hyq_ge1 : 1 ≤ y / (q : ℝ) := le_trans (Real.one_le_rpow hx_gt1.le (by norm_num)) hyq_ge
  have hz_ge : x ^ (1 / 80 : ℝ) ≤ z := by
    rw [hz]
    calc
      x ^ (1 / 80 : ℝ) = (x ^ (1 / 8 : ℝ)) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_mul hx_pos.le]; norm_num
      _ ≤ (y / (q : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hx_pos _).le hyq_ge (by norm_num)
  have hz_ge1 : 1 ≤ z := le_trans (Real.one_le_rpow hx_gt1.le (by norm_num)) hz_ge
  have hz_pos : 0 < z := by linarith
  have hz₁_ge : x ^ (1 / 160 : ℝ) ≤ z₁ := by
    rw [hz₁]
    calc
      x ^ (1 / 160 : ℝ) = (x ^ (1 / 80 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hx_pos.le]; norm_num
      _ ≤ z ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hx_pos _).le hz_ge (by norm_num)
  have hz₁_ge2 : 2 ≤ z₁ := by
    have h1 : Real.exp 1 ≤ x ^ (1 / 160 : ℝ) := by
      calc
        Real.exp 1 ≤ Real.exp ((2 : ℝ) ^ 95 * (1 / 160 : ℝ)) :=
          Real.exp_le_exp.mpr (by norm_num)
        _ = (Real.exp ((2 : ℝ) ^ 95)) ^ (1 / 160 : ℝ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        _ ≤ x ^ (1 / 160 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hx (by norm_num)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hz₁_pos : 0 < z₁ := by linarith
  have hz₁_sq : z₁ ^ 2 = z := by
    rw [hz₁, ← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    norm_num
  have hlogz₁_ge : Real.log x / 160 ≤ Real.log z₁ := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hz₁_ge
    rw [Real.log_rpow hx_pos] at h
    linarith
  have hlogz₁_pos : 0 < Real.log z₁ := by linarith
  -- Set up S_I and A
  set S_I := (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
      (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        (Nat.floor z₁ : WithTop ℕ) < minPrimeFac (shiuSplitB z n))
  set A := (Finset.Icc 1 (Nat.floor z)).filter (fun a' => Nat.Coprime a' q)
  have hcop_nq : ∀ n ∈ S_I, Nat.Coprime n q := by
    intro n hn
    have hmod : (n : ℤ) ≡ a [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hn).2.1
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd_q_sub : (q : ℤ) ∣ (a - (n : ℤ)) := Int.modEq_iff_dvd.mp hmod
    set d := Nat.gcd n q
    have hd_n : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n q)
    have hd_q : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right n q)
    have hd_a : (d : ℤ) ∣ a := by
      have h1 : (d : ℤ) ∣ (a - (n : ℤ)) := dvd_trans hd_q hdvd_q_sub
      have h2 := dvd_add h1 hd_n
      simpa using h2
    have hd_gcd : d ∣ Int.gcd a (q : ℤ) := Int.dvd_gcd hd_a hd_q
    rw [haq] at hd_gcd
    exact Nat.dvd_one.mp hd_gcd
  have hmaps : ∀ n ∈ S_I, shiuSplitA z n ∈ A := by
    intro n hn
    have hn_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn1 : 1 ≤ n := by omega
    have hsp := shiuSplit_props z hz_ge1 hn1
    have ha_dvd : shiuSplitA z n ∣ n := ⟨shiuSplitB z n, hsp.2.2.2.1.symm⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsp.1, hsp.2.1⟩, (hcop_nq n hn).coprime_dvd_left ha_dvd⟩
  -- Group by a' = shiuSplitA z n and apply Selberg sieve on each fiber
  have hfiber_bound : ∀ a' ∈ A,
      ∑ n ∈ S_I.filter (fun n => shiuSplitA z n = a'), f n ≤
        (3 : ℝ) ^ 159 * (160 * y / ((Nat.totient q : ℝ) * Real.log x) * (f a' / (a' : ℝ)) +
          z * f a') := by
    intro a' ha'
    have ha'_mem := Finset.mem_filter.mp ha'
    have ha'1 : 1 ≤ a' := (Finset.mem_Icc.mp ha'_mem.1).1
    have ha'_cop : Nat.Coprime a' q := ha'_mem.2
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha'1
    have hterm_le : ∀ n ∈ S_I.filter (fun n => shiuSplitA z n = a'),
        f n ≤ (3 : ℝ) ^ 159 * f a' := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_SI := hn_mem.1
      have hA_eq : shiuSplitA z n = a' := hn_mem.2
      have hn_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_SI).1
      have hn1 : 1 ≤ n := by omega
      have hsp := shiuSplit_props z hz_ge1 hn1
      have hfn : f n = f a' * f (shiuSplitB z n) := by
        calc
          f n = f (shiuSplitA z n * shiuSplitB z n) := by rw [hsp.2.2.2.1]
          _ = f (shiuSplitA z n) * f (shiuSplitB z n) := hf.map_mul_of_coprime hsp.2.2.2.2
          _ = f a' * f (shiuSplitB z n) := by rw [hA_eq]
      have hbx : (shiuSplitB z n : ℝ) ≤ x := by
        have hb_le_n : shiuSplitB z n ≤ n := by
          calc
            shiuSplitB z n = 1 * shiuSplitB z n := (one_mul _).symm
            _ ≤ shiuSplitA z n * shiuSplitB z n := Nat.mul_le_mul_right _ hsp.1
            _ = n := hsp.2.2.2.1
        have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hn_ioc.2
        exact le_trans (by exact_mod_cast hb_le_n) hn_le_x
      have hcard_le : (shiuSplitB z n).primeFactors.card ≤ 159 :=
        shiuSplitB_primeFactors_card_le hx_gt1 hz₁_ge hsp.2.2.1 hbx
          (Finset.mem_filter.mp hn_SI).2.2
      have hfb_le : f (shiuSplitB z n) ≤ (3 : ℝ) ^ 159 :=
        le_trans (shiuMult_le_three_pow_smallOmega hf hsp.2.2.1)
          (pow_le_pow_right₀ (by norm_num) hcard_le)
      rw [hfn]
      calc
        f a' * f (shiuSplitB z n) ≤ f a' * (3 : ℝ) ^ 159 :=
          mul_le_mul_of_nonneg_left hfb_le (hf.nonneg a')
        _ = (3 : ℝ) ^ 159 * f a' := mul_comm _ _
    have hsum_le_card :
        ∑ n ∈ S_I.filter (fun n => shiuSplitA z n = a'), f n ≤
          ((S_I.filter (fun n => shiuSplitA z n = a')).card : ℝ) * ((3 : ℝ) ^ 159 * f a') := by
      calc
        ∑ n ∈ S_I.filter (fun n => shiuSplitA z n = a'), f n
            ≤ ∑ _n ∈ S_I.filter (fun n => shiuSplitA z n = a'), ((3 : ℝ) ^ 159 * f a') :=
              Finset.sum_le_sum hterm_le
        _ = ((S_I.filter (fun n => shiuSplitA z n = a')).card : ℝ) * ((3 : ℝ) ^ 159 * f a') := by
              rw [Finset.sum_const, nsmul_eq_mul]
    -- Bound the fiber cardinality via selberg_sieve_upper
    set U := (x - y) / (a' : ℝ)
    set V := y / (a' : ℝ)
    set b₀ : ℤ := a * Nat.gcdA a' q
    set T := (Finset.Ioc (Int.floor U) (Int.floor (U + V))).filter
      (fun b : ℤ =>
        b ≡ b₀ [ZMOD (q : ℤ)] ∧
        Nat.Coprime b.natAbs
          (∏ p ∈ (Finset.Iic (Nat.floor z₁)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), p))
    have hcard_le_T : (S_I.filter (fun n => shiuSplitA z n = a')).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun n => (shiuSplitB z n : ℤ)) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter] at hn
        have hn_SI := hn.1
        have hA_eq : shiuSplitA z n = a' := hn.2
        have hn_flt := Finset.mem_filter.mp hn_SI
        have hn_ioc := Finset.mem_Ioc.mp hn_flt.1
        have hn1 : 1 ≤ n := by omega
        have hsp := shiuSplit_props z hz_ge1 hn1
        have hmul_eq : a' * shiuSplitB z n = n := by rw [← hA_eq]; exact hsp.2.2.2.1
        have hlt_xmy : x - y < (n : ℝ) := (Nat.floor_lt (sub_nonneg.mpr hxy_hi)).mp hn_ioc.1
        have hle_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hn_ioc.2
        have hn_real : (n : ℝ) = (shiuSplitB z n : ℝ) * (a' : ℝ) := by
          calc
            (n : ℝ) = ((a' * shiuSplitB z n : ℕ) : ℝ) := by rw [hmul_eq]
            _ = (shiuSplitB z n : ℝ) * (a' : ℝ) := by rw [Nat.cast_mul, mul_comm]
        have hb_real_lo : U < ((shiuSplitB z n : ℤ) : ℝ) := by
          simp only [U, Int.cast_natCast]
          rw [div_lt_iff₀ ha'_pos]
          linarith
        have hb_real_hi : ((shiuSplitB z n : ℤ) : ℝ) ≤ U + V := by
          simp only [U, V, Int.cast_natCast]
          have hUV : (x - y) / (a' : ℝ) + y / (a' : ℝ) = x / (a' : ℝ) := by ring
          rw [hUV, le_div_iff₀ ha'_pos]
          linarith
        have hb_ioc : (shiuSplitB z n : ℤ) ∈ Finset.Ioc (Int.floor U) (Int.floor (U + V)) :=
          Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr hb_real_lo, Int.le_floor.mpr hb_real_hi⟩
        have hb_mod : (shiuSplitB z n : ℤ) ≡ b₀ [ZMOD (q : ℤ)] := by
          have hbez : (1 : ℤ) = (a' : ℤ) * Nat.gcdA a' q + (q : ℤ) * Nat.gcdB a' q := by
            have h := Nat.gcd_eq_gcd_ab a' q
            rw [ha'_cop.gcd_eq_one] at h
            exact_mod_cast h
          have hmod_n : (a' : ℤ) * (shiuSplitB z n : ℤ) ≡ a [ZMOD (q : ℤ)] := by
            have : ((a' : ℤ) * (shiuSplitB z n : ℤ)) = (n : ℤ) := by exact_mod_cast hmul_eq
            rw [this]
            exact hn_flt.2.1
          have hmod1 : (shiuSplitB z n : ℤ) ≡
              ((a' : ℤ) * (shiuSplitB z n : ℤ)) * Nat.gcdA a' q [ZMOD (q : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-(shiuSplitB z n : ℤ) * Nat.gcdB a' q, ?_⟩
            have hsub : (a' : ℤ) * Nat.gcdA a' q - 1 = -(q : ℤ) * Nat.gcdB a' q := by linarith
            calc
              (a' : ℤ) * (shiuSplitB z n : ℤ) * Nat.gcdA a' q - (shiuSplitB z n : ℤ)
                  = (shiuSplitB z n : ℤ) * ((a' : ℤ) * Nat.gcdA a' q - 1) := by ring
              _ = (shiuSplitB z n : ℤ) * (-(q : ℤ) * Nat.gcdB a' q) := by rw [hsub]
              _ = (q : ℤ) * (-(shiuSplitB z n : ℤ) * Nat.gcdB a' q) := by ring
          exact hmod1.trans (hmod_n.mul_right (Nat.gcdA a' q))
        have hb_cop : Nat.Coprime (shiuSplitB z n : ℤ).natAbs
            (∏ p ∈ (Finset.Iic (Nat.floor z₁)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), p) := by
          simpa using shiuSplitB_coprime_prod hn_flt.2.2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hb_ioc, hb_mod, hb_cop⟩)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have hn₁_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁.1).1
        have hn₂_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂.1).1
        have hsp₁ := shiuSplit_props z hz_ge1 (by omega : 1 ≤ n₁)
        have hsp₂ := shiuSplit_props z hz_ge1 (by omega : 1 ≤ n₂)
        have hbeq : shiuSplitB z n₁ = shiuSplitB z n₂ := Int.ofNat.inj heq
        calc
          n₁ = shiuSplitA z n₁ * shiuSplitB z n₁ := hsp₁.2.2.2.1.symm
          _ = a' * shiuSplitB z n₂ := by rw [hn₁.2, hbeq]
          _ = shiuSplitA z n₂ * shiuSplitB z n₂ := by rw [hn₂.2]
          _ = n₂ := hsp₂.2.2.2.1
    have hsieve : (T.card : ℝ) ≤
        160 * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) + z := by
      have hsel := selberg_sieve_upper U V (by positivity) q hq1 b₀ z₁ hz₁_ge2
      have hmain : V / ((Nat.totient q : ℝ) * Real.log z₁) ≤
          160 * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) := by
        simp only [V]
        rw [div_div]
        have h1 : (a' : ℝ) * ((Nat.totient q : ℝ) * (Real.log x / 160)) ≤
            (a' : ℝ) * ((Nat.totient q : ℝ) * Real.log z₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogz₁_ge hphi_pos.le) ha'_pos.le
        calc
          y / ((a' : ℝ) * ((Nat.totient q : ℝ) * Real.log z₁))
              ≤ y / ((a' : ℝ) * ((Nat.totient q : ℝ) * (Real.log x / 160))) :=
                div_le_div_of_nonneg_left hy_pos.le (by positivity) h1
          _ = 160 * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) := by
                field_simp
      linarith [hsel, hz₁_sq]
    have hcard_real : ((S_I.filter (fun n => shiuSplitA z n = a')).card : ℝ) ≤
        160 * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) + z :=
      le_trans (by exact_mod_cast hcard_le_T) hsieve
    calc
      ∑ n ∈ S_I.filter (fun n => shiuSplitA z n = a'), f n
          ≤ ((S_I.filter (fun n => shiuSplitA z n = a')).card : ℝ) * ((3 : ℝ) ^ 159 * f a') :=
            hsum_le_card
      _ ≤ (160 * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) + z) *
            ((3 : ℝ) ^ 159 * f a') :=
            mul_le_mul_of_nonneg_right hcard_real (mul_nonneg (by positivity) (hf.nonneg a'))
      _ = (3 : ℝ) ^ 159 *
            (160 * y / ((Nat.totient q : ℝ) * Real.log x) * (f a' / (a' : ℝ)) + z * f a') := by
            ring
  -- Sum over a' ∈ A
  have htotal : ∑ n ∈ S_I, f n ≤
      (3 : ℝ) ^ 159 * (160 * y / ((Nat.totient q : ℝ) * Real.log x) *
        (∑ a' ∈ A, f a' / (a' : ℝ)) + z * (∑ a' ∈ A, f a')) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      ∑ a' ∈ A, ∑ n ∈ S_I.filter (fun n => shiuSplitA z n = a'), f n
          ≤ ∑ a' ∈ A, (3 : ℝ) ^ 159 *
              (160 * y / ((Nat.totient q : ℝ) * Real.log x) * (f a' / (a' : ℝ)) + z * f a') :=
            Finset.sum_le_sum hfiber_bound
      _ = (3 : ℝ) ^ 159 * (160 * y / ((Nat.totient q : ℝ) * Real.log x) *
            (∑ a' ∈ A, f a' / (a' : ℝ)) + z * (∑ a' ∈ A, f a')) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Bound the main sum and the remainder sum
  have hmain_sum : ∑ a' ∈ A, f a' / (a' : ℝ) ≤ Real.exp 1 * shiuEulerExp f z q :=
    sum_shiuMult_div_le hf hz_ge1 q
  have hrem_sum : ∑ a' ∈ A, f a' ≤ z * (1 + Real.log z) ^ 2 := by
    calc
      ∑ a' ∈ A, f a' ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor z), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => hf.nonneg m)
      _ ≤ z * (1 + Real.log z) ^ 2 := sum_shiuMult_le hf hz_ge1
  -- Compare z^2 * (1 + log z)^2 against 24000 * (y / (φ(q) * log x)) * E_f(z, q)
  have hE_ge1 : 1 ≤ shiuEulerExp f z q := by
    unfold shiuEulerExp
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    refine Finset.sum_nonneg (fun p _ => div_nonneg (hf.nonneg p) (Nat.cast_nonneg p))
  have hrem_bound : z * (z * (1 + Real.log z) ^ 2) ≤
      24000 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
    have hz_le_x : z ≤ x := by
      rw [hz]
      have hyq_le_x : y / (q : ℝ) ≤ x := by
        calc
          y / (q : ℝ) ≤ y / 1 := div_le_div_of_nonneg_left hy_pos.le (by norm_num) hq_ge1
          _ = y := div_one y
          _ ≤ x := hxy_hi
      calc
        (y / (q : ℝ)) ^ (1 / 10 : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hyq_pos.le hyq_le_x (by norm_num)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num)
        _ = x := Real.rpow_one x
    have hlogz_le : Real.log z ≤ Real.log x := Real.log_le_log hz_pos hz_le_x
    have hlogz_nonneg : 0 ≤ Real.log z := Real.log_nonneg hz_ge1
    have h1logz : (1 + Real.log z) ^ 2 * Real.log x ≤ 4 * (Real.log x) ^ 3 := by
      have h1 : 1 + Real.log z ≤ 2 * Real.log x := by linarith
      have h2 : (1 + Real.log z) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      calc
        (1 + Real.log z) ^ 2 * Real.log x ≤ (2 * Real.log x) ^ 2 * Real.log x :=
          mul_le_mul_of_nonneg_right h2 hlogx_pos.le
        _ = 4 * (Real.log x) ^ 3 := by ring
    have hz8_ge : (Real.log x) ^ 3 / 6000 ≤ z ^ 8 := by
      set t := Real.log x / 10
      have ht_nonneg : 0 ≤ t := by positivity
      have hexp_ge : t ^ 3 / 6 ≤ Real.exp t := by
        have hsum := Real.sum_le_exp_of_nonneg ht_nonneg 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        linarith
      have hz8_exp : Real.exp t ≤ z ^ 8 := by
        calc
          Real.exp t = x ^ (1 / 10 : ℝ) := by
            rw [Real.rpow_def_of_pos hx_pos]
            congr 1
            simp only [t]
            ring
          _ = (x ^ (1 / 80 : ℝ)) ^ (8 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
            norm_num
          _ ≤ z ^ 8 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hx_pos _).le hz_ge 8
      have ht3 : (Real.log x) ^ 3 / 6000 = t ^ 3 / 6 := by simp only [t]; ring
      linarith
    have hz10_eq : z ^ 10 = y / (q : ℝ) := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hyq_pos.le]
      norm_num
    have hpoly : z ^ 2 * (1 + Real.log z) ^ 2 * Real.log x ≤ 24000 * (y / (q : ℝ)) := by
      have h1 : (1 + Real.log z) ^ 2 * Real.log x ≤ 24000 * z ^ 8 := by linarith
      calc
        z ^ 2 * (1 + Real.log z) ^ 2 * Real.log x
            = z ^ 2 * ((1 + Real.log z) ^ 2 * Real.log x) := by ring
        _ ≤ z ^ 2 * (24000 * z ^ 8) := mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
        _ = 24000 * z ^ 10 := by ring
        _ = 24000 * (y / (q : ℝ)) := by rw [hz10_eq]
    have hdiv_log : z * (z * (1 + Real.log z) ^ 2) ≤ 24000 * (y / ((q : ℝ) * Real.log x)) := by
      have hrew : z * (z * (1 + Real.log z) ^ 2) = z ^ 2 * (1 + Real.log z) ^ 2 := by ring
      rw [hrew]
      have hrew2 : 24000 * (y / ((q : ℝ) * Real.log x)) = (24000 * (y / (q : ℝ))) / Real.log x := by
        ring
      rw [hrew2, le_div_iff₀ hlogx_pos]
      exact hpoly
    have hphi_div : y / ((q : ℝ) * Real.log x) ≤ y / ((Nat.totient q : ℝ) * Real.log x) :=
      div_le_div_of_nonneg_left hy_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right hphi_le hlogx_pos.le)
    calc
      z * (z * (1 + Real.log z) ^ 2)
          ≤ 24000 * (y / ((q : ℝ) * Real.log x)) := hdiv_log
      _ ≤ 24000 * (y / ((Nat.totient q : ℝ) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hphi_div (by norm_num)
      _ = 24000 * (y / ((Nat.totient q : ℝ) * Real.log x)) * 1 := (mul_one _).symm
      _ ≤ 24000 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q :=
          mul_le_mul_of_nonneg_left hE_ge1 (by positivity)
  -- Final assembly
  have h1 : 160 * y / ((Nat.totient q : ℝ) * Real.log x) * (∑ a' ∈ A, f a' / (a' : ℝ)) ≤
      160 * Real.exp 1 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
    calc
      160 * y / ((Nat.totient q : ℝ) * Real.log x) * (∑ a' ∈ A, f a' / (a' : ℝ))
          ≤ 160 * y / ((Nat.totient q : ℝ) * Real.log x) * (Real.exp 1 * shiuEulerExp f z q) :=
            mul_le_mul_of_nonneg_left hmain_sum (by positivity)
      _ = 160 * Real.exp 1 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
            ring
  have h2 : z * (∑ a' ∈ A, f a') ≤
      24000 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q :=
    le_trans (mul_le_mul_of_nonneg_left hrem_sum hz_pos.le) hrem_bound
  calc
    ∑ n ∈ S_I, f n
        ≤ (3 : ℝ) ^ 159 * (160 * y / ((Nat.totient q : ℝ) * Real.log x) *
            (∑ a' ∈ A, f a' / (a' : ℝ)) + z * (∑ a' ∈ A, f a')) := htotal
    _ ≤ (3 : ℝ) ^ 159 *
          (160 * Real.exp 1 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q +
           24000 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = (3 : ℝ) ^ 159 * (160 * Real.exp 1 + 24000) *
          (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by ring

end Cl3SecondMoment
end
