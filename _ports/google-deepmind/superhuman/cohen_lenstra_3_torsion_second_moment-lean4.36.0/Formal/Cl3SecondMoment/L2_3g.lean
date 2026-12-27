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
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L1_rankin_smooth
import Formal.Cl3SecondMoment.L1_mertens_explicit
import Formal.Cl3SecondMoment.L2_3b
import Formal.Cl3SecondMoment.L2_3c

set_option autoImplicit false
set_option maxRecDepth 10000
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma coprime_of_modEq_and_coprime {n q : ℕ} {a : ℤ}
    (hcong : (n : ℤ) ≡ a [ZMOD (q : ℤ)]) (haq : Nat.Coprime a.natAbs q) :
    Nat.Coprime n q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd n q
  have hdn : d ∣ n := Nat.gcd_dvd_left n q
  have hdq : d ∣ q := Nat.gcd_dvd_right n q
  have hqdvd : (q : ℤ) ∣ a - (n : ℤ) := Int.modEq_iff_dvd.mp hcong
  have hddvd_sub : (d : ℤ) ∣ a - (n : ℤ) := dvd_trans (Int.ofNat_dvd.mpr hdq) hqdvd
  have hddvd_n : (d : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hdn
  have hddvd_a : (d : ℤ) ∣ a := by
    have := dvd_add hddvd_sub hddvd_n
    simpa using this
  have hda : d ∣ a.natAbs := Int.natCast_dvd.mp hddvd_a
  exact Nat.eq_one_of_dvd_one (haq ▸ Nat.dvd_gcd hda hdq)

private lemma tau_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    tau (m * n) = tau m * tau n := by
  have htau : ∀ k : ℕ, tau k = ArithmeticFunction.sigma 0 k := by
    intro k
    simp [tau, ArithmeticFunction.sigma_apply]
  rw [htau, htau, htau]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hmn

private lemma mult_prod_prime_pow (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hgmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) :
    g (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, g (p ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hg1]
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ r ∈ s, Nat.Prime r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (p ^ e p) (∏ r ∈ s, r ^ e r) := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun r hr => ?_)
      refine Nat.Coprime.pow_right _ ?_
      exact (Nat.coprime_primes hp_prime (hs_prime r hr)).mpr (fun h => hp (h ▸ hr))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, hgmul hcop, ih hs_prime]

private lemma prod_primeFactors_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma prod_nonneg_aux {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_aux {s : Finset ℕ} {f g : ℕ → ℝ}
    (h₀ : ∀ i ∈ s, 0 ≤ f i) (h₁ : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h₀ a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ g a := h₁ a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      prod_nonneg_aux fun i hi => h₀ i (Finset.mem_insert_of_mem hi)
    have ih' : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h₀ i (Finset.mem_insert_of_mem hi))
         (fun i hi => h₁ i (Finset.mem_insert_of_mem hi))
    exact le_trans (mul_le_mul_of_nonneg_right ha1 hs0)
      (mul_le_mul_of_nonneg_left ih' (le_trans ha0 ha1))

private lemma shiuMult_le_tau_sq {f : ℕ → ℝ} (hf : IsShiuMult f) {n : ℕ} (hn : n ≠ 0) :
    f n ≤ (tau n : ℝ) ^ 2 := by
  have htau1 : ((tau 1 : ℕ) : ℝ) = 1 := by simp [tau]
  have htaumul : ∀ {a b : ℕ}, Nat.Coprime a b →
      ((tau (a * b) : ℕ) : ℝ) = ((tau a : ℕ) : ℝ) * ((tau b : ℕ) : ℝ) := by
    intro a b hab
    exact_mod_cast tau_mul_of_coprime hab
  have hfn : f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
    conv_lhs => rw [← prod_primeFactors_factorization hn]
    exact mult_prod_prime_pow f hf.map_one hf.map_mul_of_coprime n.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) n.factorization
  have htaun : (tau n : ℝ) = ∏ p ∈ n.primeFactors, (tau (p ^ n.factorization p) : ℝ) := by
    conv_lhs => rw [← prod_primeFactors_factorization hn]
    exact mult_prod_prime_pow (fun k => (tau k : ℝ)) htau1 htaumul n.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) n.factorization
  rw [hfn, htaun, ← Finset.prod_pow]
  refine prod_le_prod_aux (fun p _ => hf.nonneg _) fun p hp => ?_
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hepos : 1 ≤ n.factorization p := by
    have hmem : p ∈ n.factorization.support := by
      rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  by_cases he1 : n.factorization p = 1
  · rw [he1, pow_one]
    have htaup : tau p = 2 := by
      simp [tau, hprime.divisors, Finset.card_pair hprime.ne_one.symm]
    rw [htaup]
    have hfp : f p ≤ 3 := hf.prime_le_three hprime
    norm_num
    linarith only [hfp]
  · have he2 : 2 ≤ n.factorization p := by omega
    rw [hf.prime_pow_eq_one hprime he2]
    have h1mem : 1 ∈ (p ^ n.factorization p).divisors := by
      rw [Nat.mem_divisors]
      exact ⟨one_dvd _, pow_ne_zero _ hprime.ne_zero⟩
    have htau_ge : (1 : ℝ) ≤ (tau (p ^ n.factorization p) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, h1mem⟩
    nlinarith only [htau_ge]

private lemma shiuSmoothPart_mul_rough {n : ℕ} (hn : n ≠ 0) (y : ℕ) :
    shiuSmoothPart n y *
      (∏ p ∈ n.primeFactors.filter (fun p => y < p), p ^ n.factorization p) = n := by
  have hfilt : n.primeFactors.filter (fun p => y < p) =
      n.primeFactors.filter (fun p => ¬ p ≤ y) := by
    refine Finset.filter_congr fun p _ => ?_
    omega
  rw [shiuSmoothPart, hfilt, Finset.prod_filter_mul_prod_filter_not,
    prod_primeFactors_factorization hn]

private lemma shiuSplitA_dvd {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    shiuSplitA z n ∣ n := by
  exact ⟨∏ p ∈ n.primeFactors.filter (fun p => shiuSplitCutoff z n < p), p ^ n.factorization p,
    (shiuSmoothPart_mul_rough hn (shiuSplitCutoff z n)).symm⟩

private lemma shiuSplitB_eq_rough {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    shiuSplitB z n =
      ∏ p ∈ n.primeFactors.filter (fun p => shiuSplitCutoff z n < p), p ^ n.factorization p := by
  have hmul := shiuSmoothPart_mul_rough hn (shiuSplitCutoff z n)
  have ha_pos : 0 < shiuSplitA z n := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [shiuSplitA] at h0
    rw [h0, zero_mul] at hmul
    exact hn hmul.symm
  rw [shiuSplitB]
  exact Nat.div_eq_of_eq_mul_right ha_pos hmul.symm

private lemma prime_dvd_prod_primeFactors_pow {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) {p : ℕ} (hp : Nat.Prime p)
    (hdvd : p ∣ ∏ r ∈ S, r ^ n.factorization r) : p ∈ S := by
  obtain ⟨r, hrS, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors (hS hrS)
  have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
  have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr'
  rwa [heq]

private lemma shiuSplitA_primeFactors_le_of_minPrimeFac_le {z : ℝ} {n k : ℕ}
    (hn : n ≠ 0) (hmin : minPrimeFac (shiuSplitB z n) ≤ (k : WithTop ℕ)) :
    ∀ p ∈ (shiuSplitA z n).primeFactors, p ≤ k := by
  have hb_ne_one : shiuSplitB z n ≠ 1 := by
    intro hb1
    rw [minPrimeFac, if_pos hb1] at hmin
    exact WithTop.coe_ne_top (top_le_iff.mp hmin)
  have hmin_le : (shiuSplitB z n).minFac ≤ k := by
    rw [minPrimeFac, if_neg hb_ne_one] at hmin
    exact WithTop.coe_le_coe.mp hmin
  have hmin_prime : Nat.Prime (shiuSplitB z n).minFac := Nat.minFac_prime hb_ne_one
  have hmin_dvd : (shiuSplitB z n).minFac ∣
      ∏ p ∈ n.primeFactors.filter (fun p => shiuSplitCutoff z n < p), p ^ n.factorization p := by
    rw [← shiuSplitB_eq_rough hn]
    exact Nat.minFac_dvd (shiuSplitB z n)
  have hmin_mem : (shiuSplitB z n).minFac ∈
      n.primeFactors.filter (fun p => shiuSplitCutoff z n < p) :=
    prime_dvd_prod_primeFactors_pow (Finset.filter_subset _ _) hmin_prime hmin_dvd
  have hc_lt : shiuSplitCutoff z n < (shiuSplitB z n).minFac :=
    (Finset.mem_filter.mp hmin_mem).2
  intro p hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ shiuSplitA z n := Nat.dvd_of_mem_primeFactors hp
  have hp_mem : p ∈ n.primeFactors.filter (fun r => r ≤ shiuSplitCutoff z n) :=
    prime_dvd_prod_primeFactors_pow (Finset.filter_subset _ _) hp_prime hp_dvd
  have hp_le_c : p ≤ shiuSplitCutoff z n := (Finset.mem_filter.mp hp_mem).2
  omega

private lemma ap_dvd_card_le {x y : ℝ} {q d : ℕ} {a : ℤ}
    (hxy : 0 ≤ x - y) (hy : 0 < y) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hdq : Nat.Coprime d q) (hdyq : (d : ℝ) ≤ y / (q : ℝ)) :
    ((((Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
        (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).filter
        (fun n : ℕ => d ∣ n)).card : ℝ) ≤
      2 * y / ((q : ℝ) * (d : ℝ)) := by
  set T := ((Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
      (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).filter (fun n : ℕ => d ∣ n)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_posR : (0 : ℝ) < (q : ℝ) * (d : ℝ) := mul_pos hq_pos hd_pos
  by_cases hT : T.Nonempty
  · set n₀ := T.min' hT
    have hn₀_mem : n₀ ∈ T := Finset.min'_mem T hT
    have hn₀_Ioc : n₀ ∈ Finset.Ioc (Nat.floor (x - y)) (Nat.floor x) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀_mem).1).1
    have hn₀_cong : (n₀ : ℤ) ≡ a [ZMOD (q : ℤ)] :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀_mem).1).2
    have hn₀_dvd : d ∣ n₀ := (Finset.mem_filter.mp hn₀_mem).2
    have hL_lt_n₀ : Nat.floor (x - y) + 1 ≤ n₀ := (Finset.mem_Ioc.mp hn₀_Ioc).1
    have hdiv_sub : ∀ n ∈ T, q * d ∣ n - n₀ := by
      intro n hn
      have hn_ge : n₀ ≤ n := Finset.min'_le T n hn
      have hn_cong : (n : ℤ) ≡ a [ZMOD (q : ℤ)] :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hn_dvd : d ∣ n := (Finset.mem_filter.mp hn).2
      have hqdvd : q ∣ n - n₀ := by
        have h1 : (q : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) :=
          Int.modEq_iff_dvd.mp (hn_cong.trans hn₀_cong.symm).symm
        have h2 : (n : ℤ) - (n₀ : ℤ) = ((n - n₀ : ℕ) : ℤ) := by omega
        rw [h2] at h1
        exact Int.ofNat_dvd.mp h1
      have hddvd : d ∣ n - n₀ := Nat.dvd_sub hn_dvd hn₀_dvd
      exact hdq.symm.mul_dvd_of_dvd_of_dvd hqdvd hddvd
    set N := Nat.floor (y / ((q : ℝ) * (d : ℝ))) + 1
    have hcard_le : T.card ≤ N := by
      have hinj : Set.InjOn (fun n => (n - n₀) / (q * d)) (T : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 : n₀ ≤ n₁ := Finset.min'_le T n₁ hn₁
        have h2 : n₀ ≤ n₂ := Finset.min'_le T n₂ hn₂
        have hd1 := hdiv_sub n₁ hn₁
        have hd2 := hdiv_sub n₂ hn₂
        have hsub : n₁ - n₀ = n₂ - n₀ := by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        omega
      have hmaps : Set.MapsTo (fun n => (n - n₀) / (q * d)) (T : Set ℕ)
          (Finset.range N : Set ℕ) := by
        intro n hn
        simp only [Finset.mem_coe, Finset.mem_range]
        have hn_ge : n₀ ≤ n := Finset.min'_le T n hn
        have hn_le : n ≤ Nat.floor x :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
        have hmul : (q * d) * ((n - n₀) / (q * d)) = n - n₀ :=
          Nat.mul_div_cancel' (hdiv_sub n hn)
        have hx_ge0 : 0 ≤ x := by linarith only [hxy, hy]
        have hR_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_ge0
        have hL_gt : x - y < (Nat.floor (x - y) : ℝ) + 1 := Nat.lt_floor_add_one (x - y)
        have hquot_lt : (((n - n₀) / (q * d) : ℕ) : ℝ) < y / ((q : ℝ) * (d : ℝ)) := by
          rw [lt_div_iff₀ hM_posR]
          have h1' : (((q * d : ℕ) : ℝ)) * (((n - n₀) / (q * d) : ℕ) : ℝ) =
              ((n - n₀ : ℕ) : ℝ) := by exact_mod_cast hmul
          push_cast at h1'
          rw [mul_comm, h1', Nat.cast_sub hn_ge]
          have hn_leR : (n : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hn_le
          have hn₀_geR : (Nat.floor (x - y) : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hL_lt_n₀
          linarith only [hR_le, hL_gt, hn_leR, hn₀_geR]
        have hquot_le : (n - n₀) / (q * d) ≤ Nat.floor (y / ((q : ℝ) * (d : ℝ))) :=
          Nat.le_floor (le_of_lt hquot_lt)
        omega
      calc
        T.card ≤ (Finset.range N).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = N := Finset.card_range N
    have hcard_R : (T.card : ℝ) ≤ y / ((q : ℝ) * (d : ℝ)) + 1 := by
      have h1 : (T.card : ℝ) ≤ (Nat.floor (y / ((q : ℝ) * (d : ℝ))) : ℝ) + 1 := by
        have hN : (T.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_le
        simpa only [N, Nat.cast_add, Nat.cast_one] using hN
      have h2 : (Nat.floor (y / ((q : ℝ) * (d : ℝ))) : ℝ) ≤ y / ((q : ℝ) * (d : ℝ)) :=
        Nat.floor_le (div_nonneg (le_of_lt hy) (le_of_lt hM_posR))
      linarith only [h1, h2]
    have h1_le : (1 : ℝ) ≤ y / ((q : ℝ) * (d : ℝ)) := by
      rw [le_div_iff₀ hM_posR, one_mul]
      have h2 := (le_div_iff₀ hq_pos).mp hdyq
      linarith only [h2]
    have h2 : 2 * y / ((q : ℝ) * (d : ℝ)) =
        y / ((q : ℝ) * (d : ℝ)) + y / ((q : ℝ) * (d : ℝ)) := by ring
    linarith only [hcard_R, h1_le, h2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma inv_one_sub_le_exp_quad {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2 / 3) :
    (1 - u)⁻¹ ≤ Real.exp (u + 3 * u ^ 2) := by
  have h1u_pos : 0 < 1 - u := by linarith only [hu]
  have h1 : (1 : ℝ) ≤ (1 + u + 3 * u ^ 2) * (1 - u) := by
    have hdiff : (1 + u + 3 * u ^ 2) * (1 - u) - 1 = u ^ 2 * (2 - 3 * u) := by ring
    have hnn : 0 ≤ u ^ 2 * (2 - 3 * u) := mul_nonneg (sq_nonneg u) (by linarith only [hu])
    linarith only [hdiff, hnn]
  have h2 : (1 - u)⁻¹ ≤ 1 + u + 3 * u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1u_pos]
    exact h1
  have h3 : 1 + u + 3 * u ^ 2 ≤ Real.exp (u + 3 * u ^ 2) := by
    linarith only [Real.add_one_le_exp (u + 3 * u ^ 2)]
  exact le_trans h2 h3

private lemma sum_prime_rpow_neg_three_halves_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hpow := harmonic_and_power_sum_bounds.2.2.1 (3 / 2 : ℝ) (by norm_num)
  have hsumm : Summable (fun m : {n : ℕ // (1 : ℝ) < (n : ℝ)} =>
      (m.1 : ℝ) ^ (-(3 / 2 : ℝ))) := hpow.1.subtype _
  let emb : {p : ℕ // p ∈ P} ↪ {n : ℕ // (1 : ℝ) < (n : ℝ)} :=
    ⟨fun x => ⟨x.1, by
        have hp2 : 2 ≤ x.1 := (hP x.1 x.2).two_le
        have h2 : (2 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hp2
        linarith only [h2]⟩,
     fun x y h => by
       dsimp only at h
       exact Subtype.ext (Subtype.mk.inj h)⟩
  let P' : Finset {n : ℕ // (1 : ℝ) < (n : ℝ)} := P.attach.map emb
  have hsum_eq : ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∑ m ∈ P', (m.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach P (fun p => (p : ℝ) ^ (-(3 / 2 : ℝ)))).symm
  rw [hsum_eq]
  have hle_tsum : ∑ m ∈ P', (m.1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ∑' m : {n : ℕ // (1 : ℝ) < (n : ℝ)}, (m.1 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    hsumm.sum_le_tsum P' (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m.1) _)
  have htsum_le := hpow.2 1 (le_refl 1)
  have hval : ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) * (1 : ℝ) ^ (1 - (3 / 2 : ℝ)) = 3 := by
    rw [Real.one_rpow]
    norm_num
  linarith only [hle_tsum, htsum_le, hval]

private lemma shiu_class_IV_SA_bound {f : ℕ → ℝ} {x y : ℝ} {q : ℕ} {a : ℤ}
    (hf : IsShiuMult f) (hx_pos : 0 < x) (hx_ge_1 : 1 ≤ x)
    (hlogx_ge_2 : 2 ≤ Real.log x) (hxy_nonneg : 0 ≤ x - y) (hy_pos : 0 < y)
    (hq : 1 ≤ q) (haq : Nat.Coprime a.natAbs q) (hyq : x ^ (1 / 8 : ℝ) ≤ y / (q : ℝ)) :
    ∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
        (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
      f n ^ 2 ≤
      (2 * (8 : ℝ) ^ (28 : ℕ)) * (y / (q : ℝ)) * (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ)) := by
  set S_AP := (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
      (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])
  set D := (Finset.Icc 1 (Nat.floor (x ^ (1 / 8 : ℝ)))).filter (fun d => Nat.Coprime d q)
  have hx18_ge_1 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx_ge_1 (by norm_num)
  have hS_AP_pos : ∀ n ∈ S_AP, 1 ≤ n := by
    intro n hn
    have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    omega
  have hS_AP_cop : ∀ n ∈ S_AP, Nat.Coprime n q := fun n hn =>
    coprime_of_modEq_and_coprime (Finset.mem_filter.mp hn).2 haq
  have hpoint : ∀ n ∈ S_AP, f n ^ 2 ≤
      (8 : ℝ) ^ (28 : ℕ) * ∑ d ∈ D.filter (fun d => d ∣ n), (tau d : ℝ) ^ (60 : ℕ) := by
    intro n hn
    have hn1 : 1 ≤ n := hS_AP_pos n hn
    have hn_ne : n ≠ 0 := by omega
    have hfn_le : f n ≤ (tau n : ℝ) ^ 2 := shiuMult_le_tau_sq hf hn_ne
    have hfn2 : f n ^ 2 ≤ (tau n : ℝ) ^ 4 := by
      have h1 : f n ^ 2 ≤ ((tau n : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (hf.nonneg n) hfn_le 2
      have h2 : ((tau n : ℝ) ^ 2) ^ 2 = (tau n : ℝ) ^ 4 := by ring
      linarith only [h1, h2]
    have hland : tau n ^ 4 ≤ 8 ^ 28 *
        ∑ d ∈ n.divisors.filter (fun d => d ^ 8 ≤ n), tau d ^ 60 := by
      simpa using landreau_divisor_ineq 8 4 n (by norm_num) (by norm_num) hn1
    have hlandR : (tau n : ℝ) ^ 4 ≤ (8 : ℝ) ^ (28 : ℕ) *
        ∑ d ∈ n.divisors.filter (fun d => d ^ 8 ≤ n), (tau d : ℝ) ^ (60 : ℕ) := by
      exact_mod_cast hland
    have hsub : n.divisors.filter (fun d => d ^ 8 ≤ n) ⊆ D.filter (fun d => d ∣ n) := by
      intro d hd
      have hd_div := (Finset.mem_filter.mp hd).1
      have hd8 := (Finset.mem_filter.mp hd).2
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
      have hn_le_x : (n : ℝ) ≤ x := by
        have hn_le_fl : n ≤ Nat.floor x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
        exact le_trans (by exact_mod_cast hn_le_fl) (Nat.floor_le (le_of_lt hx_pos))
      have hd8_le_x : (d : ℝ) ^ (8 : ℕ) ≤ x := by
        have h1 : (d : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hd8
        linarith only [h1, hn_le_x]
      have hd_le_x18 : (d : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
        have h1 : ((d : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hd8_le_x (by norm_num)
        have h2 : ((d : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = (d : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
          norm_num
        linarith only [h1, h2]
      have hd_le_fl : d ≤ Nat.floor (x ^ (1 / 8 : ℝ)) := Nat.le_floor hd_le_x18
      have hd_cop : Nat.Coprime d q :=
        Nat.Coprime.coprime_dvd_left hd_dvd (hS_AP_cop n hn)
      simp only [D, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hd1, hd_le_fl⟩, hd_cop⟩, hd_dvd⟩
    have hsum_le : ∑ d ∈ n.divisors.filter (fun d => d ^ 8 ≤ n), (tau d : ℝ) ^ (60 : ℕ) ≤
        ∑ d ∈ D.filter (fun d => d ∣ n), (tau d : ℝ) ^ (60 : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    calc
      f n ^ 2 ≤ (tau n : ℝ) ^ 4 := hfn2
      _ ≤ (8 : ℝ) ^ (28 : ℕ) *
          ∑ d ∈ n.divisors.filter (fun d => d ^ 8 ≤ n), (tau d : ℝ) ^ (60 : ℕ) := hlandR
      _ ≤ (8 : ℝ) ^ (28 : ℕ) *
          ∑ d ∈ D.filter (fun d => d ∣ n), (tau d : ℝ) ^ (60 : ℕ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hswap : ∑ n ∈ S_AP, ∑ d ∈ D.filter (fun d => d ∣ n), (tau d : ℝ) ^ (60 : ℕ) =
      ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) * ((S_AP.filter (fun n => d ∣ n)).card : ℝ) := by
    calc
      ∑ n ∈ S_AP, ∑ d ∈ D.filter (fun d => d ∣ n), (tau d : ℝ) ^ (60 : ℕ)
          = ∑ n ∈ S_AP, ∑ d ∈ D, if d ∣ n then (tau d : ℝ) ^ (60 : ℕ) else 0 := by
            simp [Finset.sum_filter]
      _ = ∑ d ∈ D, ∑ n ∈ S_AP, if d ∣ n then (tau d : ℝ) ^ (60 : ℕ) else 0 :=
            Finset.sum_comm
      _ = ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) * ((S_AP.filter (fun n => d ∣ n)).card : ℝ) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSA1 : ∑ n ∈ S_AP, f n ^ 2 ≤ (8 : ℝ) ^ (28 : ℕ) *
      ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) * (2 * y / ((q : ℝ) * (d : ℝ))) := by
    calc
      ∑ n ∈ S_AP, f n ^ 2 ≤ ∑ n ∈ S_AP, (8 : ℝ) ^ (28 : ℕ) *
            ∑ d ∈ D.filter (fun d => d ∣ n), (tau d : ℝ) ^ (60 : ℕ) :=
          Finset.sum_le_sum hpoint
      _ = (8 : ℝ) ^ (28 : ℕ) *
            ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) * ((S_AP.filter (fun n => d ∣ n)).card : ℝ) := by
          rw [← Finset.mul_sum, hswap]
      _ ≤ (8 : ℝ) ^ (28 : ℕ) *
            ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) * (2 * y / ((q : ℝ) * (d : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by positivity)
          have hd_Icc := (Finset.mem_filter.mp hd).1
          have hd_cop := (Finset.mem_filter.mp hd).2
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
          have hd_le_fl : d ≤ Nat.floor (x ^ (1 / 8 : ℝ)) := (Finset.mem_Icc.mp hd_Icc).2
          have hd_le_yq : (d : ℝ) ≤ y / (q : ℝ) :=
            le_trans (le_trans (by exact_mod_cast hd_le_fl)
              (Nat.floor_le (by positivity))) hyq
          exact mul_le_mul_of_nonneg_left
            (ap_dvd_card_le hxy_nonneg hy_pos hq hd1 hd_cop hd_le_yq) (by positivity)
  have hSA2 : (8 : ℝ) ^ (28 : ℕ) *
      ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) * (2 * y / ((q : ℝ) * (d : ℝ))) =
      (2 * (8 : ℝ) ^ (28 : ℕ)) * (y / (q : ℝ)) *
        ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) / (d : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    generalize (8 : ℝ) ^ (28 : ℕ) = K
    ring
  have hlog_le : 1 + Real.log (x ^ (1 / 8 : ℝ)) ≤ Real.log x := by
    rw [Real.log_rpow hx_pos]
    linarith only [hlogx_ge_2]
  have h1log_nn : 0 ≤ 1 + Real.log (x ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hx_pos]
    linarith only [hlogx_ge_2]
  have hdiv_sum : ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) / (d : ℝ) ≤
      (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ)) := by
    calc
      ∑ d ∈ D, (tau d : ℝ) ^ (60 : ℕ) / (d : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 (Nat.floor (x ^ (1 / 8 : ℝ))), (tau d : ℝ) ^ (60 : ℕ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log (x ^ (1 / 8 : ℝ))) ^ (2 ^ 60 : ℕ) :=
            tau_pow_le_tau_two_pow.2 (x ^ (1 / 8 : ℝ)) 60 hx18_ge_1 (by norm_num)
      _ ≤ (Real.log x) ^ (2 ^ 60 : ℕ) :=
            pow_le_pow_left₀ h1log_nn hlog_le _
      _ = (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ)) := by
            rw [← Real.rpow_natCast]
            congr 1
            simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hSA2] at hSA1
  exact le_trans hSA1 (mul_le_mul_of_nonneg_left hdiv_sum (by positivity))

private lemma shiu_class_IV_rankin_prod {x z₂ : ℝ}
    (hlogx_gt_1 : 1 < Real.log x) (hz₂_pos : 0 < z₂) (hz₂_ge_2 : 2 ≤ z₂)
    (hlogz₂ : 4 ≤ Real.log z₂) (hz₂_le_x : z₂ ≤ x) :
    ∏ p ∈ (Finset.Iic (Nat.floor z₂)).filter Nat.Prime,
      (1 - (p : ℝ) ^ (-(1 - 1 / Real.log z₂)))⁻¹ ≤
      Real.exp (4 * Real.exp 1 + 9) * (Real.log x) ^ (Real.exp 1) := by
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt_1]
  have hloglogz₂_le : Real.log (Real.log z₂) ≤ Real.log (Real.log x) :=
    Real.log_le_log (by linarith only [hlogz₂]) (Real.log_le_log hz₂_pos hz₂_le_x)
  set P := (Finset.Iic (Nat.floor z₂)).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  set η' : ℝ := 1 / Real.log z₂
  have hη'_pos : 0 < η' := one_div_pos.mpr (by linarith only [hlogz₂])
  have hη'_le : η' ≤ 1 / 4 := by
    simp only [η', one_div]
    exact inv_anti₀ (by norm_num) hlogz₂
  have hterm : ∀ p ∈ P, (1 - (p : ℝ) ^ (-(1 - η')))⁻¹ ≤
      Real.exp (Real.exp 1 * ((1 : ℝ) / (p : ℝ)) + 3 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro p hp
    have hp_prime : Nat.Prime p := hP p hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp_ge2]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge2]
    have hp_le_z₂ : (p : ℝ) ≤ z₂ := by
      have hfl : p ≤ Nat.floor z₂ := Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1
      exact le_trans (by exact_mod_cast hfl) (Nat.floor_le (le_of_lt hz₂_pos))
    set u : ℝ := (p : ℝ) ^ (-(1 - η'))
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (le_of_lt hp_pos) _
    have hu_le_23 : u ≤ 2 / 3 := by
      have h1 : u ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith only [hη'_le])
      have h2 : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge2 (by norm_num)
      have h3 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h4 : (-(3 / 4 : ℝ)) * (4 : ℕ) = (-3 : ℝ) := by norm_num
        rw [h4, Real.rpow_neg (by norm_num)]
        norm_num
      linarith only [h1, h2, h3]
    have hu_le_e : u ≤ Real.exp 1 * ((1 : ℝ) / (p : ℝ)) := by
      have h1 : u = (p : ℝ) ^ η' * ((1 : ℝ) / (p : ℝ)) := by
        simp only [u]
        rw [show -(1 - η') = η' + (-1 : ℝ) by ring, Real.rpow_add hp_pos,
          Real.rpow_neg_one, one_div]
      have h2 : (p : ℝ) ^ η' ≤ z₂ ^ η' :=
        Real.rpow_le_rpow (le_of_lt hp_pos) hp_le_z₂ (le_of_lt hη'_pos)
      have h3 : z₂ ^ η' = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hz₂_pos]
        simp only [η']
        rw [mul_one_div_cancel (by linarith only [hlogz₂] : Real.log z₂ ≠ 0)]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h3 ▸ h2) (by positivity)
    have hu2_le : u ^ 2 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      simp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num; linarith only [hη'_le])
    calc
      (1 - u)⁻¹ ≤ Real.exp (u + 3 * u ^ 2) := inv_one_sub_le_exp_quad hu_nn hu_le_23
      _ ≤ Real.exp (Real.exp 1 * ((1 : ℝ) / (p : ℝ)) + 3 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith only [hu_le_e, hu2_le])
  have hterm_nn : ∀ p ∈ P, 0 ≤ (1 - (p : ℝ) ^ (-(1 - η')))⁻¹ := by
    intro p hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have h1 : (p : ℝ) ^ (-(1 - η')) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hp_ge2])
        (by linarith only [hη'_le]))
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge2 (by norm_num))
    have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact inv_nonneg.mpr (by linarith only [h1, h2])
  have hprod_le : ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - η')))⁻¹ ≤
      Real.exp (Real.exp 1 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
        3 * (∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    calc
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - η')))⁻¹
          ≤ ∏ p ∈ P, Real.exp (Real.exp 1 * ((1 : ℝ) / (p : ℝ)) +
              3 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := prod_le_prod_aux hterm_nn hterm
      _ = Real.exp (∑ p ∈ P, (Real.exp 1 * ((1 : ℝ) / (p : ℝ)) +
            3 * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := (Real.exp_sum _ _).symm
      _ = Real.exp (Real.exp 1 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
            3 * (∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmertens : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log x) + 4 :=
    le_trans (sum_inv_prime_explicit.2 z₂ hz₂_ge_2) (by linarith only [hloglogz₂_le])
  have htail : ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 :=
    sum_prime_rpow_neg_three_halves_le P hP
  have h1 : Real.exp (Real.exp 1 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
        3 * (∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)))) ≤
      Real.exp (4 * Real.exp 1 + 9) * (Real.log x) ^ (Real.exp 1) := by
    rw [Real.rpow_def_of_pos hlogx_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith only [hmertens, htail, hexp_pos]
  exact le_trans hprod_le h1

private lemma shiu_class_IV_SB_bound {x y z z₁ z₂ : ℝ} {q : ℕ} {a : ℤ}
    (hlogx_gt_1 : 1 < Real.log x) (hxy_nonneg : 0 ≤ x - y) (hy_pos : 0 < y)
    (hq : 1 ≤ q) (hz : 0 < z) (hzyq : z ≤ y / (q : ℝ))
    (hz₁ : z₁ = z ^ (1 / 2 : ℝ))
    (hz₂ : z₂ = z ^ (1 / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x))))
    (hlogz₂ : 4 ≤ Real.log z₂) (hloglogx_pos : 0 < Real.log (Real.log x))
    (hz₂_ge_2 : 2 ≤ z₂) (hz₂_le_x : z₂ ≤ x) :
    ∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
        (fun a' : ℕ => (∀ p ∈ a'.primeFactors, p ≤ Nat.floor z₂) ∧ Nat.Coprime a' q),
      ((((Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
          (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])).filter
          (fun n : ℕ => a' ∣ n)).card : ℝ) ≤
      (2 * Real.exp (4 * Real.exp 1 + 9)) * (y / (q : ℝ)) *
        (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) := by
  set S_AP := (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
      (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])
  set A := (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
      (fun a' : ℕ => (∀ p ∈ a'.primeFactors, p ≤ Nat.floor z₂) ∧ Nat.Coprime a' q)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt_1]
  have hz₁_pos : 0 < z₁ := by rw [hz₁]; exact Real.rpow_pos_of_pos hz _
  have hz₂_pos : 0 < z₂ := by rw [hz₂]; exact Real.rpow_pos_of_pos hz _
  have hC0L_pos : 0 < (2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x) :=
    mul_pos (by positivity) hloglogx_pos
  have hlogz_eq : Real.log z =
      ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x)) * Real.log z₂ := by
    have h1 : Real.log z₂ =
        (1 / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x))) * Real.log z := by
      rw [hz₂, Real.log_rpow hz]
    rw [h1, one_div_mul_eq_div, mul_div_cancel₀ _ (ne_of_gt hC0L_pos)]
  have hSB1 : ∑ a' ∈ A, ((S_AP.filter (fun n => a' ∣ n)).card : ℝ) ≤
      (2 * y / (q : ℝ)) * ∑ a' ∈ A, (1 : ℝ) / (a' : ℝ) := by
    calc
      ∑ a' ∈ A, ((S_AP.filter (fun n => a' ∣ n)).card : ℝ)
          ≤ ∑ a' ∈ A, 2 * y / ((q : ℝ) * (a' : ℝ)) := by
            refine Finset.sum_le_sum fun a' ha' => ?_
            have ha'_Ioc := (Finset.mem_filter.mp ha').1
            have ha'_cop := (Finset.mem_filter.mp ha').2.2
            have ha'1 : 1 ≤ a' := by
              have := (Finset.mem_Ioc.mp ha'_Ioc).1
              omega
            have ha'_le_yq : (a' : ℝ) ≤ y / (q : ℝ) := by
              have h1 : a' ≤ Nat.floor z := (Finset.mem_Ioc.mp ha'_Ioc).2
              exact le_trans (le_trans (by exact_mod_cast h1) (Nat.floor_le (le_of_lt hz))) hzyq
            exact ap_dvd_card_le hxy_nonneg hy_pos hq ha'1 ha'_cop ha'_le_yq
      _ = (2 * y / (q : ℝ)) * ∑ a' ∈ A, (1 : ℝ) / (a' : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            ring
  set η' : ℝ := 1 / Real.log z₂
  have hη'_pos : 0 < η' := one_div_pos.mpr (by linarith only [hlogz₂])
  have hη'_le : η' ≤ 1 / 4 := by
    simp only [η', one_div]
    exact inv_anti₀ (by norm_num) hlogz₂
  have h1mη_pos : 0 < 1 - η' := by linarith only [hη'_le]
  have hrankin1 : ∑ a' ∈ A, (1 : ℝ) / (a' : ℝ) ≤
      z₁ ^ (-η') * ∑ a' ∈ A, (a' : ℝ) ^ (-(1 - η')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' ha' => ?_
    have ha'_Ioc := (Finset.mem_filter.mp ha').1
    have ha'_gt_fl : Nat.floor z₁ < a' := (Finset.mem_Ioc.mp ha'_Ioc).1
    have ha'_gt_z₁ : z₁ < (a' : ℝ) := by
      have h1 : (Nat.floor z₁ : ℝ) + 1 ≤ (a' : ℝ) := by exact_mod_cast ha'_gt_fl
      linarith only [h1, Nat.lt_floor_add_one z₁]
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := lt_trans hz₁_pos ha'_gt_z₁
    have hsplit : (1 : ℝ) / (a' : ℝ) = (a' : ℝ) ^ (-η') * (a' : ℝ) ^ (-(1 - η')) := by
      rw [← Real.rpow_add ha'_pos, show -η' + -(1 - η') = (-1 : ℝ) by ring,
        Real.rpow_neg_one, one_div]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt ha'_pos) _)
    exact Real.rpow_le_rpow_of_nonpos hz₁_pos (le_of_lt ha'_gt_z₁) (by linarith only [hη'_pos])
  have hz₁_pow_eq : z₁ ^ (-η') = (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ))) := by
    rw [Real.rpow_def_of_pos hz₁_pos, Real.rpow_def_of_pos hlogx_pos]
    congr 1
    have hlogz₁ : Real.log z₁ = (1 / 2 : ℝ) * Real.log z := by
      rw [hz₁, Real.log_rpow hz]
    have hlogz₂_ne : Real.log z₂ ≠ 0 := by linarith only [hlogz₂]
    have h266_eq : (2 : ℝ) ^ (66 : ℕ) = 2 * (2 : ℝ) ^ (65 : ℕ) := by
      rw [show (66 : ℕ) = 1 + 65 by norm_num, pow_add, pow_one]
    rw [hlogz₁, hlogz_eq, h266_eq]
    simp only [η']
    generalize (2 : ℝ) ^ (65 : ℕ) = K
    field_simp [hlogz₂_ne]
  set P := (Finset.Iic (Nat.floor z₂)).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hA_supp : ∀ m ∈ A, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P := by
    intro m hm
    have hm_Ioc := (Finset.mem_filter.mp hm).1
    have hm_pf := (Finset.mem_filter.mp hm).2.1
    refine ⟨by have := (Finset.mem_Ioc.mp hm_Ioc).1; omega, fun p hp => ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨hm_pf p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hrankin2 : ∑ a' ∈ A, (a' : ℝ) ^ (-(1 - η')) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - η')))⁻¹ :=
    (rankin_smooth_count P hP).1 (1 - η') h1mη_pos A hA_supp
  have hprod_le2 : ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - η')))⁻¹ ≤
      Real.exp (4 * Real.exp 1 + 9) * (Real.log x) ^ (Real.exp 1) :=
    shiu_class_IV_rankin_prod hlogx_gt_1 hz₂_pos hz₂_ge_2 hlogz₂ hz₂_le_x
  have hsum_A : ∑ a' ∈ A, (1 : ℝ) / (a' : ℝ) ≤
      Real.exp (4 * Real.exp 1 + 9) *
        (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) := by
    calc
      ∑ a' ∈ A, (1 : ℝ) / (a' : ℝ)
          ≤ z₁ ^ (-η') * ∏ p ∈ P, (1 - (p : ℝ) ^ (-(1 - η')))⁻¹ :=
            le_trans hrankin1 (mul_le_mul_of_nonneg_left hrankin2
              (Real.rpow_nonneg (le_of_lt hz₁_pos) _))
      _ ≤ z₁ ^ (-η') * (Real.exp (4 * Real.exp 1 + 9) * (Real.log x) ^ (Real.exp 1)) :=
            mul_le_mul_of_nonneg_left hprod_le2 (Real.rpow_nonneg (le_of_lt hz₁_pos) _)
      _ = Real.exp (4 * Real.exp 1 + 9) *
            ((Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ))) * (Real.log x) ^ (Real.exp 1)) := by
            rw [hz₁_pow_eq]; ring
      _ = Real.exp (4 * Real.exp 1 + 9) *
            (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) := by
            rw [← Real.rpow_add hlogx_pos]
  calc
    ∑ a' ∈ A, ((S_AP.filter (fun n => a' ∣ n)).card : ℝ)
        ≤ (2 * y / (q : ℝ)) * ∑ a' ∈ A, (1 : ℝ) / (a' : ℝ) := hSB1
    _ ≤ (2 * y / (q : ℝ)) * (Real.exp (4 * Real.exp 1 + 9) *
          (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hsum_A (by positivity)
    _ = (2 * Real.exp (4 * Real.exp 1 + 9)) * (y / (q : ℝ)) *
          (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) := by ring

theorem shiu_class_IV :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ → ℝ) (x y z z₁ z₂ : ℝ) (q : ℕ) (a : ℤ),
        IsShiuMult f →
        Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ x →
        y ≤ x →
        1 ≤ q →
        Nat.Coprime a.natAbs q →
        x ^ (1 / 8 : ℝ) ≤ y / (q : ℝ) →
        0 < z →
        z ≤ y / (q : ℝ) →
        z₁ = z ^ (1 / 2 : ℝ) →
        z₂ = z ^ (1 / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x))) →
        4 ≤ Real.log z₂ →
        (∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
            (fun n : ℕ =>
              (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
              minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₂ : WithTop ℕ) ∧
              Nat.floor z₁ < shiuSplitA z n ∧
              shiuSplitA z n ≤ Nat.floor z),
          f n) ≤
          C * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
  refine ⟨2 * (8 : ℝ) ^ (14 : ℕ) * Real.exp (2 * Real.exp 1 + 9 / 2), by positivity, ?_⟩
  intro f x y z z₁ z₂ q a hf hx hyx hq haq hyq hz hzyq hz₁ hz₂ hlogz₂
  set C : ℝ := 2 * (8 : ℝ) ^ (14 : ℕ) * Real.exp (2 * Real.exp 1 + 9 / 2)
  have hC_pos : 0 < C := by positivity
  -- Basic parameter bounds
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have h295_le_logx : (2 : ℝ) ^ (95 : ℕ) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have h295_ge_4 : (4 : ℝ) ≤ (2 : ℝ) ^ (95 : ℕ) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (95 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
  have hlogx_ge_2 : 2 ≤ Real.log x := by linarith only [h295_le_logx, h295_ge_4]
  have hlogx_gt_exp1 : Real.exp 1 < Real.log x := by
    linarith only [h295_le_logx, h295_ge_4, hexp1_lt3]
  have hlogx_gt_1 : 1 < Real.log x := by linarith only [hlogx_ge_2]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge_2]
  have hloglogx_gt_1 : 1 < Real.log (Real.log x) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hlogx_gt_exp1
    rwa [Real.log_exp] at h1
  have hloglogx_pos : 0 < Real.log (Real.log x) := by linarith only [hloglogx_gt_1]
  have hx_ge_1 : 1 ≤ x := by
    have h1 : Real.exp 0 ≤ Real.exp ((2 : ℝ) ^ (95 : ℕ)) :=
      Real.exp_le_exp.mpr (by positivity)
    linarith only [h1, hx, Real.exp_zero]
  have hx18_ge_1 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx_ge_1 (by norm_num)
  have hq_ge_1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge_1]
  have hy_pos : 0 < y := by
    have h1 : (1 : ℝ) ≤ y / (q : ℝ) := le_trans hx18_ge_1 hyq
    have h2 : (q : ℝ) ≤ y := by rwa [le_div_iff₀ hq_pos, one_mul] at h1
    linarith only [hq_pos, h2]
  have hxy_nonneg : 0 ≤ x - y := by linarith only [hyx]
  have hz₂_pos : 0 < z₂ := by rw [hz₂]; exact Real.rpow_pos_of_pos hz _
  have hz₂_ge_2 : 2 ≤ z₂ := by
    have h1 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 4 ≤ z₂ := by
      rw [← Real.exp_log hz₂_pos]
      exact Real.exp_le_exp.mpr hlogz₂
    linarith only [h1, h2, Real.add_one_le_exp (1 : ℝ)]
  have h266_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ (66 : ℕ) := one_le_pow₀ (by norm_num)
  have hC0L_ge_1 : 1 ≤ (2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x) := by
    nlinarith only [h266_ge_1, hloglogx_gt_1]
  have hC0L_pos : 0 < (2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x) := by linarith only [hC0L_ge_1]
  have hlogz_eq : Real.log z =
      ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x)) * Real.log z₂ := by
    have h1 : Real.log z₂ =
        (1 / ((2 : ℝ) ^ (66 : ℕ) * Real.log (Real.log x))) * Real.log z := by
      rw [hz₂, Real.log_rpow hz]
    rw [h1, one_div_mul_eq_div, mul_div_cancel₀ _ (ne_of_gt hC0L_pos)]
  have hlogz₂_le_logz : Real.log z₂ ≤ Real.log z := by
    rw [hlogz_eq]
    nlinarith only [hC0L_ge_1, hlogz₂]
  have hz₂_le_z : z₂ ≤ z := (Real.log_le_log_iff hz₂_pos hz).mp hlogz₂_le_logz
  have hz_le_x : z ≤ x := by
    have hyq_le_y : y / (q : ℝ) ≤ y := div_le_self (le_of_lt hy_pos) hq_ge_1
    linarith only [hzyq, hyq_le_y, hyx]
  have hz₂_le_x : z₂ ≤ x := le_trans hz₂_le_z hz_le_x
  -- Define index sets
  set S_AP := (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
      (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)])
  set S_IV := (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
      (fun n : ℕ =>
        (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₂ : WithTop ℕ) ∧
        Nat.floor z₁ < shiuSplitA z n ∧
        shiuSplitA z n ≤ Nat.floor z)
  set A := (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
      (fun a' : ℕ => (∀ p ∈ a'.primeFactors, p ≤ Nat.floor z₂) ∧ Nat.Coprime a' q)
  set S_A : ℝ := ∑ n ∈ S_AP, f n ^ 2
  set S_B : ℝ := ∑ a' ∈ A, ((S_AP.filter (fun n => a' ∣ n)).card : ℝ)
  have hS_IV_sub : S_IV ⊆ S_AP := by
    intro n hn
    simp only [S_IV, S_AP, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  have hS_AP_pos : ∀ n ∈ S_AP, 1 ≤ n := by
    intro n hn
    have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    omega
  have hS_AP_cop : ∀ n ∈ S_AP, Nat.Coprime n q := fun n hn =>
    coprime_of_modEq_and_coprime (Finset.mem_filter.mp hn).2 haq
  -- Step 1: Cauchy-Schwarz
  have hCS : (∑ n ∈ S_IV, f n) ^ 2 ≤ S_A * S_B := by
    have hcs0 : (∑ n ∈ S_IV, f n * (1 : ℝ)) ^ 2 ≤
        (∑ n ∈ S_IV, f n ^ 2) * (∑ n ∈ S_IV, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S_IV f (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs0
    have hSA_ge : ∑ n ∈ S_IV, f n ^ 2 ≤ S_A :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_IV_sub (fun _ _ _ => sq_nonneg _)
    have hmaps : ∀ n ∈ S_IV, shiuSplitA z n ∈ A := by
      intro n hn
      have hn_AP : n ∈ S_AP := hS_IV_sub hn
      have hn_ne : n ≠ 0 := by have := hS_AP_pos n hn_AP; omega
      have hprop := (Finset.mem_filter.mp hn).2
      simp only [A, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hprop.2.2.1, hprop.2.2.2⟩, ?_, ?_⟩
      · exact shiuSplitA_primeFactors_le_of_minPrimeFac_le hn_ne hprop.2.1
      · exact Nat.Coprime.coprime_dvd_left (shiuSplitA_dvd hn_ne) (hS_AP_cop n hn_AP)
    have hcard_le : (S_IV.card : ℝ) ≤ S_B := by
      have hfib : S_IV.card =
          ∑ a' ∈ A, (S_IV.filter (fun n => shiuSplitA z n = a')).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      rw [hfib, Nat.cast_sum]
      refine Finset.sum_le_sum fun a' _ => ?_
      have hsub : S_IV.filter (fun n => shiuSplitA z n = a') ⊆
          S_AP.filter (fun n => a' ∣ n) := by
        intro n hn
        have hn1 := (Finset.mem_filter.mp hn).1
        have hn2 := (Finset.mem_filter.mp hn).2
        have hn_AP := hS_IV_sub hn1
        have hn_ne : n ≠ 0 := by have := hS_AP_pos n hn_AP; omega
        rw [Finset.mem_filter]
        exact ⟨hn_AP, hn2 ▸ shiuSplitA_dvd hn_ne⟩
      exact_mod_cast Finset.card_le_card hsub
    have hSA_nn : 0 ≤ ∑ n ∈ S_IV, f n ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact le_trans hcs0 (mul_le_mul hSA_ge hcard_le (Nat.cast_nonneg _) (le_trans hSA_nn hSA_ge))
  -- Steps 2 & 3: Apply S_A and S_B bounds
  have hSA_bound : S_A ≤ (2 * (8 : ℝ) ^ (28 : ℕ)) * (y / (q : ℝ)) *
      (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ)) :=
    shiu_class_IV_SA_bound hf hx_pos hx_ge_1 hlogx_ge_2 hxy_nonneg hy_pos hq haq hyq
  have hSB_bound : S_B ≤ (2 * Real.exp (4 * Real.exp 1 + 9)) * (y / (q : ℝ)) *
      (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) :=
    shiu_class_IV_SB_bound hlogx_gt_1 hxy_nonneg hy_pos hq hz hzyq hz₁ hz₂ hlogz₂
      hloglogx_pos hz₂_ge_2 hz₂_le_x
  -- Step 4: Combine S_A and S_B
  have hS_B_nn : 0 ≤ S_B := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hC_sq : C ^ 2 = (2 * (8 : ℝ) ^ (28 : ℕ)) * (2 * Real.exp (4 * Real.exp 1 + 9)) := by
    simp only [C]
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (2 * Real.exp 1 + 9 / 2) = 4 * Real.exp 1 + 9 := by
      push_cast
      ring
    rw [hexp]
    have h28 : 14 * 2 = 28 := by norm_num
    rw [h28]
    generalize (8 : ℝ) ^ (28 : ℕ) = K
    ring
  have hexp_le : (2 : ℝ) ^ (60 : ℕ) + (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) ≤ (-2 : ℝ) := by
    have h260 : (1 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := one_le_pow₀ (by norm_num)
    have h265 : (2 : ℝ) ^ (65 : ℕ) = 32 * (2 : ℝ) ^ (60 : ℕ) := by
      rw [show (65 : ℕ) = 5 + 60 by norm_num, pow_add]
      norm_num
    linarith only [h260, h265, hexp1_lt3]
  have hlog_pow_le : (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ)) *
      (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1) ≤ ((Real.log x) ^ 2)⁻¹ := by
    rw [← Real.rpow_add hlogx_pos]
    calc
      (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ) + (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1))
          ≤ (Real.log x) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogx_gt_1) hexp_le
      _ = ((Real.log x) ^ 2)⁻¹ := by
            rw [Real.rpow_neg (le_of_lt hlogx_pos),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq_le : (∑ n ∈ S_IV, f n) ^ 2 ≤ (C * (y / ((q : ℝ) * Real.log x))) ^ 2 := by
    calc
      (∑ n ∈ S_IV, f n) ^ 2 ≤ S_A * S_B := hCS
      _ ≤ ((2 * (8 : ℝ) ^ (28 : ℕ)) * (y / (q : ℝ)) * (Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ))) *
            ((2 * Real.exp (4 * Real.exp 1 + 9)) * (y / (q : ℝ)) *
              (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1)) :=
          mul_le_mul hSA_bound hSB_bound hS_B_nn (by positivity)
      _ = C ^ 2 * (y / (q : ℝ)) ^ 2 *
            ((Real.log x) ^ ((2 : ℝ) ^ (60 : ℕ)) *
              (Real.log x) ^ (-((2 : ℝ) ^ (65 : ℕ)) + Real.exp 1)) := by
          rw [hC_sq]
          generalize (8 : ℝ) ^ (28 : ℕ) = K
          ring
      _ ≤ C ^ 2 * (y / (q : ℝ)) ^ 2 * ((Real.log x) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)
      _ = (C * (y / ((q : ℝ) * Real.log x))) ^ 2 := by
          field_simp [ne_of_gt hq_pos, ne_of_gt hlogx_pos]
  have hsum_le_q : ∑ n ∈ S_IV, f n ≤ C * (y / ((q : ℝ) * Real.log x)) := by
    have hnn1 : 0 ≤ ∑ n ∈ S_IV, f n := Finset.sum_nonneg (fun n _ => hf.nonneg n)
    have hnn2 : 0 ≤ C * (y / ((q : ℝ) * Real.log x)) := by positivity
    nlinarith only [hsq_le, hnn1, hnn2]
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have htot_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hfrac_le : y / ((q : ℝ) * Real.log x) ≤ y / ((Nat.totient q : ℝ) * Real.log x) :=
    div_le_div_of_nonneg_left (le_of_lt hy_pos) (mul_pos htot_pos hlogx_pos)
      (mul_le_mul_of_nonneg_right htot_le (le_of_lt hlogx_pos))
  have heuler_ge1 : 1 ≤ shiuEulerExp f z q := by
    rw [shiuEulerExp]
    exact Real.one_le_exp (Finset.sum_nonneg fun p _ => div_nonneg (hf.nonneg p) (Nat.cast_nonneg p))
  calc
    ∑ n ∈ S_IV, f n ≤ C * (y / ((q : ℝ) * Real.log x)) := hsum_le_q
    _ ≤ C * (y / ((Nat.totient q : ℝ) * Real.log x)) :=
        mul_le_mul_of_nonneg_left hfrac_le (le_of_lt hC_pos)
    _ = C * (y / ((Nat.totient q : ℝ) * Real.log x)) * 1 := (mul_one _).symm
    _ ≤ C * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q :=
        mul_le_mul_of_nonneg_left heuler_ge1 (by positivity)

end Cl3SecondMoment
end
