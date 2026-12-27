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
import Formal.Cl3SecondMoment.L1_divisor_bound

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma shiuMult_prod_of_pairwise_coprime {f : ℕ → ℝ} (hf : IsShiuMult f)
    {s : Finset ℕ} {g : ℕ → ℕ}
    (hcop : (s : Set ℕ).Pairwise (fun a b => Nat.Coprime (g a) (g b))) :
    f (∏ p ∈ s, g p) = ∏ p ∈ s, f (g p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ p ∈ s, g p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    rw [hf.map_mul_of_coprime hcop_a]
    congr 1
    exact ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))

private lemma shiuMult_eq_prod_primeFactors {f : ℕ → ℝ} (hf : IsShiuMult f)
    {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  apply shiuMult_prod_of_pairwise_coprime hf
  intro p hp r hr hne
  have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hr' : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  exact ((Nat.coprime_primes hp' hr').mpr hne).pow _ _

private lemma shiuMult_prime_pow_le_three {f : ℕ → ℝ} (hf : IsShiuMult f)
    {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    f (p ^ e) ≤ 3 := by
  rcases eq_or_lt_of_le he with rfl | hlt
  · simpa using hf.prime_le_three hp
  · rw [hf.prime_pow_eq_one hp (by omega)]
    norm_num

private lemma prod_le_prod_of_nonneg {f g : ℕ → ℝ} :
    ∀ s : Finset ℕ, (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) →
      (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    exact le_of_eq (by simp)
  | @insert a s ha ih =>
    intro hf hfg
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans hle
    have hfs : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have ih' : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul hle ih' hfs hga

private lemma shiuMult_le_const_mul_rpow {f : ℕ → ℝ} (hf : IsShiuMult f)
    (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    f n ≤ (3 : ℝ) ^ (3 ^ k) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hprod_nat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hn_rpow : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    conv_lhs => rw [← hprod_nat]
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  rw [shiuMult_eq_prod_primeFactors hf hn0, hn_rpow]
  have hterm : ∀ p ∈ n.primeFactors,
      f (p ^ n.factorization p) ≤
        (if p < 3 ^ k then (3 : ℝ) else 1) *
          ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have he_pos : 1 ≤ n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      omega
    have hf_le : f (p ^ n.factorization p) ≤ 3 :=
      shiuMult_prime_pow_le_three hf hp_prime he_pos
    have hpe_ge_one : (1 : ℝ) ≤ ((p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ hp_prime.pos
    split_ifs with hlt
    · have h1 : (1 : ℝ) ≤ ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.one_le_rpow hpe_ge_one (by positivity)
      nlinarith
    · rw [one_mul]
      have h3k_le_p : 3 ^ k ≤ p := le_of_not_gt hlt
      have hp_le_pe : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
      have h3k_le_pe : ((3 ^ k : ℕ) : ℝ) ≤ ((p ^ n.factorization p : ℕ) : ℝ) := by
        exact_mod_cast h3k_le_p.trans hp_le_pe
      have h3_eq : (3 : ℝ) = ((3 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        push_cast
        rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num)]
        have : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
        rw [this, Real.rpow_one]
      have h3_le : (3 : ℝ) ≤ ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [h3_eq]
        exact Real.rpow_le_rpow (by positivity) h3k_le_pe (by positivity)
      exact hf_le.trans h3_le
  have hprod_le :
      (∏ p ∈ n.primeFactors, f (p ^ n.factorization p)) ≤
        (∏ p ∈ n.primeFactors, if p < 3 ^ k then (3 : ℝ) else 1) *
          (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    exact prod_le_prod_of_nonneg n.primeFactors
      (fun p _ => hf.nonneg (p ^ n.factorization p)) hterm
  refine hprod_le.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
  rw [← Finset.prod_filter, Finset.prod_const]
  have hsub : n.primeFactors.filter (fun p => p < 3 ^ k) ⊆ Finset.range (3 ^ k) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hcard : (n.primeFactors.filter (fun p => p < 3 ^ k)).card ≤ 3 ^ k := by
    simpa using Finset.card_le_card hsub
  exact pow_le_pow_right₀ (by norm_num) hcard

private lemma shiuSplitB_eq_prod_and_mul (z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    shiuSplitB z n =
      ∏ p ∈ n.primeFactors.filter (fun p => shiuSplitCutoff z n < p), p ^ n.factorization p ∧
    shiuSplitA z n * shiuSplitB z n = n := by
  have hn0 : n ≠ 0 := by omega
  let c := shiuSplitCutoff z n
  have hprod_all : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hsplit :
      shiuSplitA z n *
        (∏ p ∈ n.primeFactors.filter (fun p => c < p), p ^ n.factorization p) = n := by
    have hnot : (fun p : ℕ => ¬ p ≤ c) = (fun p : ℕ => c < p) := by
      ext p; exact not_le
    simpa [shiuSplitA, shiuSmoothPart, c, hnot] using
      (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ c)
        (fun p => p ^ n.factorization p)).trans hprod_all
  have hA_pos : 0 < shiuSplitA z n := by
    by_contra h
    have h0 : shiuSplitA z n = 0 := by omega
    rw [h0, zero_mul] at hsplit
    omega
  have hB : shiuSplitB z n =
      ∏ p ∈ n.primeFactors.filter (fun p => c < p), p ^ n.factorization p := by
    have hdiv : (shiuSplitA z n *
        ∏ p ∈ n.primeFactors.filter (fun p => c < p), p ^ n.factorization p) /
        shiuSplitA z n =
        ∏ p ∈ n.primeFactors.filter (fun p => c < p), p ^ n.factorization p :=
      Nat.mul_div_cancel_left _ hA_pos
    rw [hsplit] at hdiv
    exact hdiv
  exact ⟨hB, by rw [hB]; exact hsplit⟩

private lemma classII_prime_props {n q : ℕ} {a : ℤ} {z z₁ : ℝ}
    (hn : 1 ≤ n) (hmod : (n : ℤ) ≡ a [ZMOD (q : ℤ)]) (haq : Int.gcd a (q : ℤ) = 1)
    (hz₁_nonneg : 0 ≤ z₁) (hz_eq : z₁ * z₁ = z)
    (hmin : minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ))
    (hA : (shiuSplitA z n : ℝ) ≤ z₁) :
    let p := (shiuSplitB z n).minFac
    Nat.Prime p ∧ 2 ≤ p ∧ p ≤ Nat.floor z₁ ∧ Nat.Coprime p q ∧
      Nat.floor z₁ < p ^ n.factorization p := by
  intro p
  obtain ⟨hB_prod, hAB⟩ := shiuSplitB_eq_prod_and_mul z hn
  set B := shiuSplitB z n
  set A := shiuSplitA z n
  set c := shiuSplitCutoff z n
  have hB_ne_one : B ≠ 1 := by
    intro h1
    simp [minPrimeFac, B, h1] at hmin
  have hp_prime : Nat.Prime p := Nat.minFac_prime hB_ne_one
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp_dvd_B : p ∣ B := Nat.minFac_dvd B
  have hp_le_floor : p ≤ Nat.floor z₁ := by
    have hmin' : (p : WithTop ℕ) ≤ (Nat.floor z₁ : WithTop ℕ) := by
      simpa [minPrimeFac, B, hB_ne_one, p] using hmin
    exact WithTop.coe_le_coe.mp hmin'
  have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_B ⟨A, by rw [mul_comm]; exact hAB.symm⟩
  have hp_cop_q : Nat.Coprime p q := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hpq
    have hq_dvd : (q : ℤ) ∣ a - (n : ℤ) := Int.ModEq.dvd hmod
    have hp_dvd_sub : (p : ℤ) ∣ a - (n : ℤ) := dvd_trans (Int.ofNat_dvd.mpr hpq) hq_dvd
    have hp_dvd_nZ : (p : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hp_dvd_n
    have hp_dvd_aZ : (p : ℤ) ∣ a := by
      have h := dvd_add hp_dvd_sub hp_dvd_nZ
      simpa using h
    have hp_dvd_a : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hp_dvd_aZ
    have hp_dvd_gcd : p ∣ Int.gcd a (q : ℤ) := by
      simpa [Int.gcd] using Nat.dvd_gcd hp_dvd_a hpq
    rw [haq] at hp_dvd_gcd
    exact hp_prime.not_dvd_one hp_dvd_gcd
  have hp_mem_and_gt : p ∈ n.primeFactors ∧ c < p := by
    rw [hB_prod] at hp_dvd_B
    obtain ⟨r, hr_mem, hp_dvd_rpow⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd_B
    rw [Finset.mem_filter] at hr_mem
    have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr_mem.1
    have hp_dvd_r : p ∣ r := hp_prime.dvd_of_dvd_pow hp_dvd_rpow
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hp_dvd_r
    exact hpr ▸ hr_mem
  have hfilter_eq :
      n.primeFactors.filter (fun r => r ≤ p) =
        insert p (n.primeFactors.filter (fun r => r ≤ c)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hr_pf, hr_le_p⟩
      by_cases hrc : r ≤ c
      · exact Or.inr ⟨hr_pf, hrc⟩
      · left
        have hcr : c < r := lt_of_not_ge hrc
        have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr_pf
        have hr_fac_pos : 1 ≤ n.factorization r := by
          have hne : n.factorization r ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization]
            exact hr_pf
          omega
        have hr_dvd_B : r ∣ B := by
          rw [hB_prod]
          exact dvd_trans (dvd_pow_self r (by omega))
            (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hr_pf, hcr⟩))
        have hp_le_r : p ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd_B
        omega
    · rintro (rfl | ⟨hr_pf, hrc⟩)
      · exact ⟨hp_mem_and_gt.1, le_rfl⟩
      · exact ⟨hr_pf, le_trans hrc (le_of_lt hp_mem_and_gt.2)⟩
  have hp_not_mem : p ∉ n.primeFactors.filter (fun r => r ≤ c) := by
    simp only [Finset.mem_filter, not_and, not_le]
    intro _
    exact hp_mem_and_gt.2
  have hsmooth_p : shiuSmoothPart n p = p ^ n.factorization p * A := by
    rw [shiuSmoothPart, hfilter_eq, Finset.prod_insert hp_not_mem]
    rfl
  have hfloor_lt : Nat.floor z < shiuSmoothPart n p := by
    by_contra hle
    have hle' : shiuSmoothPart n p ≤ Nat.floor z := not_lt.mp hle
    have hp_in : p ∈ insert 0
        (n.primeFactors.filter (fun r => shiuSmoothPart n r ≤ Nat.floor z)) := by
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp_mem_and_gt.1, hle'⟩)
    have hplec : p ≤ c := Finset.le_max' _ _ hp_in
    omega
  have hz_lt : z < (shiuSmoothPart n p : ℝ) := by
    have h1 : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z
    have h2 : (Nat.floor z : ℝ) + 1 ≤ (shiuSmoothPart n p : ℝ) := by
      exact_mod_cast hfloor_lt
    linarith
  have hz₁_lt_pow : z₁ < ((p ^ n.factorization p : ℕ) : ℝ) := by
    by_contra hle
    have hle' : ((p ^ n.factorization p : ℕ) : ℝ) ≤ z₁ := not_lt.mp hle
    have hmul : ((p ^ n.factorization p : ℕ) : ℝ) * (A : ℝ) ≤ z₁ * z₁ :=
      mul_le_mul hle' hA (Nat.cast_nonneg _) hz₁_nonneg
    rw [hz_eq] at hmul
    have hcast : (shiuSmoothPart n p : ℝ) = ((p ^ n.factorization p : ℕ) : ℝ) * (A : ℝ) := by
      rw [hsmooth_p]; push_cast; rfl
    linarith
  have hfloor_z₁_lt : Nat.floor z₁ < p ^ n.factorization p := by
    have h1 : (Nat.floor z₁ : ℝ) ≤ z₁ := Nat.floor_le hz₁_nonneg
    exact_mod_cast h1.trans_lt hz₁_lt_pow
  exact ⟨hp_prime, hp_two, hp_le_floor, hp_cop_q, hfloor_z₁_lt⟩

private lemma exists_pow_gt {p : ℕ} (hp : 2 ≤ p) (N : ℕ) : ∃ k : ℕ, N < p ^ k := by
  refine ⟨N + 1, ?_⟩
  have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (N + 1) ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp (N + 1)
  omega

private def minPowGt (p N : ℕ) : ℕ :=
  if h : 2 ≤ p then Nat.find (exists_pow_gt h N) else 0

private lemma lt_pow_minPowGt {p N : ℕ} (hp : 2 ≤ p) :
    N < p ^ minPowGt p N := by
  simp only [minPowGt, dif_pos hp]
  exact Nat.find_spec (exists_pow_gt hp N)

private lemma minPowGt_le {p N k : ℕ} (hp : 2 ≤ p) (hk : N < p ^ k) :
    minPowGt p N ≤ k := by
  simp only [minPowGt, dif_pos hp]
  exact Nat.find_min' (exists_pow_gt hp N) hk

private lemma two_le_minPowGt {p N : ℕ} (hp : 2 ≤ p) (hpN : p ≤ N) :
    2 ≤ minPowGt p N := by
  by_contra hlt
  have hle1 : minPowGt p N ≤ 1 := by omega
  have hpow : p ^ minPowGt p N ≤ p ^ 1 := Nat.pow_le_pow_right (by omega) hle1
  have hspec : N < p ^ minPowGt p N := lt_pow_minPowGt hp
  simp only [pow_one] at hpow
  omega

private lemma pow_minPowGt_le_sq {p N : ℕ} (hp : 2 ≤ p) (hpN : p ≤ N) :
    p ^ minPowGt p N ≤ N * N := by
  have hk2 : 2 ≤ minPowGt p N := two_le_minPowGt hp hpN
  have hpred_lt : minPowGt p N - 1 < minPowGt p N := by omega
  have hpred_le : p ^ (minPowGt p N - 1) ≤ N := by
    simp only [minPowGt, dif_pos hp] at hpred_lt ⊢
    exact le_of_not_gt (Nat.find_min (exists_pow_gt hp N) hpred_lt)
  have hmul : p ^ minPowGt p N = p * p ^ (minPowGt p N - 1) := by
    conv_lhs => rw [show minPowGt p N = (minPowGt p N - 1) + 1 by omega, pow_succ']
  rw [hmul]
  exact Nat.mul_le_mul hpN hpred_le

private lemma crt_interval_card_le {x y : ℝ} {q m : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hm : 1 ≤ m) (hcop : Nat.Coprime q m) (hy : 0 < y)
    (hqm_le : (q : ℝ) * (m : ℝ) ≤ y) :
    (((Finset.Icc (1 : ℕ) (Nat.floor x)).filter (fun n : ℕ =>
        x - y < (n : ℝ) ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ m ∣ n)).card : ℝ) ≤
      2 * y / ((q : ℝ) * (m : ℝ)) := by
  set T := (Finset.Icc (1 : ℕ) (Nat.floor x)).filter (fun n : ℕ =>
    x - y < (n : ℝ) ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ m ∣ n)
  set M := q * m
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_eq : (M : ℝ) = (q : ℝ) * (m : ℝ) := by simp only [M, Nat.cast_mul]
  by_cases hne : T.Nonempty
  · let n₀ := T.min' hne
    have hn₀_mem : n₀ ∈ T := Finset.min'_mem T hne
    have hn₀_lo : x - y < (n₀ : ℝ) := (Finset.mem_filter.mp hn₀_mem).2.1
    have hn₀_mod : (n₀ : ℤ) ≡ a [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hn₀_mem).2.2.1
    have hn₀_dvd : m ∣ n₀ := (Finset.mem_filter.mp hn₀_mem).2.2.2
    have hM_dvd : ∀ n ∈ T, M ∣ n - n₀ := by
      intro n hn
      have hn_ge : n₀ ≤ n := Finset.min'_le T n hn
      have hn_mod : (n : ℤ) ≡ a [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hn).2.2.1
      have hn_dvd : m ∣ n := (Finset.mem_filter.mp hn).2.2.2
      have hmod_diff : (n₀ : ℤ) ≡ (n : ℤ) [ZMOD (q : ℤ)] := hn₀_mod.trans hn_mod.symm
      have hq_dvdZ : (q : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := Int.ModEq.dvd hmod_diff
      have hq_dvd : q ∣ n - n₀ := by
        rw [← Int.ofNat_sub hn_ge] at hq_dvdZ
        exact Int.ofNat_dvd.mp hq_dvdZ
      have hm_dvd : m ∣ n - n₀ := Nat.dvd_sub hn_dvd hn₀_dvd
      exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hm_dvd
    have hmaps : Set.MapsTo (fun n => (n - n₀) / M) (T : Set ℕ)
        ((Finset.range (Nat.floor (y / (M : ℝ)) + 1) : Finset ℕ) : Set ℕ) := by
      intro n hn
      rw [Finset.mem_coe] at hn ⊢
      rw [Finset.mem_range]
      dsimp only
      have hn_ge : n₀ ≤ n := Finset.min'_le T n hn
      have hn_Icc := (Finset.mem_filter.mp hn).1
      have hn_le_floor : n ≤ Nat.floor x := (Finset.mem_Icc.mp hn_Icc).2
      have hx_nonneg : 0 ≤ x := by
        have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
        by_contra hx_neg
        have hx_neg' : x < 0 := not_le.mp hx_neg
        have hfl0 : Nat.floor x = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have hn_le_x : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr hn_le_floor).trans (Nat.floor_le hx_nonneg)
      have hdiff_lt : ((n - n₀ : ℕ) : ℝ) < y := by
        rw [Nat.cast_sub hn_ge]
        linarith
      have hmul_eq : M * ((n - n₀) / M) = n - n₀ :=
        Nat.mul_div_cancel' (hM_dvd n hn)
      have hq_lt : (((n - n₀) / M : ℕ) : ℝ) < y / (M : ℝ) := by
        rw [lt_div_iff₀ hM_posR, mul_comm]
        have hcast : (M : ℝ) * (((n - n₀) / M : ℕ) : ℝ) = ((n - n₀ : ℕ) : ℝ) := by
          exact_mod_cast hmul_eq
        linarith
      have hle_fl : (n - n₀) / M ≤ Nat.floor (y / (M : ℝ)) :=
        Nat.le_floor hq_lt.le
      omega
    have hinj : Set.InjOn (fun n => (n - n₀) / M) (T : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      rw [Finset.mem_coe] at hn₁ hn₂
      have h1_ge : n₀ ≤ n₁ := Finset.min'_le T n₁ hn₁
      have h2_ge : n₀ ≤ n₂ := Finset.min'_le T n₂ hn₂
      have h1_eq : M * ((n₁ - n₀) / M) = n₁ - n₀ := Nat.mul_div_cancel' (hM_dvd n₁ hn₁)
      have h2_eq : M * ((n₂ - n₀) / M) = n₂ - n₀ := Nat.mul_div_cancel' (hM_dvd n₂ hn₂)
      have hsub_eq : n₁ - n₀ = n₂ - n₀ := by rw [← h1_eq, ← h2_eq, heq]
      omega
    have hcard : T.card ≤ Nat.floor (y / (M : ℝ)) + 1 := by
      simpa using Finset.card_le_card_of_injOn (fun n => (n - n₀) / M) hmaps hinj
    have hcardR : (T.card : ℝ) ≤ y / (M : ℝ) + 1 := by
      have h1 : (T.card : ℝ) ≤ (Nat.floor (y / (M : ℝ)) : ℝ) + 1 := by exact_mod_cast hcard
      have h2 : (Nat.floor (y / (M : ℝ)) : ℝ) ≤ y / (M : ℝ) :=
        Nat.floor_le (div_nonneg hy.le hM_posR.le)
      linarith
    have hone_le : (1 : ℝ) ≤ y / (M : ℝ) := by
      rw [one_le_div hM_posR, hM_eq]
      exact hqm_le
    rw [← hM_eq, mul_div_assoc]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma sum_Icc_inv_sub_inv_le (M₀ N : ℕ) (hM₀ : 1 ≤ M₀) :
    ∑ m ∈ Finset.Icc (M₀ + 1) N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 / (M₀ : ℝ) := by
  by_cases hMN : M₀ ≤ N
  · have hexact :
        ∑ m ∈ Finset.Icc (M₀ + 1) N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          1 / (M₀ : ℝ) - 1 / (N : ℝ) := by
      induction N, hMN using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc (M₀ + 1) M₀ = ∅ := by simp
        rw [hempty, Finset.sum_empty, sub_self]
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    rw [hexact]
    have hnonneg : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hempty : Finset.Icc (M₀ + 1) N = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hempty, Finset.sum_empty]
    positivity

private lemma sum_inv_minPowGt_le {z₁ : ℝ} (hz₁ : 2 ≤ z₁) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ Nat.floor z₁) :
    ∑ p ∈ P, (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤
      3 * z₁ ^ (-(1 : ℝ) / 2) := by
  have hz₁_pos : 0 < z₁ := by linarith
  have hsqrt_pos : 0 < z₁ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hz₁_pos _
  have hsqrt_ge_one : (1 : ℝ) ≤ z₁ ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  let M₀ : ℕ := Nat.floor (z₁ ^ ((1 : ℝ) / 2))
  have hM₀_ge : 1 ≤ M₀ := Nat.le_floor (by simpa using hsqrt_ge_one)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge
  have hM₀_le : (M₀ : ℝ) ≤ z₁ ^ ((1 : ℝ) / 2) := Nat.floor_le hsqrt_pos.le
  have hsqrt_lt_twoM₀ : z₁ ^ ((1 : ℝ) / 2) ≤ 2 * (M₀ : ℝ) := by
    have h1 : z₁ ^ ((1 : ℝ) / 2) < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge
    linarith
  have hinv_M₀ : 1 / (M₀ : ℝ) ≤ 2 * z₁ ^ (-(1 : ℝ) / 2) := by
    have hrw : z₁ ^ (-(1 : ℝ) / 2) = (z₁ ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hz₁_pos.le]
    rw [hrw, ← div_eq_mul_inv, div_le_div_iff₀ hM₀_pos hsqrt_pos]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M₀)]
  have hsum1 :
      ∑ p ∈ P.filter (fun p => p ≤ M₀),
        (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ z₁ ^ (-(1 : ℝ) / 2) := by
    have hterm1 : ∀ p ∈ P.filter (fun p => p ≤ M₀),
        (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ 1 / z₁ := by
      intro p hp
      have hp_mem : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp2 : 2 ≤ p := (hP p hp_mem).1
      have hgt : Nat.floor z₁ < p ^ minPowGt p (Nat.floor z₁) := lt_pow_minPowGt hp2
      have hgtR : z₁ < ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) := by
        have h1 : z₁ < (Nat.floor z₁ : ℝ) + 1 := Nat.lt_floor_add_one z₁
        have h2 : (Nat.floor z₁ : ℝ) + 1 ≤ ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) := by
          exact_mod_cast hgt
        linarith
      exact one_div_le_one_div_of_le hz₁_pos hgtR.le
    have hle1 :
        ∑ p ∈ P.filter (fun p => p ≤ M₀),
          (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤
        ((P.filter (fun p => p ≤ M₀)).card : ℝ) * (1 / z₁) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hterm1
    have hsub1 : P.filter (fun p => p ≤ M₀) ⊆ Finset.Icc 1 M₀ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨by have := (hP p hp.1).1; omega, hp.2⟩
    have hcard1 : ((P.filter (fun p => p ≤ M₀)).card : ℝ) ≤ z₁ ^ ((1 : ℝ) / 2) := by
      have hc : (P.filter (fun p => p ≤ M₀)).card ≤ M₀ := by
        simpa using Finset.card_le_card hsub1
      exact (Nat.cast_le.mpr hc).trans hM₀_le
    have hprod1 : z₁ ^ ((1 : ℝ) / 2) * (1 / z₁) = z₁ ^ (-(1 : ℝ) / 2) := by
      rw [one_div z₁, ← Real.rpow_neg_one z₁, ← Real.rpow_add hz₁_pos]
      congr 1
      norm_num
    exact hle1.trans ((mul_le_mul_of_nonneg_right hcard1 (by positivity)).trans hprod1.le)
  have hsum2 :
      ∑ p ∈ P.filter (fun p => ¬ p ≤ M₀),
        (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ 2 * z₁ ^ (-(1 : ℝ) / 2) := by
    have hterm2 : ∀ p ∈ P.filter (fun p => ¬ p ≤ M₀),
        (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤
          1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
      intro p hp
      have hp_mem : p ∈ P := (Finset.mem_filter.mp hp).1
      obtain ⟨hp2, hp_le⟩ := hP p hp_mem
      have hk2 : 2 ≤ minPowGt p (Nat.floor z₁) := two_le_minPowGt hp2 hp_le
      have hpow_le : p ^ 2 ≤ p ^ minPowGt p (Nat.floor z₁) :=
        Nat.pow_le_pow_right (by omega) hk2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      have h1 : (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hpow_le
      have h2 : (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
        have hdiff : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
          field_simp
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      exact h1.trans h2
    have hle2 :
        ∑ p ∈ P.filter (fun p => ¬ p ≤ M₀),
          (1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤
        ∑ p ∈ P.filter (fun p => ¬ p ≤ M₀), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
      Finset.sum_le_sum hterm2
    have hsub2 : P.filter (fun p => ¬ p ≤ M₀) ⊆ Finset.Icc (M₀ + 1) (Nat.floor z₁) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨by omega, (hP p hp.1).2⟩
    have hle3 :
        ∑ p ∈ P.filter (fun p => ¬ p ≤ M₀), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
        ∑ m ∈ Finset.Icc (M₀ + 1) (Nat.floor z₁), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
      intro m hm _
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
        have : M₀ + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        exact_mod_cast (by omega : 2 ≤ m)
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
        field_simp
        ring
      rw [hdiff]
      positivity
    exact hle2.trans (hle3.trans ((sum_Icc_inv_sub_inv_le M₀ (Nat.floor z₁) hM₀_ge).trans hinv_M₀))
  linarith

private lemma rpow_neg_inv_le_div_log {x k : ℝ} (hx : 2 ≤ x) (hk : 0 < k) :
    x ^ (-(1 : ℝ) / k) ≤ k / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Real.log x / k ≤ x ^ ((1 : ℝ) / k) := by
    rw [Real.rpow_def_of_pos hx_pos, mul_one_div]
    have h := Real.add_one_le_exp (Real.log x / k)
    linarith
  have hpow_pos : 0 < x ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos hx_pos _
  rw [neg_div, Real.rpow_neg hx_pos.le, ← one_div, div_le_div_iff₀ hpow_pos hlog_pos]
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have h3 : k * (Real.log x / k) = Real.log x := by field_simp
  linarith

private lemma one_le_shiuEulerExp {f : ℕ → ℝ} (hf : IsShiuMult f) (z : ℝ) (q : ℕ) :
    1 ≤ shiuEulerExp f z q := by
  rw [shiuEulerExp]
  exact Real.one_le_exp (Finset.sum_nonneg fun p _ => div_nonneg (hf.nonneg p) (Nat.cast_nonneg p))

theorem shiu_class_II :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ → ℝ), IsShiuMult f →
        ∀ (x y : ℝ) (q : ℕ) (a : ℤ) (z z₁ : ℝ),
          2 ≤ x → 1 ≤ q → Int.gcd a (q : ℤ) = 1 →
          (q : ℝ) * x ^ ((1 : ℝ) / 8) ≤ y → y ≤ x →
          z = (y / (q : ℝ)) ^ ((1 : ℝ) / 10) →
          z₁ = (y / (q : ℝ)) ^ ((1 : ℝ) / 20) →
          (∑ n ∈ (Finset.Icc (1 : ℕ) (Nat.floor x)).filter (fun n : ℕ =>
              x - y < (n : ℝ) ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
              minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) ∧
              (shiuSplitA z n : ℝ) ≤ z₁),
            f n) ≤
            C * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
  refine ⟨3840 * (3 : ℝ) ^ (3 ^ 640), by positivity, ?_⟩
  intro f hf x y q a z z₁ hx hq haq hy_lo hy_hi hz hz₁
  set C : ℝ := 3840 * (3 : ℝ) ^ (3 ^ 640)
  set S := (Finset.Icc (1 : ℕ) (Nat.floor x)).filter (fun n : ℕ =>
    x - y < (n : ℝ) ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
    minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) ∧
    (shiuSplitA z n : ℝ) ≤ z₁)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx18_ge_one : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 8) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hyq_ge : x ^ ((1 : ℝ) / 8) ≤ y / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos, mul_comm]
    exact hy_lo
  have hyq_ge_one : (1 : ℝ) ≤ y / (q : ℝ) := hx18_ge_one.trans hyq_ge
  have hyq_pos : (0 : ℝ) < y / (q : ℝ) := by linarith
  have hy_pos : (0 : ℝ) < y := by
    have : (q : ℝ) ≤ y := by
      have h := mul_le_mul_of_nonneg_left hx18_ge_one hq_pos.le
      linarith
    linarith
  have hz₁_ge_one : (1 : ℝ) ≤ z₁ := by
    rw [hz₁]
    exact Real.one_le_rpow hyq_ge_one (by norm_num)
  have hz₁_nonneg : (0 : ℝ) ≤ z₁ := by linarith
  have hz₁_sq : z₁ * z₁ = z := by
    rw [hz₁, hz, ← Real.rpow_add hyq_pos]
    congr 1
    norm_num
  have hz_le_yq : z ≤ y / (q : ℝ) := by
    rw [hz]
    calc
      (y / (q : ℝ)) ^ ((1 : ℝ) / 10) ≤ (y / (q : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hyq_ge_one (by norm_num)
      _ = y / (q : ℝ) := Real.rpow_one _
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.totient_le q
  have hE : (1 : ℝ) ≤ shiuEulerExp f z q := one_le_shiuEulerExp hf z q
  by_cases hz₁_lt : z₁ < 2
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rw [Finset.mem_filter] at hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn.1).1
      obtain ⟨_, hp2, hp_le, _, _⟩ :=
        classII_prime_props hn1 hn.2.2.1 haq hz₁_nonneg hz₁_sq hn.2.2.2.1 hn.2.2.2.2
      have h2_le_z₁ : (2 : ℝ) ≤ z₁ := by
        have h1 : (2 : ℝ) ≤ (Nat.floor z₁ : ℝ) := by exact_mod_cast hp2.trans hp_le
        exact h1.trans (Nat.floor_le hz₁_nonneg)
      linarith
    rw [hS_empty, Finset.sum_empty]
    positivity
  · have hz₁_ge : 2 ≤ z₁ := not_lt.mp hz₁_lt
    have hsum_le_card :
        ∑ n ∈ S, f n ≤
          (S.card : ℝ) * ((3 : ℝ) ^ (3 ^ 640) * x ^ ((1 : ℝ) / 640)) := by
      have hterm : ∀ n ∈ S, f n ≤ (3 : ℝ) ^ (3 ^ 640) * x ^ ((1 : ℝ) / 640) := by
        intro n hn
        have hn_Icc := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
        have hn_le_x : (n : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_Icc).2).trans (Nat.floor_le hx_pos.le)
        have h1 := shiuMult_le_const_mul_rpow hf 640 (by norm_num) hn1
        have h2 : (n : ℝ) ^ ((1 : ℝ) / (640 : ℕ)) ≤ x ^ ((1 : ℝ) / 640) := by
          norm_num
          exact Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_x (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h1 := Finset.sum_le_card_nsmul S f _ hterm
      rwa [nsmul_eq_mul] at h1
    let P : Finset ℕ :=
      (Finset.Icc 2 (Nat.floor z₁)).filter (fun p => Nat.Prime p ∧ Nat.Coprime p q)
    let Sp : ℕ → Finset ℕ := fun p =>
      (Finset.Icc (1 : ℕ) (Nat.floor x)).filter (fun n : ℕ =>
        x - y < (n : ℝ) ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        p ^ minPowGt p (Nat.floor z₁) ∣ n)
    have hS_sub : S ⊆ P.biUnion Sp := by
      intro n hn
      rw [Finset.mem_biUnion]
      have hn_mem := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem.1).1
      obtain ⟨hp_prime, hp2, hp_le, hp_cop, hfac_gt⟩ :=
        classII_prime_props hn1 hn_mem.2.2.1 haq hz₁_nonneg hz₁_sq
          hn_mem.2.2.2.1 hn_mem.2.2.2.2
      refine ⟨(shiuSplitB z n).minFac, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le⟩, hp_prime, hp_cop⟩
      · refine Finset.mem_filter.mpr ⟨hn_mem.1, hn_mem.2.1, hn_mem.2.2.1, ?_⟩
        have hkle : minPowGt (shiuSplitB z n).minFac (Nat.floor z₁) ≤
            n.factorization (shiuSplitB z n).minFac :=
          minPowGt_le hp2 hfac_gt
        exact dvd_trans (Nat.pow_dvd_pow _ hkle) (Nat.ordProj_dvd n _)
    have hcard_le : (S.card : ℝ) ≤ ∑ p ∈ P, ((Sp p).card : ℝ) := by
      have h1 : S.card ≤ ∑ p ∈ P, (Sp p).card :=
        (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have hSp_le : ∀ p ∈ P,
        ((Sp p).card : ℝ) ≤
          (2 * y / (q : ℝ)) *
            ((1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp2, hp_le⟩, hp_prime, hp_cop⟩ := hp
      have hm_pos : 1 ≤ p ^ minPowGt p (Nat.floor z₁) :=
        Nat.one_le_pow _ _ hp_prime.pos
      have hcop_qm : Nat.Coprime q (p ^ minPowGt p (Nat.floor z₁)) :=
        hp_cop.symm.pow_right _
      have hm_le_z : ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ z := by
        have h1 : p ^ minPowGt p (Nat.floor z₁) ≤ Nat.floor z₁ * Nat.floor z₁ :=
          pow_minPowGt_le_sq hp2 hp_le
        have h2 : ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤
            (Nat.floor z₁ : ℝ) * (Nat.floor z₁ : ℝ) := by
          exact_mod_cast h1
        have hfl : (Nat.floor z₁ : ℝ) ≤ z₁ := Nat.floor_le hz₁_nonneg
        have h3 : (Nat.floor z₁ : ℝ) * (Nat.floor z₁ : ℝ) ≤ z₁ * z₁ :=
          mul_le_mul hfl hfl (Nat.cast_nonneg _) hz₁_nonneg
        rw [hz₁_sq] at h3
        exact h2.trans h3
      have hqm_le_y : (q : ℝ) * ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ y := by
        have h1 : ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ) ≤ y / (q : ℝ) :=
          hm_le_z.trans hz_le_yq
        have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
        rwa [mul_div_cancel₀ _ hq_pos.ne'] at h2
      have hcrt := crt_interval_card_le (x := x) (a := a) hq hm_pos hcop_qm hy_pos hqm_le_y
      calc
        ((Sp p).card : ℝ) ≤
            2 * y / ((q : ℝ) * ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ)) := hcrt
        _ = (2 * y / (q : ℝ)) *
            ((1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ)) := by ring
    have hP_bounds : ∀ p ∈ P, 2 ≤ p ∧ p ≤ Nat.floor z₁ := by
      intro p hp
      exact Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hcard_bound :
        (S.card : ℝ) ≤ (2 * y / (q : ℝ)) * (3 * z₁ ^ (-(1 : ℝ) / 2)) := by
      calc
        (S.card : ℝ) ≤ ∑ p ∈ P, ((Sp p).card : ℝ) := hcard_le
        _ ≤ ∑ p ∈ P, (2 * y / (q : ℝ)) *
              ((1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hSp_le
        _ = (2 * y / (q : ℝ)) *
              ∑ p ∈ P, ((1 : ℝ) / ((p ^ minPowGt p (Nat.floor z₁) : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * y / (q : ℝ)) * (3 * z₁ ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (sum_inv_minPowGt_le hz₁_ge hP_bounds) (by positivity)
    have hz₁_pow_bound : z₁ ^ (-(1 : ℝ) / 2) ≤ x ^ (-(1 : ℝ) / 320) := by
      have h1 : x ^ ((1 : ℝ) / 320) ≤ z₁ ^ ((1 : ℝ) / 2) := by
        rw [hz₁, ← Real.rpow_mul hyq_pos.le]
        have hstep : x ^ ((1 : ℝ) / 320) = (x ^ ((1 : ℝ) / 8)) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_mul hx_pos.le]
          congr 1
          norm_num
        rw [hstep, show ((1 : ℝ) / 20) * ((1 : ℝ) / 2) = (1 : ℝ) / 40 by norm_num]
        exact Real.rpow_le_rpow (by positivity) hyq_ge (by norm_num)
      rw [neg_div, neg_div, Real.rpow_neg hz₁_nonneg, Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) h1
    have hcard_x :
        (S.card : ℝ) ≤ 6 * (y / (q : ℝ)) * x ^ (-(1 : ℝ) / 320) := by
      calc
        (S.card : ℝ) ≤ (2 * y / (q : ℝ)) * (3 * z₁ ^ (-(1 : ℝ) / 2)) := hcard_bound
        _ ≤ (2 * y / (q : ℝ)) * (3 * x ^ (-(1 : ℝ) / 320)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz₁_pow_bound (by norm_num))
              (by positivity)
        _ = 6 * (y / (q : ℝ)) * x ^ (-(1 : ℝ) / 320) := by ring
    have hpow_comb : x ^ (-(1 : ℝ) / 320) * x ^ ((1 : ℝ) / 640) = x ^ (-(1 : ℝ) / 640) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      norm_num
    have hlog_bound : x ^ (-(1 : ℝ) / 640) ≤ 640 / Real.log x :=
      rpow_neg_inv_le_div_log hx (by norm_num)
    have hmain1 :
        ∑ n ∈ S, f n ≤ C * (y / ((q : ℝ) * Real.log x)) := by
      calc
        ∑ n ∈ S, f n ≤
            (S.card : ℝ) * ((3 : ℝ) ^ (3 ^ 640) * x ^ ((1 : ℝ) / 640)) := hsum_le_card
        _ ≤ (6 * (y / (q : ℝ)) * x ^ (-(1 : ℝ) / 320)) *
              ((3 : ℝ) ^ (3 ^ 640) * x ^ ((1 : ℝ) / 640)) :=
            mul_le_mul_of_nonneg_right hcard_x (by positivity)
        _ = 6 * (3 : ℝ) ^ (3 ^ 640) * (y / (q : ℝ)) *
              (x ^ (-(1 : ℝ) / 320) * x ^ ((1 : ℝ) / 640)) := by ring
        _ = 6 * (3 : ℝ) ^ (3 ^ 640) * (y / (q : ℝ)) * x ^ (-(1 : ℝ) / 640) := by
            rw [hpow_comb]
        _ ≤ 6 * (3 : ℝ) ^ (3 ^ 640) * (y / (q : ℝ)) * (640 / Real.log x) :=
            mul_le_mul_of_nonneg_left hlog_bound (by positivity)
        _ = C * (y / ((q : ℝ) * Real.log x)) := by
            simp only [C]
            ring
    have hmain2 :
        C * (y / ((q : ℝ) * Real.log x)) ≤
          C * (y / ((Nat.totient q : ℝ) * Real.log x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left hy_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right hphi_le hlog_pos.le)
    have hmain3 :
        C * (y / ((Nat.totient q : ℝ) * Real.log x)) ≤
          C * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q :=
      le_mul_of_one_le_right (by positivity) hE
    exact hmain1.trans (hmain2.trans hmain3)

end Cl3SecondMoment
end
