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
import Formal.Cl3SecondMoment.L1_chebyshev_upper
import Formal.Cl3SecondMoment.L2_3a
import Formal.Cl3SecondMoment.L2_3d

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith

private lemma log_three_le : Real.log 3 ≤ 7 / 6 := by
  have h1 : (3 : ℝ) ≤ Real.exp (7 / 6) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 6) 4
    have hval : (∑ i ∈ Finset.range 4, (7 / 6 : ℝ) ^ i / (i.factorial : ℝ)) = 4033 / 1296 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h1
  rwa [Real.log_exp] at h2

private lemma log_div_le_of_le {u₀ u : ℝ} (hu₀ : 0 < u₀) (hlog : 1 ≤ Real.log u₀) (hu : u₀ ≤ u) :
    u₀ * Real.log u ≤ u * Real.log u₀ := by
  have hdiv : 0 < u / u₀ := div_pos (lt_of_lt_of_le hu₀ hu) hu₀
  have h1 := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (ne_of_gt (lt_of_lt_of_le hu₀ hu)) (ne_of_gt hu₀)] at h1
  have h2 : u₀ * (Real.log u - Real.log u₀) ≤ u₀ * (u / u₀ - 1) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hu₀)
  have h3 : u₀ * (u / u₀ - 1) = u - u₀ := by field_simp
  rw [h3] at h2
  have h4 : u - u₀ ≤ (u - u₀) * Real.log u₀ := le_mul_of_one_le_right (by linarith) hlog
  linarith

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β]
    (I : Finset α) (s : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ I.biUnion s, f b ≤ ∑ a ∈ I, ∑ b ∈ s a, f b := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ s a ∪ I.biUnion s, f b ≤
        (∑ b ∈ s a, f b) + ∑ b ∈ I.biUnion s, f b := by
      have h := Finset.sum_union_inter (s₁ := s a) (s₂ := I.biUnion s) (f := f)
      have hnonneg : 0 ≤ ∑ b ∈ s a ∩ I.biUnion s, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma prod_primeFactors_filter_primeFactors {n : ℕ} (hn : n ≠ 0) (P : ℕ → Prop)
    [DecidablePred P] :
    (∏ p ∈ n.primeFactors.filter P, p ^ n.factorization p) ≠ 0 ∧
      (∏ p ∈ n.primeFactors.filter P, p ^ n.factorization p).primeFactors =
        n.primeFactors.filter P := by
  set M := ∏ p ∈ n.primeFactors.filter P, p ^ n.factorization p
  have hM_pos : 0 < M := by
    apply Finset.prod_pos
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_pos hp'.pos _
  refine ⟨ne_of_gt hM_pos, ?_⟩
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hqM, -⟩
    have hq_ex : ∃ p ∈ n.primeFactors.filter P, q ∣ p ^ n.factorization p :=
      (hq.prime.dvd_finsetProd_iff _).mp hqM
    rcases hq_ex with ⟨p, hp, hqp⟩
    rw [Finset.mem_filter] at hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
    have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqp
    have hEq : q = p := (hp_prime.eq_one_or_self_of_dvd q hqp').resolve_left hq.ne_one
    subst hEq
    exact ⟨Nat.mem_primeFactors.mp hp.1, hp.2⟩
  · rintro ⟨⟨hq, hqn, -⟩, hPq⟩
    refine ⟨hq, ?_, ne_of_gt hM_pos⟩
    have hmem : q ∈ n.primeFactors.filter P :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩, hPq⟩
    have hpos : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn).mp hqn
    have hdvd1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    exact dvd_trans hdvd1 (Finset.dvd_prod_of_mem _ hmem)

private lemma shiuSplit_props (z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    shiuSplitA z n * shiuSplitB z n = n ∧
    1 ≤ shiuSplitA z n ∧
    1 ≤ shiuSplitB z n ∧
    Nat.Coprime (shiuSplitA z n) (shiuSplitB z n) ∧
    (shiuSplitB z n ≠ 1 →
      ∀ p ∈ (shiuSplitA z n).primeFactors, p < (shiuSplitB z n).minFac) := by
  have hn0 : n ≠ 0 := by omega
  set c := shiuSplitCutoff z n
  set a' := shiuSplitA z n
  set b' := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ c), p ^ n.factorization p
  have ha'_eq : a' = ∏ p ∈ n.primeFactors.filter (fun p => p ≤ c), p ^ n.factorization p := rfl
  have hprod : a' * b' = n := by
    rw [ha'_eq]
    rw [Finset.prod_filter_mul_prod_filter_not]
    rw [← Nat.support_factorization, ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hn0]
  have ha'_props := prod_primeFactors_filter_primeFactors hn0 (fun p => p ≤ c)
  have hb'_props := prod_primeFactors_filter_primeFactors hn0 (fun p => ¬ p ≤ c)
  have ha'_pos : 0 < a' := Nat.pos_of_ne_zero ha'_props.1
  have hb_eq : shiuSplitB z n = b' := by
    change n / a' = b'
    rw [← hprod, Nat.mul_div_cancel_left b' ha'_pos]
  have hb'_pos : 0 < b' := Nat.pos_of_ne_zero hb'_props.1
  have hcop : Nat.Coprime a' b' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd a' b').minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne
    have hpdvd : p ∣ Nat.gcd a' b' := Nat.minFac_dvd _
    have hpa : p ∈ a'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_left _ _), ha'_props.1⟩
    have hpb : p ∈ b'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd (Nat.gcd_dvd_right _ _), hb'_props.1⟩
    rw [ha'_eq, ha'_props.2, Finset.mem_filter] at hpa
    rw [hb'_props.2, Finset.mem_filter] at hpb
    exact hpb.2 hpa.2
  refine ⟨by rw [hb_eq]; exact hprod, ha'_pos, by rw [hb_eq]; exact hb'_pos,
    by rw [hb_eq]; exact hcop, ?_⟩
  rw [hb_eq]
  intro hb1 p hp
  rw [ha'_eq, ha'_props.2, Finset.mem_filter] at hp
  have hmin : b'.minFac ∈ b'.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hb1, Nat.minFac_dvd b', hb'_props.1⟩
  rw [hb'_props.2, Finset.mem_filter] at hmin
  omega

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private lemma bigOmega_prime {p : ℕ} (hp : Nat.Prime p) :
    bigOmega p = 1 := by
  unfold bigOmega
  have hprod := Nat.prod_primeFactorsList hp.ne_zero
  cases h : p.primeFactorsList with
  | nil =>
    rw [h] at hprod
    exact absurd hprod.symm hp.ne_one
  | cons q l =>
    rw [h, List.prod_cons] at hprod
    have hq : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
    have hql : q ∣ p := ⟨l.prod, hprod.symm⟩
    have hqp : q = p := (hp.eq_one_or_self_of_dvd q hql).resolve_left hq.ne_one
    rw [hqp] at hprod
    have hl1 : l.prod = 1 := by
      have : p * l.prod = p * 1 := by simpa using hprod
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    cases hl : l with
    | nil => simp
    | cons r t =>
      rw [hl, List.prod_cons] at hl1
      have hr : Nat.Prime r := Nat.prime_of_mem_primeFactorsList (by rw [h, hl]; simp)
      have : r ∣ 1 := ⟨t.prod, hl1.symm⟩
      exact absurd this hr.not_dvd_one

private lemma bigOmega_prime_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    bigOmega (p ^ e) = e := by
  induction e with
  | zero => simp [bigOmega]
  | succ e ih =>
    rw [pow_succ, bigOmega_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero, ih, bigOmega_prime hp]

private lemma isShiuMult_le_three_pow_bigOmega {f : ℕ → ℝ} (hf : IsShiuMult f) :
    ∀ m : ℕ, 1 ≤ m → f m ≤ (3 : ℝ) ^ (bigOmega m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      simp [hf.map_one, bigOmega]
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      have hm0 : m ≠ 0 := by omega
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      set e := m.factorization p
      have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hm0).mp hpdvd
      have hpedvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ e
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hpedvd
      have hm'0 : m' ≠ 0 := by
        intro h
        rw [h, mul_zero] at hmul
        exact hm0 hmul.symm
      have hm'lt : m' < m := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        exact Nat.div_lt_self (by omega) hpe_gt
      have hcop : Nat.Coprime (p ^ e) m' :=
        (Nat.coprime_ordCompl hp hm0).pow_left e
      have hfm : f m = f (p ^ e) * f m' := by
        rw [← hmul, hf.map_mul_of_coprime hcop]
      have hfpe : f (p ^ e) ≤ (3 : ℝ) ^ e := by
        by_cases he_eq : e = 1
        · rw [he_eq, pow_one, pow_one]
          exact hf.prime_le_three hp
        · rw [hf.prime_pow_eq_one hp (by omega)]
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
      have hfm' : f m' ≤ (3 : ℝ) ^ bigOmega m' := ih m' hm'lt (Nat.pos_of_ne_zero hm'0)
      have hbo : bigOmega m = e + bigOmega m' := by
        rw [← hmul, bigOmega_mul (pow_ne_zero e hp.ne_zero) hm'0, bigOmega_prime_pow hp e]
      rw [hfm, hbo, pow_add]
      exact mul_le_mul hfpe hfm' (hf.nonneg m') (by positivity)

private lemma pow_length_le_prod {w : ℝ} (hw : 0 ≤ w) :
    ∀ l : List ℕ, (∀ p ∈ l, w ≤ (p : ℝ)) → w ^ l.length ≤ (l.prod : ℝ)
  | [], _ => by simp
  | p :: l, hmin => by
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    exact mul_le_mul (hmin p (by simp))
      (pow_length_le_prod hw l fun q hq => hmin q (by simp [hq]))
      (pow_nonneg hw _) (by positivity)

private lemma rpow_bigOmega_le_of_minFac {b : ℕ} (hb : b ≠ 0) {w : ℝ} (hw : 0 ≤ w)
    (hmin : ∀ p ∈ b.primeFactorsList, w ≤ (p : ℝ)) :
    w ^ (bigOmega b) ≤ (b : ℝ) := by
  have h := pow_length_le_prod hw b.primeFactorsList hmin
  rwa [Nat.prod_primeFactorsList hb] at h

private lemma coprime_divisors_sum {a b : ℕ} (hab : Nat.Coprime a b) (F : ℕ → ℝ) :
    ∑ d ∈ (a * b).divisors, F d =
      ∑ x ∈ a.divisors ×ˢ b.divisors, F (x.1 * x.2) := by
  symm
  refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
  · intro x hx y hy hxy
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx hy
    have h1 : x.1 = y.1 := by
      have hcx : Nat.Coprime x.2 a := hab.symm.coprime_dvd_left hx.2.1
      have hcy : Nat.Coprime y.2 a := hab.symm.coprime_dvd_left hy.2.1
      have gx : Nat.gcd (x.1 * x.2) a = x.1 := by
        rw [hcx.gcd_mul_right_cancel, Nat.gcd_eq_left hx.1.1]
      have gy : Nat.gcd (y.1 * y.2) a = y.1 := by
        rw [hcy.gcd_mul_right_cancel, Nat.gcd_eq_left hy.1.1]
      rw [← gx, hxy, gy]
    have h2 : x.2 = y.2 := by
      have hcx : Nat.Coprime x.1 b := hab.coprime_dvd_left hx.1.1
      have hcy : Nat.Coprime y.1 b := hab.coprime_dvd_left hy.1.1
      have gx : Nat.gcd (x.1 * x.2) b = x.2 := by
        rw [hcx.gcd_mul_left_cancel, Nat.gcd_eq_left hx.2.1]
      have gy : Nat.gcd (y.1 * y.2) b = y.2 := by
        rw [hcy.gcd_mul_left_cancel, Nat.gcd_eq_left hy.2.1]
      rw [← gx, hxy, gy]
    exact Prod.ext h1 h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hd.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hd.2
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
    · dsimp only
      rw [← hab.gcd_mul d, Nat.gcd_eq_left hd.1]

private lemma tau_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (tau (a * b) : ℝ) = (tau a : ℝ) * (tau b : ℝ) := by
  have h := coprime_divisors_sum hab (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Nat.cast_mul] at h
  exact h

private lemma sum_tau_divisors_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, (tau d : ℝ)) =
      (∑ d ∈ a.divisors, (tau d : ℝ)) * (∑ d ∈ b.divisors, (tau d : ℝ)) := by
  rw [coprime_divisors_sum hab (fun d => (tau d : ℝ))]
  rw [Finset.sum_product]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hd₁a : d₁ ∣ a := (Nat.mem_divisors.mp hd₁).1
  have hd₂b : d₂ ∣ b := (Nat.mem_divisors.mp hd₂).1
  exact tau_mul_of_coprime ((hab.coprime_dvd_left hd₁a).coprime_dvd_right hd₂b)

private lemma isShiuMult_le_sum_tau_divisors {f : ℕ → ℝ} (hf : IsShiuMult f) :
    ∀ m : ℕ, 1 ≤ m → f m ≤ ∑ d ∈ m.divisors, (tau d : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      simp [hf.map_one, tau]
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      have hm0 : m ≠ 0 := by omega
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      set e := m.factorization p
      have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hm0).mp hpdvd
      have hpedvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ e
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hpedvd
      have hm'0 : m' ≠ 0 := by
        intro h
        rw [h, mul_zero] at hmul
        exact hm0 hmul.symm
      have hm'lt : m' < m := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        exact Nat.div_lt_self (by omega) hpe_gt
      have hcop : Nat.Coprime (p ^ e) m' :=
        (Nat.coprime_ordCompl hp hm0).pow_left e
      have hfpe : f (p ^ e) ≤ ∑ d ∈ (p ^ e).divisors, (tau d : ℝ) := by
        by_cases he_eq : e = 1
        · rw [he_eq, pow_one, hp.divisors, Finset.sum_pair hp.ne_one.symm]
          have htau1 : tau 1 = 1 := by simp [tau]
          have htaup : tau p = 2 := by
            simp [tau, hp.divisors, Finset.card_pair hp.ne_one.symm]
          rw [htau1, htaup]
          have := hf.prime_le_three hp
          push_cast
          linarith
        · rw [hf.prime_pow_eq_one hp (by omega)]
          have h1mem : 1 ∈ (p ^ e).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero e hp.ne_zero)
          have htau1 : (tau 1 : ℝ) = 1 := by simp [tau]
          rw [← htau1]
          exact Finset.single_le_sum (fun d _ => Nat.cast_nonneg _) h1mem
      have hfm' := ih m' hm'lt (Nat.pos_of_ne_zero hm'0)
      rw [← hmul, hf.map_mul_of_coprime hcop, sum_tau_divisors_mul hcop]
      exact mul_le_mul hfpe hfm' (hf.nonneg m') (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private lemma sum_isShiuMult_le {f : ℕ → ℝ} (hf : IsShiuMult f) {z : ℝ} (hz : 1 ≤ z) :
    ∑ m ∈ Finset.Icc 1 (Nat.floor z), f m ≤ z * (1 + Real.log z) ^ 2 := by
  set N := Nat.floor z
  have h1 : ∑ m ∈ Finset.Icc 1 N, f m ≤ ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, (tau d : ℝ) :=
    Finset.sum_le_sum fun m hm => isShiuMult_le_sum_tau_divisors hf m (Finset.mem_Icc.mp hm).1
  have h2 : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, (tau d : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ m then (tau d : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdm, hm0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), le_trans (Nat.le_of_dvd (by omega) hdm) hmN⟩, hdm⟩
    · rintro ⟨⟨_, _⟩, hdm⟩
      exact ⟨hdm, by omega⟩
  rw [h2, Finset.sum_comm] at h1
  have h3 : ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if d ∣ m then (tau d : ℝ) else 0) ≤
      ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) * (z / (d : ℝ)) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hcard : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤ N / d := by
      have hcard_eq : (Finset.Icc 1 (N / d)).card = N / d := by simp
      rw [← hcard_eq]
      refine Finset.card_le_card_of_injOn (fun m => m / d) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        rcases hm with ⟨⟨hm1, hmN⟩, hdm⟩
        have hmd_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega)
        exact ⟨hmd_pos, Nat.div_le_div_right hmN⟩
      · intro m₁ hm₁ m₂ hm₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have h1' : m₁ / d * d = m₁ := Nat.div_mul_cancel hm₁.2
        have h2' : m₂ / d * d = m₂ := Nat.div_mul_cancel hm₂.2
        rw [← h1', ← h2', hEq]
    calc
      (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ)
          ≤ ((N / d : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ ≤ z / (d : ℝ) := by
          gcongr
          exact Nat.floor_le (by linarith)
  have h4 : ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) * (z / (d : ℝ)) =
      z * ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have h5 := (harmonic_and_power_sum_bounds.2.2.2 z hz).2
  calc
    ∑ m ∈ Finset.Icc 1 N, f m
        ≤ ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) * (z / (d : ℝ)) := le_trans h1 h3
    _ = z * ∑ d ∈ Finset.Icc 1 N, (tau d : ℝ) / (d : ℝ) := h4
    _ ≤ z * (1 + Real.log z) ^ 2 := mul_le_mul_of_nonneg_left h5 (by linarith)

private lemma exists_interval_step {g : ℕ → ℕ} {M p : ℕ} (hM : 2 ≤ M)
    (hlo : g (M + 1) < p) (hhi : p ≤ g 2) :
    ∃ s ∈ Finset.Icc 2 M, g (s + 1) < p ∧ p ≤ g s := by
  induction M, hM using Nat.le_induction with
  | base => exact ⟨2, by simp, hlo, hhi⟩
  | succ k hk ih =>
    by_cases hp : p ≤ g (k + 1)
    · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hlo, hp⟩
    · rcases ih (by omega) with ⟨s, hs, h1, h2⟩
      rw [Finset.mem_Icc] at hs
      exact ⟨s, Finset.mem_Icc.mpr ⟨hs.1, by omega⟩, h1, h2⟩

private lemma two_rpow_neg_three_fourths_le : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
  have h1 : (4 / 3 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
  have h2 : ((4 / 3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hL : ((4 / 3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 4 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  have hR : ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hL, hR] at h2
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : ((2 : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h2
  linarith

private lemma exp_sub_one_le_mul_exp {t B : ℝ} (ht0 : 0 ≤ t) (htB : t ≤ B) :
    Real.exp t - 1 ≤ Real.exp B * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have h3 : Real.exp t - 1 ≤ t * Real.exp t := by linarith
  have h4 : t * Real.exp t ≤ t * Real.exp B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htB) ht0
  linarith

private lemma sum_Icc_mul_exp_neg_ten_le (M : ℕ) :
    ∑ s ∈ Finset.Icc 2 M, ((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ)) ≤ 2 := by
  have hexp9 : Real.exp (-9 : ℝ) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 9 := by
      have := Real.add_one_le_exp (9 : ℝ)
      linarith
    rw [Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1
    linarith
  have hterm : ∀ s : ℕ, ((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ)) ≤ (1 / 2 : ℝ) ^ s := by
    intro s
    have hs1 : ((s + 1 : ℕ) : ℝ) ≤ Real.exp (s : ℝ) := by
      push_cast
      linarith [Real.add_one_le_exp (s : ℝ)]
    calc
      ((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ))
          ≤ Real.exp (s : ℝ) * Real.exp (-10 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hs1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((-9 : ℝ) * (s : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
      _ = (Real.exp (-9 : ℝ)) ^ s := by
            rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp9 s
  have hsub : Finset.Icc 2 M ⊆ Finset.range (M + 1) := by
    intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  calc
    ∑ s ∈ Finset.Icc 2 M, ((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ))
        ≤ ∑ s ∈ Finset.Icc 2 M, (1 / 2 : ℝ) ^ s := Finset.sum_le_sum fun s _ => hterm s
    _ ≤ ∑ s ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hden : ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by
          ring
        rw [hden]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
        linarith

private lemma sum_prime_rpow_neg_three_halves_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hbound := harmonic_and_power_sum_bounds.2.2.1 (3 / 2 : ℝ) (by norm_num)
  have hsum_nat : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) := hbound.1
  have hsum_sub : Summable (fun m : {n : ℕ // (1 : ℝ) < (n : ℝ)} => (m.1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hsum_nat.subtype _
  have htsum_le := hbound.2 1 le_rfl
  let emb : {p // p ∈ P} ↪ {n : ℕ // (1 : ℝ) < (n : ℝ)} :=
    ⟨fun x => ⟨x.1, by
        have hp : 2 ≤ x.1 := (hP x.1 x.2).two_le
        have : (2 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hp
        linarith⟩,
     fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let P' : Finset {n : ℕ // (1 : ℝ) < (n : ℝ)} := P.attach.map emb
  have hEq : ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) = ∑ m ∈ P', (m.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Finset.sum_map]
    dsimp only [emb, Function.Embedding.coeFn_mk]
    exact (Finset.sum_attach P (fun p => (p : ℝ) ^ (-(3 / 2 : ℝ)))).symm
  rw [hEq]
  calc
    ∑ m ∈ P', (m.1 : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑' (m : {n : ℕ // (1 : ℝ) < (n : ℝ)}), (m.1 : ℝ) ^ (-(3 / 2 : ℝ)) :=
          hsum_sub.sum_le_tsum P' (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) * (1 : ℝ) ^ (1 - (3 / 2 : ℝ)) := htsum_le
    _ = 3 := by norm_num

private lemma local_euler_factor_bound {f : ℕ → ℝ} (hf : IsShiuMult f)
    {p : ℕ} (hp : Nat.Prime p) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    Summable (fun e : ℕ => f (p ^ e) * ((p ^ e : ℕ) : ℝ) ^ (η - 1)) ∧
    ∑' e : ℕ, f (p ^ e) * ((p ^ e : ℕ) : ℝ) ^ (η - 1) ≤
      1 + f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) + 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (le_of_lt hp_pos) _
  have hr_le : r ≤ 3 / 4 := by
    calc
      r = (p : ℝ) ^ (-(3 / 4 : ℝ)) := rfl
      _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      _ ≤ 3 / 4 := two_rpow_neg_three_fourths_le
  have hr1 : r < 1 := by linarith
  have hpow_eq : ∀ e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (η - 1) = ((p : ℝ) ^ (η - 1)) ^ e := by
    intro e
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos), mul_comm,
        Real.rpow_mul (le_of_lt hp_pos), Real.rpow_natCast]
  have hbase_le : (p : ℝ) ^ (η - 1) ≤ r :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hbase_nonneg : 0 ≤ (p : ℝ) ^ (η - 1) := Real.rpow_nonneg (le_of_lt hp_pos) _
  have hterm_le : ∀ e : ℕ, f (p ^ e) * ((p ^ e : ℕ) : ℝ) ^ (η - 1) ≤ 3 * r ^ e := by
    intro e
    rw [hpow_eq]
    have hfe : f (p ^ e) ≤ 3 := by
      cases e with
      | zero => simp [hf.map_one]
      | succ e' =>
        cases e' with
        | zero => simpa using hf.prime_le_three hp
        | succ e'' => rw [hf.prime_pow_eq_one hp (by omega)]; norm_num
    exact mul_le_mul hfe (pow_le_pow_left₀ hbase_nonneg hbase_le e)
      (pow_nonneg hbase_nonneg e) (by norm_num)
  have hgeom : Summable (fun e : ℕ => r ^ e) := summable_geometric_of_lt_one hr0 hr1
  have hsum : Summable (fun e : ℕ => f (p ^ e) * ((p ^ e : ℕ) : ℝ) ^ (η - 1)) :=
    Summable.of_nonneg_of_le (fun e => mul_nonneg (hf.nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hterm_le (hgeom.mul_left 3)
  refine ⟨hsum, ?_⟩
  have hsum1 : Summable (fun e : ℕ => f (p ^ (e + 1)) * ((p ^ (e + 1) : ℕ) : ℝ) ^ (η - 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun e : ℕ => f (p ^ (e + 2)) * ((p ^ (e + 2) : ℕ) : ℝ) ^ (η - 1)) :=
    (summable_nat_add_iff 2).mpr hsum
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have h0 : f (p ^ 0) * ((p ^ 0 : ℕ) : ℝ) ^ (η - 1) = 1 := by
    simp [hf.map_one]
  have h1 : f (p ^ 1) * ((p ^ 1 : ℕ) : ℝ) ^ (η - 1) =
      f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) := by
    rw [pow_one, Real.rpow_sub hp_pos, Real.rpow_one]
    field_simp [ne_of_gt hp_pos]
    ring
  have htail_le : ∑' e : ℕ, f (p ^ (e + 2)) * ((p ^ (e + 2) : ℕ) : ℝ) ^ (η - 1) ≤
      4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hgeom2 : Summable (fun e : ℕ => r ^ 2 * r ^ e) := hgeom.mul_left (r ^ 2)
    have hle_pt : ∀ e : ℕ,
        f (p ^ (e + 2)) * ((p ^ (e + 2) : ℕ) : ℝ) ^ (η - 1) ≤ r ^ 2 * r ^ e := by
      intro e
      rw [hf.prime_pow_eq_one hp (by omega), one_mul, hpow_eq]
      calc
        ((p : ℝ) ^ (η - 1)) ^ (e + 2) ≤ r ^ (e + 2) :=
          pow_le_pow_left₀ hbase_nonneg hbase_le (e + 2)
        _ = r ^ 2 * r ^ e := by ring
    calc
      ∑' e : ℕ, f (p ^ (e + 2)) * ((p ^ (e + 2) : ℕ) : ℝ) ^ (η - 1)
          ≤ ∑' e : ℕ, r ^ 2 * r ^ e := hsum2.tsum_le_tsum hle_pt hgeom2
      _ = r ^ 2 * ∑' e : ℕ, r ^ e := tsum_mul_left
      _ = r ^ 2 * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
      _ ≤ r ^ 2 * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
          have h1mr : (1 / 4 : ℝ) ≤ 1 - r := by linarith
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) h1mr
          linarith
      _ = 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have hr2 : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
            norm_num
          rw [hr2]; ring
  rw [h0, h1]
  linarith

private lemma main_term_s_bound {f : ℕ → ℝ} (hf : IsShiuMult f)
    {z z₁ u_s : ℝ} {q s : ℕ}
    (hz_gt1 : 1 < z)
    (hz₁ : z₁ = z ^ ((1 : ℝ) / 2))
    (hu_s : u_s = z ^ ((1 : ℝ) / (s : ℝ)))
    (hs2 : 2 ≤ s)
    (hu_s_ge : 2 ≤ u_s)
    (hη_le : 300 * (s : ℝ) / Real.log z ≤ 1 / 4) :
    let A_s := (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
      (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor u_s)
    ∑ a' ∈ A_s, f a' / (a' : ℝ) ≤
      Real.exp (-150 * (s : ℝ)) * Real.exp (2700 * Real.exp 300 + 12) * shiuEulerExp f z q := by
  intro A_s
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz_gt1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz₁_pos : 0 < z₁ := by rw [hz₁]; exact Real.rpow_pos_of_pos hz_pos _
  set η : ℝ := 300 * (s : ℝ) / Real.log z
  have hη0 : 0 < η := by positivity
  have hz₁_rpow : z₁ ^ (-η) = Real.exp (-150 * (s : ℝ)) := by
    rw [hz₁, ← Real.rpow_mul (le_of_lt hz_pos), Real.rpow_def_of_pos hz_pos]
    congr 1
    dsimp only [η]
    field_simp [ne_of_gt hlogz_pos]
    ring
  let g : ℕ → ℝ := fun m => f m * (m : ℝ) ^ (η - 1)
  have hstep1 : ∑ a' ∈ A_s, f a' / (a' : ℝ) ≤ Real.exp (-150 * (s : ℝ)) * ∑ a' ∈ A_s, g a' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' ha' => ?_
    have ha'_gt : z₁ < (a' : ℝ) :=
      (Nat.floor_lt (le_of_lt hz₁_pos)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1).1
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := lt_trans hz₁_pos ha'_gt
    have hratio_ge : (1 : ℝ) ≤ ((a' : ℝ) / z₁) ^ η :=
      Real.one_le_rpow ((one_le_div hz₁_pos).mpr (le_of_lt ha'_gt)) (le_of_lt hη0)
    have heq : Real.exp (-150 * (s : ℝ)) * g a' = (f a' / (a' : ℝ)) * ((a' : ℝ) / z₁) ^ η := by
      rw [← hz₁_rpow]
      dsimp only [g]
      rw [Real.div_rpow (le_of_lt ha'_pos) (le_of_lt hz₁_pos),
          Real.rpow_neg (le_of_lt hz₁_pos), Real.rpow_sub ha'_pos, Real.rpow_one]
      ring
    rw [heq]
    exact le_mul_of_one_le_right (div_nonneg (hf.nonneg a') (le_of_lt ha'_pos)) hratio_ge
  let P_s : Finset ℕ := (Finset.Iic (Nat.floor u_s)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q)
  have hP_prime : ∀ p ∈ P_s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hrankin : ∑ a' ∈ A_s, g a' ≤ ∏ p ∈ P_s, ∑' e : ℕ, g (p ^ e) := by
    refine (rankin_smooth_count P_s hP_prime).2.2 g ?_ ?_ ?_ ?_ A_s ?_
    · intro m _
      exact mul_nonneg (hf.nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    · simp [g, hf.map_one]
    · intro a b ha hb hab
      dsimp only [g]
      rw [hf.map_mul_of_coprime hab, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      ring
    · intro p hp
      exact (local_euler_factor_bound hf (hP_prime p hp) hη0 hη_le).1
    · intro a' ha'
      have ha'1 := (Finset.mem_filter.mp ha').1
      have ha'2 := (Finset.mem_filter.mp ha').2
      have ha'_pos : 0 < a' := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha'1).1
      refine ⟨ha'_pos, fun p hp => ?_⟩
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ a' := Nat.dvd_of_mem_primeFactors hp
      have hp_ndvd : ¬ p ∣ q := by
        intro hpq
        have hdvd_gcd : p ∣ Nat.gcd a' q := Nat.dvd_gcd hp_dvd hpq
        rw [ha'2.1.gcd_eq_one] at hdvd_gcd
        exact hp_prime.not_dvd_one hdvd_gcd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (ha'2.2 p hp), hp_prime, hp_ndvd⟩
  have hprod_le : ∏ p ∈ P_s, (∑' e : ℕ, g (p ^ e)) ≤
      Real.exp (∑ p ∈ P_s,
        (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) + 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    rw [Real.exp_sum]
    have hXnn : ∀ p ∈ P_s, 0 ≤ ∑' e : ℕ, g (p ^ e) := fun p _ =>
      tsum_nonneg fun e => mul_nonneg (hf.nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hXY : ∀ p ∈ P_s, (∑' e : ℕ, g (p ^ e)) ≤
        Real.exp (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) +
          4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro p hp
      have hloc := (local_euler_factor_bound hf (hP_prime p hp) hη0 hη_le).2
      have hexp := Real.add_one_le_exp
        (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) + 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)))
      linarith
    have hmain : ∀ t : Finset ℕ, (∀ p ∈ t, 0 ≤ ∑' e : ℕ, g (p ^ e)) →
        (∀ p ∈ t, (∑' e : ℕ, g (p ^ e)) ≤
          Real.exp (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) +
            4 * (p : ℝ) ^ (-(3 / 2 : ℝ)))) →
        ∏ p ∈ t, (∑' e : ℕ, g (p ^ e)) ≤
          ∏ p ∈ t, Real.exp (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) +
            4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro t
      induction t using Finset.induction with
      | empty => intro _ _; simp
      | insert a t' ha ih =>
        intro hnn hle
        have hlt' : ∀ p ∈ t', (∑' e : ℕ, g (p ^ e)) ≤
            Real.exp (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) +
              4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := fun p hp => hle p (by simp [hp])
        have hnn' : ∀ p ∈ t', 0 ≤ ∑' e : ℕ, g (p ^ e) := fun p hp => hnn p (by simp [hp])
        simp only [Finset.prod_insert ha]
        refine mul_le_mul (hle a (by simp)) (ih hnn' hlt') ?_ ?_
        · exact Finset.prod_nonneg hnn'
        · exact le_of_lt (Real.exp_pos _)
    exact hmain P_s hXnn hXY
  have hsum_split : ∑ p ∈ P_s,
      (f p / (p : ℝ) + f p * ((p : ℝ) ^ η - 1) / (p : ℝ) + 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) =
      (∑ p ∈ P_s, f p / (p : ℝ)) +
      (∑ p ∈ P_s, f p * ((p : ℝ) ^ η - 1) / (p : ℝ)) +
      (∑ p ∈ P_s, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simp only [Finset.sum_add_distrib]
  have hsum1 : ∑ p ∈ P_s, f p / (p : ℝ) ≤
      ∑ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q),
        f p / (p : ℝ) := by
    have hus_le_z : u_s ≤ z := by
      rw [hu_s]
      calc
        z ^ ((1 : ℝ) / (s : ℝ)) ≤ z ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hz_gt1) ?_
          rw [div_le_one hs_pos]
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
          linarith
        _ = z := Real.rpow_one z
    have hsub : P_s ⊆ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q) := by
      intro p hp
      simp only [P_s, Finset.mem_filter, Finset.mem_Iic, Finset.mem_range] at hp ⊢
      have hfl : Nat.floor u_s ≤ Nat.floor z := Nat.floor_mono hus_le_z
      exact ⟨by omega, hp.2⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => div_nonneg (hf.nonneg p) (Nat.cast_nonneg p))
  have hsum2 : ∑ p ∈ P_s, f p * ((p : ℝ) ^ η - 1) / (p : ℝ) ≤ 2700 * Real.exp 300 := by
    have hlog_us : Real.log u_s = Real.log z / (s : ℝ) := by
      rw [hu_s, Real.log_rpow hz_pos]
      ring
    have hpt : ∀ p ∈ P_s, f p * ((p : ℝ) ^ η - 1) / (p : ℝ) ≤
        (3 * Real.exp 300 * η) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      have hp_prime : Nat.Prime p := hP_prime p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
        have : 1 ≤ p := hp_prime.one_le
        exact_mod_cast this
      have hp_le_us : (p : ℝ) ≤ u_s := by
        have hle : p ≤ Nat.floor u_s := Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1
        exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (by linarith))
      have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log u_s := Real.log_le_log hp_pos hp_le_us
      set t := η * Real.log (p : ℝ)
      have ht0 : 0 ≤ t := mul_nonneg (le_of_lt hη0) hlogp_nonneg
      have ht300 : t ≤ 300 := by
        calc
          t = η * Real.log (p : ℝ) := rfl
          _ ≤ η * Real.log u_s := mul_le_mul_of_nonneg_left hlogp_le (le_of_lt hη0)
          _ = (300 * (s : ℝ) / Real.log z) * (Real.log z / (s : ℝ)) := by rw [hlog_us]
          _ = 300 := by field_simp [ne_of_gt hlogz_pos, ne_of_gt hs_pos]
      have hprpow : (p : ℝ) ^ η - 1 ≤ Real.exp 300 * t := by
        rw [Real.rpow_def_of_pos hp_pos, mul_comm]
        exact exp_sub_one_le_mul_exp ht0 ht300
      have hfp3 : f p ≤ 3 := hf.prime_le_three hp_prime
      have h1 : f p * ((p : ℝ) ^ η - 1) ≤ 3 * (Real.exp 300 * t) :=
        mul_le_mul hfp3 hprpow (by
          have : (1 : ℝ) ≤ (p : ℝ) ^ η := Real.one_le_rpow hp_ge1 (le_of_lt hη0)
          linarith) (by norm_num)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hp_pos)
      calc
        f p * ((p : ℝ) ^ η - 1) / (p : ℝ)
            ≤ 3 * (Real.exp 300 * (η * Real.log (p : ℝ))) / (p : ℝ) := h2
        _ = (3 * Real.exp 300 * η) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hsub_prime : P_s ⊆ (Finset.Iic (Nat.floor u_s)).filter Nat.Prime := by
      intro p hp
      simp only [P_s, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    have hcheb := (sum_log_prime_div_prime_le u_s hu_s_ge).1.trans (sum_log_prime_div_prime_le u_s hu_s_ge).2
    calc
      ∑ p ∈ P_s, f p * ((p : ℝ) ^ η - 1) / (p : ℝ)
          ≤ ∑ p ∈ P_s, (3 * Real.exp 300 * η) * (Real.log (p : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hpt
      _ = (3 * Real.exp 300 * η) * ∑ p ∈ P_s, Real.log (p : ℝ) / (p : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ (3 * Real.exp 300 * η) *
            ∑ p ∈ (Finset.Iic (Nat.floor u_s)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_prime (fun p hp _ => ?_)
            have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
            exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)
      _ ≤ (3 * Real.exp 300 * η) * (3 * Real.log u_s) :=
            mul_le_mul_of_nonneg_left hcheb (by positivity)
      _ = 2700 * Real.exp 300 := by
            rw [hlog_us]
            dsimp only [η]
            field_simp [ne_of_gt hlogz_pos, ne_of_gt hs_pos]
            ring
  have hsum3 : ∑ p ∈ P_s, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 12 := by
    rw [← Finset.mul_sum]
    have := sum_prime_rpow_neg_three_halves_le P_s hP_prime
    linarith
  have hcomb : ∑ a' ∈ A_s, g a' ≤ Real.exp (2700 * Real.exp 300 + 12) * shiuEulerExp f z q := by
    calc
      ∑ a' ∈ A_s, g a'
          ≤ ∏ p ∈ P_s, ∑' e : ℕ, g (p ^ e) := hrankin
      _ ≤ Real.exp ((∑ p ∈ P_s, f p / (p : ℝ)) +
            (∑ p ∈ P_s, f p * ((p : ℝ) ^ η - 1) / (p : ℝ)) +
            (∑ p ∈ P_s, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
            rw [← hsum_split]; exact hprod_le
      _ ≤ Real.exp ((∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
            (fun p => Nat.Prime p ∧ ¬ p ∣ q), f p / (p : ℝ)) + (2700 * Real.exp 300 + 12)) := by
            apply Real.exp_le_exp.mpr
            linarith
      _ = Real.exp (2700 * Real.exp 300 + 12) * shiuEulerExp f z q := by
            unfold shiuEulerExp
            rw [Real.exp_add, mul_comm]
  calc
    ∑ a' ∈ A_s, f a' / (a' : ℝ)
        ≤ Real.exp (-150 * (s : ℝ)) * ∑ a' ∈ A_s, g a' := hstep1
    _ ≤ Real.exp (-150 * (s : ℝ)) * (Real.exp (2700 * Real.exp 300 + 12) * shiuEulerExp f z q) :=
        mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-150 * (s : ℝ)) * Real.exp (2700 * Real.exp 300 + 12) * shiuEulerExp f z q := by
        ring

private lemma coprime_of_modEq_gcd_one {n q : ℕ} {a : ℤ}
    (hmod : (n : ℤ) ≡ a [ZMOD (q : ℤ)]) (haq : Int.gcd a (q : ℤ) = 1) :
    Nat.Coprime n q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd n q
  have hdn : d ∣ n := Nat.gcd_dvd_left n q
  have hdq : d ∣ q := Nat.gcd_dvd_right n q
  have hda : (d : ℤ) ∣ a := by
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    have h1 : a = (n : ℤ) + (q : ℤ) * k := by linarith
    rw [h1]
    exact dvd_add (Int.natCast_dvd_natCast.mpr hdn)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdq) k)
  have hda' : d ∣ a.natAbs := Int.natCast_dvd.mp hda
  have hdgcd : d ∣ Int.gcd a (q : ℤ) := by
    change d ∣ Nat.gcd a.natAbs (q : ℤ).natAbs
    rw [Int.natAbs_natCast]
    exact Nat.dvd_gcd hda' hdq
  rw [haq] at hdgcd
  exact Nat.dvd_one.mp hdgcd

private lemma shiu_class_III_slice_bound
    {f : ℕ → ℝ} (hf : IsShiuMult f)
    {x y z z₁ : ℝ} {q s : ℕ} {a : ℤ}
    (hx_pos : 0 < x) (hyx : y ≤ x) (hq : 1 ≤ q) (haq : Int.gcd a (q : ℤ) = 1)
    (hy_pos : 0 < y) (hlogx_pos : 0 < Real.log x)
    (hz_pos : 0 < z) (hlogz_ge : Real.log x / 80 ≤ Real.log z) (hlogz_pos : 0 < Real.log z)
    (hs2 : 2 ≤ s)
    (hlogws_ge : (600 : ℝ) ≤ Real.log (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ)))) :
    let u_s := z ^ ((1 : ℝ) / (s : ℝ))
    let w_s := z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))
    let S_s := (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter (fun n : ℕ =>
        (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        Nat.floor w_s < (shiuSplitB z n).minFac ∧
        (shiuSplitB z n).minFac ≤ Nat.floor u_s ∧
        shiuSplitB z n ≠ 1 ∧
        Nat.floor z₁ < shiuSplitA z n ∧
        shiuSplitA z n ≤ Nat.floor z)
    let A_s := (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
        (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor u_s)
    ∑ n ∈ S_s, f n ≤
      Real.exp (140 * (s : ℝ)) *
        ((80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
          (∑ a' ∈ A_s, f a' / (a' : ℝ)) +
        w_s ^ (2 : ℕ) * (∑ a' ∈ A_s, f a')) := by
  intro u_s w_s S_s A_s
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hws_pos : 0 < w_s := Real.rpow_pos_of_pos hz_pos _
  have hlogws_eq : Real.log w_s = Real.log z / ((s + 1 : ℕ) : ℝ) := by
    dsimp only [w_s]; rw [Real.log_rpow hz_pos]; ring
  have hlogws_pos : 0 < Real.log w_s := by linarith
  have hws_ge2 : (2 : ℝ) ≤ w_s := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 1 ≤ Real.exp (Real.log w_s) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_log hws_pos] at h2
    linarith
  have hmaps : ∀ n ∈ S_s, shiuSplitA z n ∈ A_s := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, hmod_n, _, hmin_le, hb_ne1, ha_gt, ha_le⟩
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnIoc).1; omega
    have hsp := shiuSplit_props z hn1
    have hcop_nq : Nat.Coprime n q := coprime_of_modEq_gcd_one hmod_n haq
    have hcop_aq : Nat.Coprime (shiuSplitA z n) q :=
      hcop_nq.coprime_dvd_left ⟨shiuSplitB z n, hsp.1.symm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha_gt, ha_le⟩, hcop_aq, ?_⟩
    intro p hp
    have hplt := hsp.2.2.2.2 hb_ne1 p hp
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ a' ∈ A_s,
      ∑ n ∈ S_s.filter (fun n => shiuSplitA z n = a'), f n ≤
        Real.exp (140 * (s : ℝ)) * f a' *
          (80 * ((s + 1 : ℕ) : ℝ) * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) +
            w_s ^ (2 : ℕ)) := by
    intro a' ha'
    have ha'_pos_nat : 1 ≤ a' := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1).1
      omega
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr ha'_pos_nat
    have ha'q : Nat.Coprime a' q := (Finset.mem_filter.mp ha').2.1
    set F := S_s.filter (fun n => shiuSplitA z n = a')
    have hfn_le : ∀ n ∈ F, f n ≤ Real.exp (140 * (s : ℝ)) * f a' := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hna'⟩
      rcases Finset.mem_filter.mp hnS with ⟨hnIoc, _, hmin_gt, _, _, _, _⟩
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnIoc).1; omega
      have hsp := shiuSplit_props z hn1
      set b := shiuSplitB z n
      have hfmul : f n = f a' * f b := by
        rw [← hna', ← hf.map_mul_of_coprime hsp.2.2.2.1, hsp.1]
      have hb_le_x : (b : ℝ) ≤ x := by
        have hbn : b ≤ n := by
          rw [← hsp.1]
          exact Nat.le_mul_of_pos_left b hsp.2.1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hnIoc).2) (Nat.floor_le (le_of_lt hx_pos))
        exact le_trans (Nat.cast_le.mpr hbn) hnx
      have hws_pow : w_s ^ (bigOmega b) ≤ (b : ℝ) := by
        refine rpow_bigOmega_le_of_minFac (by omega) (le_of_lt hws_pos) ?_
        intro p hp
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
        have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactorsList hp
        have hmin_le' : b.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd
        have hlt : Nat.floor w_s < p := lt_of_lt_of_le hmin_gt hmin_le'
        exact le_of_lt ((Nat.floor_lt (le_of_lt hws_pos)).mp hlt)
      have hbo_le : (bigOmega b : ℝ) ≤ 120 * (s : ℝ) := by
        have hlog_pow : (bigOmega b : ℝ) * Real.log w_s ≤ Real.log x := by
          have := Real.log_le_log (pow_pos hws_pos _) (le_trans hws_pow hb_le_x)
          rwa [Real.log_pow] at this
        have h1 : (bigOmega b : ℝ) ≤ Real.log x / Real.log w_s :=
          (le_div_iff₀ hlogws_pos).mpr hlog_pow
        have h2 : Real.log x / Real.log w_s ≤ 80 * ((s + 1 : ℕ) : ℝ) := by
          rw [hlogws_eq, div_div_eq_mul_div, div_le_iff₀ hlogz_pos]
          have h80 : Real.log x ≤ 80 * Real.log z := by linarith
          have hmul := mul_le_mul_of_nonneg_right h80 (le_of_lt hs1_pos)
          linarith
        have h3 : (80 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ 120 * (s : ℝ) := by
          have hs2r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
          push_cast
          linarith
        linarith
      have hfb : f b ≤ Real.exp (140 * (s : ℝ)) := by
        have h1 : f b ≤ (3 : ℝ) ^ (bigOmega b) := isShiuMult_le_three_pow_bigOmega hf b hsp.2.2.1
        have h2 : (3 : ℝ) ^ (bigOmega b) = Real.exp ((bigOmega b : ℝ) * Real.log 3) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        rw [h2] at h1
        have hlog3 := log_three_le
        have h3 : (bigOmega b : ℝ) * Real.log 3 ≤ 140 * (s : ℝ) := by
          have hlog3_0 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          calc
            (bigOmega b : ℝ) * Real.log 3 ≤ (120 * (s : ℝ)) * (7 / 6 : ℝ) :=
              mul_le_mul hbo_le hlog3 hlog3_0 (by positivity)
            _ = 140 * (s : ℝ) := by ring
        exact le_trans h1 (Real.exp_le_exp.mpr h3)
      rw [hfmul, mul_comm]
      exact mul_le_mul_of_nonneg_right hfb (hf.nonneg a')
    set U : ℝ := (x - y) / (a' : ℝ)
    set V : ℝ := y / (a' : ℝ)
    set b₀ : ℤ := a * Nat.gcdA a' q
    set P_w : ℕ := ∏ p ∈ (Finset.Iic (Nat.floor w_s)).filter
      (fun p => Nat.Prime p ∧ ¬ p ∣ q), p
    set B : Finset ℤ := (Finset.Ioc (Int.floor U) (Int.floor (U + V))).filter
      (fun b : ℤ => b ≡ b₀ [ZMOD (q : ℤ)] ∧ Nat.Coprime b.natAbs P_w)
    have hcard_le : F.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun n => (shiuSplitB z n : ℤ)) ?_ ?_
      · intro n hn
        rw [Finset.mem_coe] at hn ⊢
        rcases Finset.mem_filter.mp hn with ⟨hnS, hna'⟩
        rcases Finset.mem_filter.mp hnS with ⟨hnIoc, hmod_n, hmin_gt, _, _, _, _⟩
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnIoc).1; omega
        have hsp := shiuSplit_props z hn1
        set b := shiuSplitB z n
        have hmul : a' * b = n := by rw [← hna']; exact hsp.1
        have hxy_lt_n : x - y < (n : ℝ) :=
          (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hnIoc).1
        have hn_le_x : (n : ℝ) ≤ x :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hnIoc).2) (Nat.floor_le (le_of_lt hx_pos))
        have hU_lt : U < ((b : ℤ) : ℝ) := by
          rw [Int.cast_natCast]
          dsimp only [U]
          rw [div_lt_iff₀ ha'_pos]
          have : (a' : ℝ) * (b : ℝ) = (n : ℝ) := by exact_mod_cast hmul
          linarith
        have hb_le_UV : ((b : ℤ) : ℝ) ≤ U + V := by
          rw [Int.cast_natCast]
          have hUV : U + V = x / (a' : ℝ) := by dsimp only [U, V]; ring
          rw [hUV, le_div_iff₀ ha'_pos]
          have : (a' : ℝ) * (b : ℝ) = (n : ℝ) := by exact_mod_cast hmul
          linarith
        have hmod_b : (b : ℤ) ≡ b₀ [ZMOD (q : ℤ)] := by
          rw [Int.modEq_iff_dvd] at hmod_n ⊢
          rcases hmod_n with ⟨k, hk⟩
          have hmul_z : (n : ℤ) = (a' : ℤ) * (b : ℤ) := by exact_mod_cast hmul.symm
          rw [hmul_z] at hk
          have hbez := Nat.gcd_eq_gcd_ab a' q
          rw [ha'q.gcd_eq_one, Nat.cast_one] at hbez
          refine ⟨k * Nat.gcdA a' q - (b : ℤ) * Nat.gcdB a' q, ?_⟩
          dsimp only [b₀]
          linear_combination Nat.gcdA a' q * hk - (b : ℤ) * hbez
        have hcop_b : Nat.Coprime (b : ℤ).natAbs P_w := by
          rw [Int.natAbs_natCast]
          dsimp only [P_w]
          rw [Nat.coprime_prod_right_iff]
          intro p hp
          have hp_le : p ≤ Nat.floor w_s := Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1
          have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
          refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
          intro hpb
          have hmin_le' : b.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hpb
          omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr hU_lt, Int.le_floor.mpr hb_le_UV⟩, hmod_b, hcop_b⟩
      · intro n₁ hn₁ n₂ hn₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe] at hn₁ hn₂
        rcases Finset.mem_filter.mp hn₁ with ⟨hnS₁, hna₁⟩
        rcases Finset.mem_filter.mp hn₂ with ⟨hnS₂, hna₂⟩
        have hn₁1 : 1 ≤ n₁ := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS₁).1).1; omega
        have hn₂1 : 1 ≤ n₂ := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS₂).1).1; omega
        have hsp₁ := shiuSplit_props z hn₁1
        have hsp₂ := shiuSplit_props z hn₂1
        have hb_eq : shiuSplitB z n₁ = shiuSplitB z n₂ := Int.ofNat.inj hEq
        rw [← hsp₁.1, ← hsp₂.1, hna₁, hna₂, hb_eq]
    have hselberg := selberg_sieve_upper U V (by positivity) q hq b₀ w_s hws_ge2
    have hmain_sieve : V / ((Nat.totient q : ℝ) * Real.log w_s) ≤
        80 * ((s + 1 : ℕ) : ℝ) * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) := by
      dsimp only [V]
      rw [div_div, div_le_div_iff₀ (mul_pos ha'_pos (mul_pos htot_pos hlogws_pos))
        (mul_pos (mul_pos ha'_pos htot_pos) hlogx_pos)]
      have hinv : Real.log x ≤ 80 * ((s + 1 : ℕ) : ℝ) * Real.log w_s := by
        rw [hlogws_eq]
        have : ((s + 1 : ℕ) : ℝ) * (Real.log z / ((s + 1 : ℕ) : ℝ)) = Real.log z :=
          mul_div_cancel₀ _ (ne_of_gt hs1_pos)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinv
        (by positivity : (0 : ℝ) ≤ y * ((a' : ℝ) * (Nat.totient q : ℝ)))
      linarith
    calc
      ∑ n ∈ F, f n
          ≤ ∑ _n ∈ F, Real.exp (140 * (s : ℝ)) * f a' := Finset.sum_le_sum hfn_le
      _ = (F.card : ℝ) * (Real.exp (140 * (s : ℝ)) * f a') := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B.card : ℝ) * (Real.exp (140 * (s : ℝ)) * f a') :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
              (mul_nonneg (le_of_lt (Real.exp_pos _)) (hf.nonneg a'))
      _ ≤ (V / ((Nat.totient q : ℝ) * Real.log w_s) + w_s ^ (2 : ℕ)) *
            (Real.exp (140 * (s : ℝ)) * f a') :=
            mul_le_mul_of_nonneg_right hselberg
              (mul_nonneg (le_of_lt (Real.exp_pos _)) (hf.nonneg a'))
      _ ≤ (80 * ((s + 1 : ℕ) : ℝ) * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) +
            w_s ^ (2 : ℕ)) * (Real.exp (140 * (s : ℝ)) * f a') :=
            mul_le_mul_of_nonneg_right (add_le_add hmain_sieve le_rfl)
              (mul_nonneg (le_of_lt (Real.exp_pos _)) (hf.nonneg a'))
      _ = Real.exp (140 * (s : ℝ)) * f a' *
            (80 * ((s + 1 : ℕ) : ℝ) * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) +
              w_s ^ (2 : ℕ)) := by ring
  calc
    ∑ a' ∈ A_s, ∑ n ∈ S_s.filter (fun n => shiuSplitA z n = a'), f n
        ≤ ∑ a' ∈ A_s, Real.exp (140 * (s : ℝ)) * f a' *
            (80 * ((s + 1 : ℕ) : ℝ) * y / ((a' : ℝ) * (Nat.totient q : ℝ) * Real.log x) +
              w_s ^ (2 : ℕ)) := Finset.sum_le_sum hfiber
    _ = Real.exp (140 * (s : ℝ)) *
          ((80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
            (∑ a' ∈ A_s, f a' / (a' : ℝ)) +
          w_s ^ (2 : ℕ) * (∑ a' ∈ A_s, f a')) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          ring

private lemma shiu_class_III_rem_bound
    {f : ℕ → ℝ} (hf : IsShiuMult f)
    {x y z z₁ C₀ : ℝ} {q S_max : ℕ}
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hq : 1 ≤ q) (hyq : x ^ ((1 : ℝ) / 8) ≤ y / (q : ℝ))
    (hz : z = (y / (q : ℝ)) ^ ((1 : ℝ) / 10)) (hC₀ : C₀ = (2 : ℝ) ^ (66 : ℕ))
    (hlogx_ge : (2 : ℝ) ^ (95 : ℕ) ≤ Real.log x)
    (hllx_upper : (2 : ℝ) ^ (95 : ℕ) * Real.log (Real.log x) ≤ Real.log x * 95)
    (hlogz_le : Real.log z ≤ Real.log x / 10)
    (hz_gt1 : 1 < z)
    (hSmax_le : (S_max : ℝ) ≤ C₀ * Real.log (Real.log x)) :
    (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
      (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) *
      (∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
          (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))),
        f a')) ≤
    1 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
  have hz_pos : 0 < z := by linarith
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hyq_pos : 0 < y / (q : ℝ) := div_pos hy_pos hq_pos
  have hC₀_pos : 0 < C₀ := by rw [hC₀]; positivity
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hlogz_nonneg : 0 ≤ Real.log z := Real.log_nonneg (le_of_lt hz_gt1)
  have hrem_term : ∀ s ∈ Finset.Icc 2 S_max,
      Real.exp (140 * (s : ℝ)) * (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) *
        (∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
            (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))),
          f a') ≤
        Real.exp (140 * C₀ * Real.log (Real.log x)) * z ^ ((2 : ℝ) / 3) *
          (z * (1 + Real.log z) ^ 2) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsM : s ≤ S_max := (Finset.mem_Icc.mp hs).2
    have hexp_le : Real.exp (140 * (s : ℝ)) ≤ Real.exp (140 * C₀ * Real.log (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ≤ C₀ * Real.log (Real.log x) := le_trans (Nat.cast_le.mpr hsM) hSmax_le
      linarith
    have hu2_le : (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) ≤ z ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hz_pos)]
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hz_gt1) ?_
      have hs3 : (3 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        have : 3 ≤ s + 1 := by omega
        exact_mod_cast this
      have h1 : (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hs3
      push_cast at h1 ⊢
      linarith
    have hAs_sub : (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
        (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))) ⊆
        Finset.Icc 1 (Nat.floor z) := by
      intro a' ha'
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1
      exact Finset.mem_Icc.mpr ⟨by omega, hIoc.2⟩
    have hsum_le : (∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
        (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))),
        f a') ≤ z * (1 + Real.log z) ^ 2 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hAs_sub (fun a' _ _ => hf.nonneg a'))
        (sum_isShiuMult_le hf (le_of_lt hz_gt1))
    have h12 : Real.exp (140 * (s : ℝ)) * (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) ≤
        Real.exp (140 * C₀ * Real.log (Real.log x)) * z ^ ((2 : ℝ) / 3) :=
      mul_le_mul hexp_le hu2_le (by positivity) (le_of_lt (Real.exp_pos _))
    exact mul_le_mul h12 hsum_le (Finset.sum_nonneg fun a' _ => hf.nonneg a') (by positivity)
  have hcard_Icc : ((Finset.Icc 2 S_max).card : ℝ) ≤ C₀ * Real.log (Real.log x) := by
    have hsub : Finset.Icc 2 S_max ⊆ Finset.Icc 1 S_max := by
      intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
    have hle : (Finset.Icc 2 S_max).card ≤ S_max := by
      calc
        (Finset.Icc 2 S_max).card ≤ (Finset.Icc 1 S_max).card := Finset.card_le_card hsub
        _ = S_max := by simp
    exact le_trans (Nat.cast_le.mpr hle) hSmax_le
  have hREM1 : (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
        (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) *
        (∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
            (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))),
          f a')) ≤
      (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
        (1 + Real.log z) ^ 2 * (y / (q : ℝ)) ^ ((1 : ℝ) / 6) := by
    have hz53 : z ^ ((2 : ℝ) / 3) * z = (y / (q : ℝ)) ^ ((1 : ℝ) / 6) := by
      calc
        z ^ ((2 : ℝ) / 3) * z = z ^ ((2 : ℝ) / 3) * z ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = z ^ ((2 : ℝ) / 3 + 1) := by rw [← Real.rpow_add hz_pos]
        _ = ((y / (q : ℝ)) ^ ((1 : ℝ) / 10)) ^ ((5 : ℝ) / 3) := by rw [hz]; norm_num
        _ = (y / (q : ℝ)) ^ (((1 : ℝ) / 10) * ((5 : ℝ) / 3)) := by
              rw [← Real.rpow_mul (le_of_lt hyq_pos)]
        _ = (y / (q : ℝ)) ^ ((1 : ℝ) / 6) := by norm_num
    calc
      ∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
          (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) *
          (∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
              (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))),
            f a')
          ≤ ∑ _s ∈ Finset.Icc 2 S_max, Real.exp (140 * C₀ * Real.log (Real.log x)) *
              z ^ ((2 : ℝ) / 3) * (z * (1 + Real.log z) ^ 2) := Finset.sum_le_sum hrem_term
      _ = ((Finset.Icc 2 S_max).card : ℝ) * (Real.exp (140 * C₀ * Real.log (Real.log x)) *
            z ^ ((2 : ℝ) / 3) * (z * (1 + Real.log z) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₀ * Real.log (Real.log x)) * (Real.exp (140 * C₀ * Real.log (Real.log x)) *
            z ^ ((2 : ℝ) / 3) * (z * (1 + Real.log z) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
            (1 + Real.log z) ^ 2 * (z ^ ((2 : ℝ) / 3) * z) := by ring
      _ = (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
            (1 + Real.log z) ^ 2 * (y / (q : ℝ)) ^ ((1 : ℝ) / 6) := by rw [hz53]
  have hpoly_le : (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
      (1 + Real.log z) ^ 2 * Real.log x ≤ (y / (q : ℝ)) ^ ((5 : ℝ) / 6) := by
    have h1 : C₀ * Real.log (Real.log x) ≤ Real.exp (C₀ * Real.log (Real.log x)) := by
      linarith [Real.add_one_le_exp (C₀ * Real.log (Real.log x))]
    have h2 : 1 + Real.log z ≤ Real.log x := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (95 : ℕ) / 2 := by norm_num
      linarith
    have h3 : (1 + Real.log z) ^ 2 * Real.log x ≤ Real.exp (3 * Real.log (Real.log x)) := by
      have hcube : (1 + Real.log z) ^ 2 * Real.log x ≤ (Real.log x) ^ (3 : ℕ) := by
        have hsq : (1 + Real.log z) ^ 2 ≤ (Real.log x) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h2 2
        calc
          (1 + Real.log z) ^ 2 * Real.log x ≤ (Real.log x) ^ 2 * Real.log x :=
            mul_le_mul_of_nonneg_right hsq (le_of_lt hlogx_pos)
          _ = (Real.log x) ^ (3 : ℕ) := by ring
      have hexp3 : (Real.log x) ^ (3 : ℕ) = Real.exp (3 * Real.log (Real.log x)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]
        congr 1; ring
      linarith
    have h4 : (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
        ((1 + Real.log z) ^ 2 * Real.log x) ≤
        Real.exp ((141 * C₀ + 3) * Real.log (Real.log x)) := by
      have ha : (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) ≤
          Real.exp (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      have hb := mul_le_mul ha h3 (by positivity) (by positivity)
      calc
        (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
            ((1 + Real.log z) ^ 2 * Real.log x)
            ≤ (Real.exp (C₀ * Real.log (Real.log x)) *
                Real.exp (140 * C₀ * Real.log (Real.log x))) *
                Real.exp (3 * Real.log (Real.log x)) := hb
        _ = Real.exp ((141 * C₀ + 3) * Real.log (Real.log x)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h5 : (141 * C₀ + 3) * Real.log (Real.log x) ≤ (5 / 48 : ℝ) * Real.log x := by
      have hnum : (141 * C₀ + 3) * 95 * 48 ≤ 5 * (2 : ℝ) ^ (95 : ℕ) := by
        rw [hC₀]; norm_num
      have hm1 : (141 * C₀ + 3) * 48 * ((2 : ℝ) ^ (95 : ℕ) * Real.log (Real.log x)) ≤
          (141 * C₀ + 3) * 48 * (Real.log x * 95) :=
        mul_le_mul_of_nonneg_left hllx_upper (by positivity)
      have hm2 : (141 * C₀ + 3) * 95 * 48 * Real.log x ≤ 5 * (2 : ℝ) ^ (95 : ℕ) * Real.log x :=
        mul_le_mul_of_nonneg_right hnum (le_of_lt hlogx_pos)
      have hm3 : (2 : ℝ) ^ (95 : ℕ) * ((141 * C₀ + 3) * 48 * Real.log (Real.log x)) ≤
          (2 : ℝ) ^ (95 : ℕ) * (5 * Real.log x) := by linarith
      have hm4 := le_of_mul_le_mul_left hm3 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (95 : ℕ))
      linarith
    have h6 : Real.exp ((5 / 48 : ℝ) * Real.log x) ≤ (y / (q : ℝ)) ^ ((5 : ℝ) / 6) := by
      have hx548 : Real.exp ((5 / 48 : ℝ) * Real.log x) = (x ^ ((1 : ℝ) / 8)) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_mul (le_of_lt hx_pos), Real.rpow_def_of_pos hx_pos]
        congr 1; ring
      rw [hx548]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hx_pos) _) hyq (by norm_num)
    calc
      (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
          (1 + Real.log z) ^ 2 * Real.log x
          = (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
              ((1 + Real.log z) ^ 2 * Real.log x) := by ring
      _ ≤ Real.exp ((141 * C₀ + 3) * Real.log (Real.log x)) := h4
      _ ≤ Real.exp ((5 / 48 : ℝ) * Real.log x) := Real.exp_le_exp.mpr h5
      _ ≤ (y / (q : ℝ)) ^ ((5 : ℝ) / 6) := h6
  have hREM2 : (C₀ * Real.log (Real.log x)) * Real.exp (140 * C₀ * Real.log (Real.log x)) *
      (1 + Real.log z) ^ 2 * (y / (q : ℝ)) ^ ((1 : ℝ) / 6) ≤ y / ((q : ℝ) * Real.log x) := by
    rw [le_div_iff₀ (mul_pos hq_pos hlogx_pos)]
    have hyq_split : (y / (q : ℝ)) ^ ((5 : ℝ) / 6) * (y / (q : ℝ)) ^ ((1 : ℝ) / 6) = y / (q : ℝ) := by
      rw [← Real.rpow_add hyq_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hpoly_le (Real.rpow_nonneg (le_of_lt hyq_pos) ((1 : ℝ) / 6))
    rw [hyq_split] at hmul
    have hmulq := mul_le_mul_of_nonneg_right hmul (le_of_lt hq_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hq_pos)] at hmulq
    linarith
  have htot_le_q : y / ((q : ℝ) * Real.log x) ≤ y / ((Nat.totient q : ℝ) * Real.log x) := by
    have hle : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
    exact div_le_div_of_nonneg_left (le_of_lt hy_pos) (mul_pos htot_pos hlogx_pos)
      (mul_le_mul_of_nonneg_right hle (le_of_lt hlogx_pos))
  have hE_ge1 : (1 : ℝ) ≤ shiuEulerExp f z q := by
    unfold shiuEulerExp
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (Finset.sum_nonneg fun p _ => div_nonneg (hf.nonneg p) (Nat.cast_nonneg p))
  calc
    ∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
        (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) ^ (2 : ℕ) *
        (∑ a' ∈ (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
            (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (z ^ ((1 : ℝ) / (s : ℝ)))),
          f a')
        ≤ y / ((q : ℝ) * Real.log x) := le_trans hREM1 hREM2
    _ ≤ y / ((Nat.totient q : ℝ) * Real.log x) := htot_le_q
    _ ≤ (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q :=
          le_mul_of_one_le_right (by positivity) hE_ge1
    _ = 1 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by ring

theorem shiu_class_III :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ → ℝ) (x y : ℝ) (q : ℕ) (a : ℤ),
        IsShiuMult f →
        Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ x →
        y ≤ x →
        1 ≤ q →
        Int.gcd a (q : ℤ) = 1 →
        x ^ ((1 : ℝ) / 8) ≤ y / (q : ℝ) →
        ∀ (z z₁ C₀ z₂ : ℝ),
          z = (y / (q : ℝ)) ^ ((1 : ℝ) / 10) →
          z₁ = z ^ ((1 : ℝ) / 2) →
          C₀ = (2 : ℝ) ^ (66 : ℕ) →
          z₂ = z ^ ((1 : ℝ) / (C₀ * Real.log (Real.log x))) →
          ∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter (fun n : ℕ =>
              (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
              (Nat.floor z₂ : WithTop ℕ) < minPrimeFac (shiuSplitB z n) ∧
              minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) ∧
              Nat.floor z₁ < shiuSplitA z n ∧
              shiuSplitA z n ≤ Nat.floor z),
            f n ≤ C * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
  refine ⟨160 * Real.exp (2700 * Real.exp 300 + 12) + 1, by positivity, ?_⟩
  intro f x y q a hf hx hyx hq haq hyq z z₁ C₀ z₂ hz hz₁ hC₀ hz₂
  -- Basic positivity and logarithm bounds
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : (2 : ℝ) ^ (95 : ℕ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx_ge
  have hlog2 := log_two_bounds
  have hlog_u0 : Real.log ((2 : ℝ) ^ (95 : ℕ)) = 95 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have hlog_u0_ge1 : 1 ≤ Real.log ((2 : ℝ) ^ (95 : ℕ)) := by
    rw [hlog_u0]; linarith
  have hlog_u0_le : Real.log ((2 : ℝ) ^ (95 : ℕ)) ≤ 95 := by
    rw [hlog_u0]; linarith
  have hllx_ge : (47 : ℝ) ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (95 : ℕ)) hlogx_ge
    rw [hlog_u0] at this
    linarith
  have hllx_pos : 0 < Real.log (Real.log x) := by linarith
  have hllx_upper : (2 : ℝ) ^ (95 : ℕ) * Real.log (Real.log x) ≤ Real.log x * 95 := by
    have h := log_div_le_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (95 : ℕ)) hlog_u0_ge1 hlogx_ge
    have h2 : Real.log x * Real.log ((2 : ℝ) ^ (95 : ℕ)) ≤ Real.log x * 95 :=
      mul_le_mul_of_nonneg_left hlog_u0_le (le_of_lt hlogx_pos)
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hyq_pos : 0 < y / (q : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hyq
  have hy_pos : 0 < y := by
    have := mul_pos hyq_pos hq_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hq_pos)] at this
  have hlogyq_ge : (1 / 8 : ℝ) * Real.log x ≤ Real.log (y / (q : ℝ)) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hyq
    rwa [Real.log_rpow hx_pos] at this
  have hlogyq_le : Real.log (y / (q : ℝ)) ≤ Real.log x := by
    have hyq_le_x : y / (q : ℝ) ≤ x := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact le_trans (div_le_self (le_of_lt hy_pos) hq1) hyx
    exact Real.log_le_log hyq_pos hyq_le_x
  have hz_pos : 0 < z := by rw [hz]; exact Real.rpow_pos_of_pos hyq_pos _
  have hlogz_eq : Real.log z = (1 / 10 : ℝ) * Real.log (y / (q : ℝ)) := by
    rw [hz, Real.log_rpow hyq_pos]
  have hlogz_ge : Real.log x / 80 ≤ Real.log z := by linarith
  have hlogz_le : Real.log z ≤ Real.log x / 10 := by linarith
  have hlogz_pos : 0 < Real.log z := by linarith
  have hz_gt1 : 1 < z := by
    have h2 := Real.exp_lt_exp.mpr hlogz_pos
    rwa [Real.exp_zero, Real.exp_log hz_pos] at h2
  have hC₀_pos : 0 < C₀ := by rw [hC₀]; positivity
  have hC₀_llx_pos : 0 < C₀ * Real.log (Real.log x) := mul_pos hC₀_pos hllx_pos
  have hC₀_llx_ge : (2 : ℝ) ^ (66 : ℕ) * 47 ≤ C₀ * Real.log (Real.log x) := by
    rw [hC₀]; exact mul_le_mul_of_nonneg_left hllx_ge (by positivity)
  have hlogz_z₂ : 1200 * (C₀ * Real.log (Real.log x)) ≤ Real.log z := by
    have hnum : (1200 : ℝ) * C₀ * 95 * 80 ≤ (2 : ℝ) ^ (95 : ℕ) := by
      rw [hC₀]; norm_num
    have h1 : (1200 : ℝ) * C₀ * 80 * ((2 : ℝ) ^ (95 : ℕ) * Real.log (Real.log x)) ≤
        (1200 : ℝ) * C₀ * 80 * (Real.log x * 95) :=
      mul_le_mul_of_nonneg_left hllx_upper (by positivity)
    have h2 : (1200 : ℝ) * C₀ * 95 * 80 * Real.log x ≤ (2 : ℝ) ^ (95 : ℕ) * Real.log x :=
      mul_le_mul_of_nonneg_right hnum (le_of_lt hlogx_pos)
    have h3 : (2 : ℝ) ^ (95 : ℕ) * ((1200 : ℝ) * (C₀ * Real.log (Real.log x)) * 80) ≤
        (2 : ℝ) ^ (95 : ℕ) * Real.log x := by linarith
    have h4 := le_of_mul_le_mul_left h3 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (95 : ℕ))
    linarith
  -- Partition parameter S_max
  set S_max := Nat.floor (C₀ * Real.log (Real.log x))
  have hSmax_ge : 2 ≤ S_max := by
    rw [Nat.le_floor_iff (le_of_lt hC₀_llx_pos)]
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (66 : ℕ) * 47 := by norm_num
    push_cast
    linarith
  have hSmax_le : (S_max : ℝ) ≤ C₀ * Real.log (Real.log x) :=
    Nat.floor_le (le_of_lt hC₀_llx_pos)
  have hC₀_lt_Smax1 : C₀ * Real.log (Real.log x) < ((S_max + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  -- Partition S_III into slices S_s
  let u : ℕ → ℝ := fun k => z ^ ((1 : ℝ) / (k : ℝ))
  let S_s : ℕ → Finset ℕ := fun s =>
    (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter (fun n : ℕ =>
        (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        Nat.floor (u (s + 1)) < (shiuSplitB z n).minFac ∧
        (shiuSplitB z n).minFac ≤ Nat.floor (u s) ∧
        shiuSplitB z n ≠ 1 ∧
        Nat.floor z₁ < shiuSplitA z n ∧
        shiuSplitA z n ≤ Nat.floor z)
  let A_s : ℕ → Finset ℕ := fun s =>
    (Finset.Ioc (Nat.floor z₁) (Nat.floor z)).filter
      (fun a' => Nat.Coprime a' q ∧ ∀ p ∈ a'.primeFactors, p ≤ Nat.floor (u s))
  have hS_sub : (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter (fun n : ℕ =>
      (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
      (Nat.floor z₂ : WithTop ℕ) < minPrimeFac (shiuSplitB z n) ∧
      minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) ∧
      Nat.floor z₁ < shiuSplitA z n ∧
      shiuSplitA z n ≤ Nat.floor z) ⊆ (Finset.Icc 2 S_max).biUnion S_s := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, hmod_n, hp_gt_wt, hp_le_wt, ha_gt, ha_le⟩
    have hb_ne1 : shiuSplitB z n ≠ 1 := by
      intro hb1
      rw [hb1, minPrimeFac, if_pos rfl] at hp_le_wt
      exact WithTop.coe_ne_top (top_le_iff.mp hp_le_wt)
    have hmin_eq : minPrimeFac (shiuSplitB z n) = ((shiuSplitB z n).minFac : WithTop ℕ) := by
      simp [minPrimeFac, hb_ne1]
    have hp_gt_z₂ : Nat.floor z₂ < (shiuSplitB z n).minFac := by
      rw [hmin_eq] at hp_gt_wt
      exact WithTop.coe_lt_coe.mp hp_gt_wt
    have hp_le_z₁ : (shiuSplitB z n).minFac ≤ Nat.floor z₁ := by
      rw [hmin_eq] at hp_le_wt
      exact WithTop.coe_le_coe.mp hp_le_wt
    have hu_Smax1_le : u (S_max + 1) ≤ z₂ := by
      rw [hz₂]
      dsimp only [u]
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hz_gt1) ?_
      exact one_div_le_one_div_of_le hC₀_llx_pos (le_of_lt hC₀_lt_Smax1)
    have hu_2_eq : u 2 = z₁ := by
      rw [hz₁]; dsimp only [u]; norm_num
    have hlo : Nat.floor (u (S_max + 1)) < (shiuSplitB z n).minFac :=
      lt_of_le_of_lt (Nat.floor_mono hu_Smax1_le) hp_gt_z₂
    have hhi : (shiuSplitB z n).minFac ≤ Nat.floor (u 2) := by rwa [hu_2_eq]
    rcases exists_interval_step (g := fun k => Nat.floor (u k)) hSmax_ge hlo hhi with
      ⟨s, hs, hs1, hs2⟩
    exact Finset.mem_biUnion.mpr
      ⟨s, hs, Finset.mem_filter.mpr ⟨hnIoc, hmod_n, hs1, hs2, hb_ne1, ha_gt, ha_le⟩⟩
  have hpart_le : ∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter (fun n : ℕ =>
      (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
      (Nat.floor z₂ : WithTop ℕ) < minPrimeFac (shiuSplitB z n) ∧
      minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) ∧
      Nat.floor z₁ < shiuSplitA z n ∧
      shiuSplitA z n ≤ Nat.floor z), f n ≤
      ∑ s ∈ Finset.Icc 2 S_max, ∑ n ∈ S_s s, f n :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun n _ _ => hf.nonneg n))
      (sum_biUnion_le (Finset.Icc 2 S_max) S_s (fun n => hf.nonneg n))
  -- Apply slice bound to each s and split into MAIN + REM
  have hsplit_le : ∑ s ∈ Finset.Icc 2 S_max, ∑ n ∈ S_s s, f n ≤
      (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
        (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
        (∑ a' ∈ A_s s, f a' / (a' : ℝ))) +
      (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
        (u (s + 1)) ^ (2 : ℕ) * (∑ a' ∈ A_s s, f a')) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsM : s ≤ S_max := (Finset.mem_Icc.mp hs).2
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogws_ge : (600 : ℝ) ≤ Real.log (z ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))) := by
      rw [Real.log_rpow hz_pos]
      have hrew : (1 : ℝ) / ((s + 1 : ℕ) : ℝ) * Real.log z = Real.log z / ((s + 1 : ℕ) : ℝ) := by
        ring
      rw [hrew, le_div_iff₀ hs1_pos]
      have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ 2 * (C₀ * Real.log (Real.log x)) := by
        have hsm : (s : ℝ) ≤ C₀ * Real.log (Real.log x) := le_trans (Nat.cast_le.mpr hsM) hSmax_le
        have h1 : (1 : ℝ) ≤ C₀ * Real.log (Real.log x) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (66 : ℕ) * 47 := by norm_num
          linarith
        push_cast
        linarith
      linarith
    have hslice := shiu_class_III_slice_bound hf hx_pos hyx hq haq hy_pos hlogx_pos
      hz_pos hlogz_ge hlogz_pos hs2 hlogws_ge (z₁ := z₁)
    dsimp only at hslice
    exact le_trans hslice (le_of_eq (by dsimp only [u, A_s]; ring))
  -- Bound MAIN
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hMAIN : (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
        (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
        (∑ a' ∈ A_s s, f a' / (a' : ℝ))) ≤
      (160 * Real.exp (2700 * Real.exp 300 + 12)) *
        (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by
    have hterm : ∀ s ∈ Finset.Icc 2 S_max,
        Real.exp (140 * (s : ℝ)) *
          (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
          (∑ a' ∈ A_s s, f a' / (a' : ℝ)) ≤
        (80 * Real.exp (2700 * Real.exp 300 + 12) *
          (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) *
          (((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ))) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsM : s ≤ S_max := (Finset.mem_Icc.mp hs).2
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_le_C0 : (s : ℝ) ≤ C₀ * Real.log (Real.log x) :=
        le_trans (Nat.cast_le.mpr hsM) hSmax_le
      have hη_le : 300 * (s : ℝ) / Real.log z ≤ 1 / 4 := by
        rw [div_le_iff₀ hlogz_pos]
        linarith
      have hus_ge2 : 2 ≤ u s := by
        have hus_pos : 0 < u s := Real.rpow_pos_of_pos hz_pos _
        have hlogus : 1 ≤ Real.log (u s) := by
          dsimp only [u]
          rw [Real.log_rpow hz_pos]
          have hrew : (1 : ℝ) / (s : ℝ) * Real.log z = Real.log z / (s : ℝ) := by ring
          rw [hrew, le_div_iff₀ hs_pos]
          linarith
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 1 ≤ Real.exp (Real.log (u s)) := Real.exp_le_exp.mpr hlogus
        rw [Real.exp_log hus_pos] at h2
        linarith
      have hmt := main_term_s_bound hf hz_gt1 hz₁ (show u s = z ^ ((1 : ℝ) / (s : ℝ)) from rfl)
        hs2 hus_ge2 hη_le (q := q)
      have hfac_nonneg : 0 ≤ Real.exp (140 * (s : ℝ)) *
          (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) := by positivity
      calc
        Real.exp (140 * (s : ℝ)) *
            (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
            (∑ a' ∈ A_s s, f a' / (a' : ℝ))
            ≤ Real.exp (140 * (s : ℝ)) *
                (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
                (Real.exp (-150 * (s : ℝ)) * Real.exp (2700 * Real.exp 300 + 12) *
                  shiuEulerExp f z q) :=
              mul_le_mul_of_nonneg_left hmt hfac_nonneg
        _ = (80 * Real.exp (2700 * Real.exp 300 + 12) *
              (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) *
              (((s + 1 : ℕ) : ℝ) * (Real.exp (140 * (s : ℝ)) * Real.exp (-150 * (s : ℝ)))) := by
              ring
        _ = (80 * Real.exp (2700 * Real.exp 300 + 12) *
              (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) *
              (((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ))) := by
              rw [← Real.exp_add]
              ring_nf
    calc
      ∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
          (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
          (∑ a' ∈ A_s s, f a' / (a' : ℝ))
          ≤ ∑ s ∈ Finset.Icc 2 S_max,
              (80 * Real.exp (2700 * Real.exp 300 + 12) *
                (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) *
                (((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ))) :=
            Finset.sum_le_sum hterm
      _ = (80 * Real.exp (2700 * Real.exp 300 + 12) *
            (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) *
            ∑ s ∈ Finset.Icc 2 S_max, ((s + 1 : ℕ) : ℝ) * Real.exp (-10 * (s : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ (80 * Real.exp (2700 * Real.exp 300 + 12) *
            (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q) * 2 := by
            refine mul_le_mul_of_nonneg_left (sum_Icc_mul_exp_neg_ten_le S_max) ?_
            have : 0 ≤ shiuEulerExp f z q := le_of_lt (Real.exp_pos _)
            positivity
      _ = (160 * Real.exp (2700 * Real.exp 300 + 12)) *
            (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by ring
  -- Bound REM
  have hREM := shiu_class_III_rem_bound hf hx_pos hy_pos hq hyq hz hC₀ hlogx_ge
    hllx_upper hlogz_le hz_gt1 hSmax_le (z₁ := z₁)
  -- Combine
  calc
    ∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter (fun n : ℕ =>
        (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
        (Nat.floor z₂ : WithTop ℕ) < minPrimeFac (shiuSplitB z n) ∧
        minPrimeFac (shiuSplitB z n) ≤ (Nat.floor z₁ : WithTop ℕ) ∧
        Nat.floor z₁ < shiuSplitA z n ∧
        shiuSplitA z n ≤ Nat.floor z), f n
        ≤ ∑ s ∈ Finset.Icc 2 S_max, ∑ n ∈ S_s s, f n := hpart_le
    _ ≤ (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
          (80 * ((s + 1 : ℕ) : ℝ) * y / ((Nat.totient q : ℝ) * Real.log x)) *
          (∑ a' ∈ A_s s, f a' / (a' : ℝ))) +
        (∑ s ∈ Finset.Icc 2 S_max, Real.exp (140 * (s : ℝ)) *
          (u (s + 1)) ^ (2 : ℕ) * (∑ a' ∈ A_s s, f a')) := hsplit_le
    _ ≤ (160 * Real.exp (2700 * Real.exp 300 + 12)) *
          (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q +
        1 * (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q :=
        add_le_add hMAIN hREM
    _ = (160 * Real.exp (2700 * Real.exp 300 + 12) + 1) *
          (y / ((Nat.totient q : ℝ) * Real.log x)) * shiuEulerExp f z q := by ring

end Cl3SecondMoment
end
