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
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L4_1_red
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

private lemma fin3_ne_add_one (j : Fin 3) : j ≠ j + 1 := by
  fin_cases j <;> decide

private lemma fin3_ne_add_two (j : Fin 3) : j ≠ j + 2 := by
  fin_cases j <;> decide

private lemma fin3_add_one_ne_add_two (j : Fin 3) : j + 1 ≠ j + 2 := by
  fin_cases j <;> decide

private lemma fin3_qss_eq (t : V1ZeroTuple) (j : Fin 3) :
    t.qss j = v1ZeroQssAux (t.q j) (t.q (j + 1)) := by
  fin_cases j <;> rfl

private lemma fin3_cTilde_eq (t : V1ZeroTuple) (j : Fin 3) :
    t.cTilde j = t.q j / (t.qss j : ℤ) := by
  fin_cases j <;> rfl

private lemma fin3_X_eq (t : V1ZeroTuple) (j : Fin 3) :
    t.X j = (t.d j : ℤ) * (t.m j : ℤ) ^ 3 * (t.q j) ^ 2 := by
  fin_cases j <;> rfl

private lemma nat_dvd_of_primeFactors_pow_dvd {Q n : ℕ} (hQ : Q ≠ 0)
    (h : ∀ p ∈ Q.primeFactors, p ^ Q.factorization p ∣ n) : Q ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [← Nat.factorization_le_iff_dvd hQ hn]
    intro p
    by_cases hp : p ∈ Q.primeFactors
    · exact ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hn).mp (h p hp)
    · have hz : Q.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hpr : p.Prime
        · right; left; intro hd; exact hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hQ⟩)
        · left; exact hpr
      omega

private lemma v1ZeroQssAux_pos (a b : ℤ) : 0 < v1ZeroQssAux a b := by
  unfold v1ZeroQssAux
  apply Finset.prod_pos
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hp'.pos _

private lemma v1ZeroQssAux_factorization (a b : ℤ) (p : ℕ) :
    (v1ZeroQssAux a b).factorization p =
      if p ∈ a.natAbs.primeFactors ∧ 2 * b.natAbs.factorization p < a.natAbs.factorization p then
        a.natAbs.factorization p - 2 * b.natAbs.factorization p
      else 0 := by
  unfold v1ZeroQssAux
  set S := a.natAbs.primeFactors.filter fun q : ℕ =>
    2 * b.natAbs.factorization q < a.natAbs.factorization q
  have hne : ∀ q ∈ S, q ^ (a.natAbs.factorization q - 2 * b.natAbs.factorization q) ≠ 0 := by
    intro q hq
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ S,
      (q ^ (a.natAbs.factorization q - 2 * b.natAbs.factorization q)).factorization p =
        if q = p then a.natAbs.factorization q - 2 * b.natAbs.factorization q else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [hqp.factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hp : p ∈ S
  · have hmem : p ∈ a.natAbs.primeFactors ∧
        2 * b.natAbs.factorization p < a.natAbs.factorization p := Finset.mem_filter.mp hp
    rw [if_pos hmem, Finset.sum_ite_eq' S p, if_pos hp]
  · have hnot : ¬ (p ∈ a.natAbs.primeFactors ∧
        2 * b.natAbs.factorization p < a.natAbs.factorization p) := fun h =>
      hp (Finset.mem_filter.mpr h)
    rw [if_neg hnot, Finset.sum_ite_eq' S p, if_neg hp]

private lemma v1ZeroQssAux_dvd_natAbs (a b : ℤ) : v1ZeroQssAux a b ∣ a.natAbs := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [← Nat.factorization_le_iff_dvd (v1ZeroQssAux_pos a b).ne' (Int.natAbs_ne_zero.mpr ha)]
    intro p
    rw [v1ZeroQssAux_factorization]
    split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _

private lemma qss_dvd_q (t : V1ZeroTuple) (j : Fin 3) : (t.qss j : ℤ) ∣ t.q j := by
  rw [Int.natCast_dvd, fin3_qss_eq]
  exact v1ZeroQssAux_dvd_natAbs (t.q j) (t.q (j + 1))

private lemma qss_mul_cTilde (t : V1ZeroTuple) (j : Fin 3) :
    (t.qss j : ℤ) * t.cTilde j = t.q j := by
  rw [fin3_cTilde_eq]
  exact Int.mul_ediv_cancel' (qss_dvd_q t j)

private lemma cTilde_ne_zero {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t) (j : Fin 3) :
    t.cTilde j ≠ 0 := by
  intro h0
  have h := qss_mul_cTilde t j
  rw [h0, mul_zero] at h
  exact hv.q_ne_zero j h.symm

private lemma cTilde_natAbs_dvd_gcd_sq {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t)
    (j : Fin 3) :
    (t.cTilde j).natAbs ∣ (Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs) ^ 2 := by
  have hmul : t.qss j * (t.cTilde j).natAbs = (t.q j).natAbs := by
    have h := congrArg Int.natAbs (qss_mul_cTilde t j)
    simpa [Int.natAbs_mul] using h
  have hqss_ne : t.qss j ≠ 0 := by
    rw [fin3_qss_eq]; exact (v1ZeroQssAux_pos _ _).ne'
  have hc_ne : (t.cTilde j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cTilde_ne_zero hv j)
  have hqj_ne : (t.q j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hv.q_ne_zero j)
  have hqk_ne : (t.q (j + 1)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hv.q_ne_zero (j + 1))
  have hgcd_ne : (Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.gcd_ne_zero_left hqj_ne)
  rw [← Nat.factorization_le_iff_dvd hc_ne hgcd_ne]
  intro p
  have hadd : (t.qss j).factorization p + (t.cTilde j).natAbs.factorization p =
      (t.q j).natAbs.factorization p := by
    rw [← Finsupp.add_apply, ← Nat.factorization_mul hqss_ne hc_ne, hmul]
  have hgcd_fac : ((Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs) ^ 2).factorization p =
      2 * min ((t.q j).natAbs.factorization p) ((t.q (j + 1)).natAbs.factorization p) := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_gcd hqj_ne hqk_ne, Finsupp.inf_apply]
  rw [hgcd_fac]
  have hqss_fac : (t.qss j).factorization p =
      if p ∈ (t.q j).natAbs.primeFactors ∧
          2 * (t.q (j + 1)).natAbs.factorization p < (t.q j).natAbs.factorization p then
        (t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p
      else 0 := by
    rw [fin3_qss_eq]
    exact v1ZeroQssAux_factorization _ _ _
  rw [hqss_fac] at hadd
  by_cases hcond : p ∈ (t.q j).natAbs.primeFactors ∧
      2 * (t.q (j + 1)).natAbs.factorization p < (t.q j).natAbs.factorization p
  · rw [if_pos hcond] at hadd
    omega
  · rw [if_neg hcond, zero_add] at hadd
    by_cases hmem : p ∈ (t.q j).natAbs.primeFactors
    · have hle : (t.q j).natAbs.factorization p ≤ 2 * (t.q (j + 1)).natAbs.factorization p := by
        by_contra hgt
        exact hcond ⟨hmem, by omega⟩
      omega
    · have hzero : (t.q j).natAbs.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hp : p.Prime
        · right; left
          intro hdvd
          exact hmem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hqj_ne⟩)
        · left; exact hp
      omega

private lemma q_dvd_X_sub {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t) (j : Fin 3) :
    t.q j ∣ t.X (j + 1) - t.X (j + 2) := by
  have h1 : t.q j * t.q (j + 2) ∣ t.X (j + 1) - t.X j - t.X (j + 2) :=
    hv.qq_dvd (j + 1) j (j + 2) (fin3_ne_add_one j).symm (fin3_add_one_ne_add_two j)
      (fin3_ne_add_two j)
  have h2 : t.q j ∣ t.X (j + 1) - t.X j - t.X (j + 2) :=
    dvd_trans (dvd_mul_right _ _) h1
  have h3 : t.q j ∣ t.X j := by
    rw [fin3_X_eq, sq, ← mul_assoc]
    exact dvd_mul_left _ _
  have h4 := dvd_add h2 h3
  have heq : t.X (j + 1) - t.X j - t.X (j + 2) + t.X j = t.X (j + 1) - t.X (j + 2) := by ring
  rwa [heq] at h4

private lemma prime_dvd_qss_props {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t)
    {j : Fin 3} {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ t.qss j) :
    p ∣ (t.q j).natAbs ∧
      2 * (t.q (j + 1)).natAbs.factorization p < (t.q j).natAbs.factorization p ∧
      (t.qss j).factorization p =
        (t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p ∧
      (t.q (j + 2)).natAbs.factorization p = (t.q (j + 1)).natAbs.factorization p ∧
      ¬ p ∣ t.d (j + 1) ∧ ¬ p ∣ t.d (j + 2) ∧
      ¬ p ∣ t.m (j + 1) ∧ ¬ p ∣ t.m (j + 2) := by
  have hqss_ne : t.qss j ≠ 0 := by
    rw [fin3_qss_eq]; exact (v1ZeroQssAux_pos _ _).ne'
  have hfac_pos : 1 ≤ (t.qss j).factorization p :=
    (hp.dvd_iff_one_le_factorization hqss_ne).mp hpdvd
  have hfac_eq : (t.qss j).factorization p =
      if p ∈ (t.q j).natAbs.primeFactors ∧
          2 * (t.q (j + 1)).natAbs.factorization p < (t.q j).natAbs.factorization p then
        (t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p
      else 0 := by
    rw [fin3_qss_eq]
    exact v1ZeroQssAux_factorization _ _ _
  have hcond : p ∈ (t.q j).natAbs.primeFactors ∧
      2 * (t.q (j + 1)).natAbs.factorization p < (t.q j).natAbs.factorization p := by
    by_contra hc
    rw [if_neg hc] at hfac_eq
    omega
  rw [if_pos hcond] at hfac_eq
  have hp_dvd_qj : p ∣ (t.q j).natAbs := (Nat.mem_primeFactors.mp hcond.1).2.1
  have hcop_all : Nat.Coprime (t.q j).natAbs
      (t.d (j + 1) * t.m (j + 1) * t.d (j + 2) * t.m (j + 2)) :=
    hv.q_dm_coprime j (j + 1) (j + 2) (fin3_ne_add_one j) (fin3_ne_add_two j)
      (fin3_add_one_ne_add_two j)
  have hcop_p : Nat.Coprime p (t.d (j + 1) * t.m (j + 1) * t.d (j + 2) * t.m (j + 2)) :=
    hcop_all.coprime_dvd_left hp_dvd_qj
  have hnd_d1 : ¬ p ∣ t.d (j + 1) := fun h =>
    hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))
  have hnd_m1 : ¬ p ∣ t.m (j + 1) := fun h =>
    hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have hnd_d2 : ¬ p ∣ t.d (j + 2) := fun h =>
    hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _))
  have hnd_m2 : ¬ p ∣ t.m (j + 2) := fun h =>
    hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right h _))
  have hval_X : ∀ k : Fin 3, ¬ p ∣ t.d k → ¬ p ∣ t.m k →
      (t.X k).natAbs.factorization p = 2 * (t.q k).natAbs.factorization p := by
    intro k hnd_d hnd_m
    have hXnat : (t.X k).natAbs = t.d k * (t.m k) ^ 3 * (t.q k).natAbs ^ 2 := by
      rw [fin3_X_eq]
      simp [Int.natAbs_mul, Int.natAbs_pow]
    have hd_ne : t.d k ≠ 0 := by have := hv.d_pos k; omega
    have hm_ne : t.m k ≠ 0 := by have := hv.m_pos k; omega
    have hq_ne : (t.q k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hv.q_ne_zero k)
    rw [hXnat, Nat.factorization_mul (mul_ne_zero hd_ne (pow_ne_zero 3 hm_ne)) (pow_ne_zero 2 hq_ne),
      Nat.factorization_mul hd_ne (pow_ne_zero 3 hm_ne), Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hfd : (t.d k).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnd_d
    have hfm : (t.m k).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnd_m
    rw [hfd, hfm]
    ring
  have hvX1 : (t.X (j + 1)).natAbs.factorization p = 2 * (t.q (j + 1)).natAbs.factorization p :=
    hval_X (j + 1) hnd_d1 hnd_m1
  have hvX2 : (t.X (j + 2)).natAbs.factorization p = 2 * (t.q (j + 2)).natAbs.factorization p :=
    hval_X (j + 2) hnd_d2 hnd_m2
  have hX1_ne : (t.X (j + 1)).natAbs ≠ 0 := by
    rw [fin3_X_eq]
    have hd_ne : t.d (j + 1) ≠ 0 := by have := hv.d_pos (j + 1); omega
    have hm_ne : t.m (j + 1) ≠ 0 := by have := hv.m_pos (j + 1); omega
    have hq_ne : t.q (j + 1) ≠ 0 := hv.q_ne_zero (j + 1)
    simp [Int.natAbs_mul, Int.natAbs_pow, hd_ne, hm_ne, hq_ne]
  have hX2_ne : (t.X (j + 2)).natAbs ≠ 0 := by
    rw [fin3_X_eq]
    have hd_ne : t.d (j + 2) ≠ 0 := by have := hv.d_pos (j + 2); omega
    have hm_ne : t.m (j + 2) ≠ 0 := by have := hv.m_pos (j + 2); omega
    have hq_ne : t.q (j + 2) ≠ 0 := hv.q_ne_zero (j + 2)
    simp [Int.natAbs_mul, Int.natAbs_pow, hd_ne, hm_ne, hq_ne]
  have hpa_dvd_sub : (p : ℤ) ^ ((t.q j).natAbs.factorization p) ∣ t.X (j + 1) - t.X (j + 2) := by
    have hpa_dvd_q : (p : ℤ) ^ ((t.q j).natAbs.factorization p) ∣ t.q j := by
      rw [← Nat.cast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd _ _
    exact dvd_trans hpa_dvd_q (q_dvd_X_sub hv j)
  have hbc : (t.q (j + 2)).natAbs.factorization p = (t.q (j + 1)).natAbs.factorization p := by
    set a := (t.q j).natAbs.factorization p
    set b := (t.q (j + 1)).natAbs.factorization p
    set c := (t.q (j + 2)).natAbs.factorization p
    have hlt_a : 2 * b < a := hcond.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hcb | hbc'
    · have h1 : (p : ℤ) ^ (2 * c + 1) ∣ t.X (j + 1) - t.X (j + 2) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * c + 1 ≤ a)) hpa_dvd_sub
      have h2 : (p : ℤ) ^ (2 * c + 1) ∣ t.X (j + 1) := by
        rw [← Nat.cast_pow, Int.natCast_dvd]
        exact dvd_trans (pow_dvd_pow p (by omega : 2 * c + 1 ≤ 2 * b))
          (hvX1 ▸ Nat.ordProj_dvd (t.X (j + 1)).natAbs p)
      have h3 : (p : ℤ) ^ (2 * c + 1) ∣ t.X (j + 2) := by
        have := dvd_sub h2 h1
        have heq : t.X (j + 1) - (t.X (j + 1) - t.X (j + 2)) = t.X (j + 2) := by ring
        rwa [heq] at this
      rw [← Nat.cast_pow, Int.natCast_dvd] at h3
      have hle := (hp.pow_dvd_iff_le_factorization hX2_ne).mp h3
      omega
    · have h1 : (p : ℤ) ^ (2 * b + 1) ∣ t.X (j + 1) - t.X (j + 2) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * b + 1 ≤ a)) hpa_dvd_sub
      have h2 : (p : ℤ) ^ (2 * b + 1) ∣ t.X (j + 2) := by
        rw [← Nat.cast_pow, Int.natCast_dvd]
        exact dvd_trans (pow_dvd_pow p (by omega : 2 * b + 1 ≤ 2 * c))
          (hvX2 ▸ Nat.ordProj_dvd (t.X (j + 2)).natAbs p)
      have h3 : (p : ℤ) ^ (2 * b + 1) ∣ t.X (j + 1) := by
        have := dvd_add h1 h2
        have heq : t.X (j + 1) - t.X (j + 2) + t.X (j + 2) = t.X (j + 1) := by ring
        rwa [heq] at this
      rw [← Nat.cast_pow, Int.natCast_dvd] at h3
      have hle := (hp.pow_dvd_iff_le_factorization hX1_ne).mp h3
      omega
  exact ⟨hp_dvd_qj, hcond.2, hfac_eq, hbc, hnd_d1, hnd_d2, hnd_m1, hnd_m2⟩

private lemma qss_coprime {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t)
    {j k : Fin 3} (hjk : j ≠ k) : Nat.Coprime (t.qss j) (t.qss k) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : p ∣ t.qss j := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have h2 : p ∣ t.qss k := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hpj := prime_dvd_qss_props hv hp h1
  have hpk := prime_dvd_qss_props hv hp h2
  have hk_cases : k = j + 1 ∨ k = j + 2 := by
    fin_cases j <;> fin_cases k <;> simp_all
  have hj_cases : j = k + 1 ∨ j = k + 2 := by
    fin_cases j <;> fin_cases k <;> simp_all
  have hlt1 : 2 * (t.q k).natAbs.factorization p < (t.q j).natAbs.factorization p := by
    rcases hk_cases with rfl | rfl
    · exact hpj.2.1
    · rw [hpj.2.2.2.1]; exact hpj.2.1
  have hlt2 : 2 * (t.q j).natAbs.factorization p < (t.q k).natAbs.factorization p := by
    rcases hj_cases with rfl | rfl
    · exact hpk.2.1
    · rw [hpk.2.2.2.1]; exact hpk.2.1
  omega

private lemma smallOmega_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    smallOmega (a * b) = smallOmega a + smallOmega b := by
  unfold smallOmega
  rw [Nat.primeFactors_mul ha hb]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp := (Nat.mem_primeFactors.mp hpa).1
  have hda := (Nat.mem_primeFactors.mp hpa).2.1
  have hdb := (Nat.mem_primeFactors.mp hpb).2.1
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)

private lemma int_dvd_of_coprime_mul {m : ℕ} {c d : ℤ}
    (hcop : Nat.Coprime c.natAbs m) (hdvd : (m : ℤ) ∣ c * d) : (m : ℤ) ∣ d := by
  rw [Int.natCast_dvd] at hdvd ⊢
  rw [Int.natAbs_mul] at hdvd
  exact hcop.symm.dvd_of_dvd_mul_left hdvd

private lemma isUnit_intCast_zmod {n : ℕ} {a : ℤ} (hcop : Nat.Coprime a.natAbs n) :
    IsUnit ((a : ℤ) : ZMod n) := by
  have hgcd : Int.gcd a (n : ℤ) = 1 := by
    simpa [Int.gcd] using hcop
  have hbez : (1 : ℤ) = a * Int.gcdA a (n : ℤ) + (n : ℤ) * Int.gcdB a (n : ℤ) := by
    have := Int.gcd_eq_gcd_ab a (n : ℤ)
    rw [hgcd] at this
    simpa using this
  have hcast : (a : ZMod n) * (Int.gcdA a (n : ℤ) : ZMod n) = 1 := by
    have h := congrArg (Int.cast (R := ZMod n)) hbez
    simpa [Int.cast_add, Int.cast_mul, ZMod.natCast_self] using h.symm
  exact ⟨⟨(a : ZMod n), (Int.gcdA a (n : ℤ) : ZMod n), hcast, by rw [mul_comm]; exact hcast⟩, rfl⟩

private lemma congLattice_basis_props {q2 q3 q4 : ℕ} (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4)
    (hc34 : Nat.Coprime q3 q4)
    (lam2 lam3 lam4 : ℤ) (hlam3 : Nat.Coprime lam3.natAbs q3) :
    let Λ := v1ZeroCongLatticeReal q2 q3 q4 lam2 lam3 lam4
    (∃ h : DiscreteTopology Λ, (haveI : DiscreteTopology Λ := h; IsZLattice ℝ Λ)) ∧
      latticeCovolume Λ = ((q2 * q3 * q4 : ℕ) : ℝ) := by
  intro Λ
  let u : ℤ := Nat.gcdA q3 q4
  let v : ℤ := Nat.gcdB q3 q4
  have huv : (q3 : ℤ) * u + (q4 : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab q3 q4
    rw [hc34.gcd_eq_one] at h
    simpa [u, v] using h.symm
  let inv3 : ℤ := Int.gcdA lam3 (q3 : ℤ)
  have hinv3 : lam3 * inv3 + (q3 : ℤ) * Int.gcdB lam3 (q3 : ℤ) = 1 := by
    have hgcd : Int.gcd lam3 (q3 : ℤ) = 1 := by
      simpa [Int.gcd] using hlam3
    have h := Int.gcd_eq_gcd_ab lam3 (q3 : ℤ)
    rw [hgcd] at h
    simpa [inv3] using h.symm
  let a01 : ℤ := (q3 : ℤ) * u * (lam4 * (q2 : ℤ))
  let a02 : ℤ := (q4 : ℤ) * v * inv3 + (q3 : ℤ) * u * (lam4 * lam2)
  let bZ : Fin 3 → Fin 3 → ℤ := fun i j =>
    if i = 0 then (if j = 0 then (q3 : ℤ) * (q4 : ℤ) else 0)
    else if i = 1 then (if j = 0 then a01 else if j = 1 then (q2 : ℤ) else 0)
    else (if j = 0 then a02 else if j = 1 then lam2 else 1)
  have hb00 : bZ 0 0 = (q3 : ℤ) * (q4 : ℤ) := by simp [bZ]
  have hb01 : bZ 0 1 = 0 := by simp [bZ]
  have hb02 : bZ 0 2 = 0 := by simp [bZ]
  have hb10 : bZ 1 0 = a01 := by simp [bZ]
  have hb11 : bZ 1 1 = (q2 : ℤ) := by simp [bZ]
  have hb12 : bZ 1 2 = 0 := by simp [bZ]
  have hb20 : bZ 2 0 = a02 := by simp [bZ]
  have hb21 : bZ 2 1 = lam2 := by simp [bZ]
  have hb22 : bZ 2 2 = 1 := by simp [bZ]
  let bR : Fin 3 → (Fin 3 → ℝ) := fun i => v1ZeroIntToReal (bZ i)
  have hbZ0 : bZ 0 ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb01, hb02, mul_zero]
    · rw [hb00, hb02, Int.modEq_iff_dvd]
      exact ⟨lam3 * (q4 : ℤ), by ring⟩
    · rw [hb00, hb01, Int.modEq_iff_dvd]
      exact ⟨-(q3 : ℤ), by ring⟩
  have hbZ1 : bZ 1 ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb11, hb12, Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    · rw [hb10, hb12, Int.modEq_iff_dvd]
      exact ⟨lam3 * u * (lam4 * (q2 : ℤ)), by simp only [a01]; ring⟩
    · rw [hb10, hb11, Int.modEq_iff_dvd]
      refine ⟨v * (lam4 * (q2 : ℤ)), ?_⟩
      have h1 : (q3 : ℤ) * u = 1 - (q4 : ℤ) * v := by linarith
      simp only [a01]
      rw [h1]
      ring
  have hbZ2 : bZ 2 ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb21, hb22, mul_one]
    · rw [hb20, hb22, Int.modEq_iff_dvd]
      refine ⟨-Int.gcdB lam3 (q3 : ℤ) + lam3 * u * (lam4 * lam2 - inv3), ?_⟩
      have h1 : (q4 : ℤ) * v = 1 - (q3 : ℤ) * u := by linarith
      have h2 : lam3 * inv3 = 1 - (q3 : ℤ) * Int.gcdB lam3 (q3 : ℤ) := by linarith
      simp only [a02]
      calc lam3 * ((q4 : ℤ) * v * inv3 + (q3 : ℤ) * u * (lam4 * lam2)) - 1
          = (1 - (q3 : ℤ) * u) * (lam3 * inv3) + lam3 * ((q3 : ℤ) * u * (lam4 * lam2)) - 1 := by
            rw [h1]; ring
        _ = (1 - (q3 : ℤ) * u) * (1 - (q3 : ℤ) * Int.gcdB lam3 (q3 : ℤ)) +
              lam3 * ((q3 : ℤ) * u * (lam4 * lam2)) - 1 := by rw [h2]
        _ = (q3 : ℤ) * (-Int.gcdB lam3 (q3 : ℤ) + lam3 * u * (lam4 * lam2) -
              u * (1 - (q3 : ℤ) * Int.gcdB lam3 (q3 : ℤ))) := by ring
        _ = (q3 : ℤ) * (-Int.gcdB lam3 (q3 : ℤ) + lam3 * u * (lam4 * lam2 - inv3)) := by
            rw [← h2]; ring
    · rw [hb20, hb21, Int.modEq_iff_dvd]
      refine ⟨v * (lam4 * lam2 - inv3), ?_⟩
      have h1 : (q3 : ℤ) * u = 1 - (q4 : ℤ) * v := by linarith
      simp only [a02]
      rw [h1]
      ring
  have hbZ_mem : ∀ i : Fin 3, bZ i ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4 := by
    intro i
    fin_cases i
    · exact hbZ0
    · exact hbZ1
    · exact hbZ2
  have hM_span : ∀ x ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4,
      ∃ c : Fin 3 → ℤ, x = ∑ i : Fin 3, c i • bZ i := by
    intro x hx
    set c2 : ℤ := x 2
    let y : Fin 3 → ℤ := x - c2 • bZ 2
    have hy_mem : y ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4 :=
      Submodule.sub_mem _ hx (Submodule.smul_mem _ c2 (hbZ_mem 2))
    have hy2 : y 2 = 0 := by
      show x 2 - c2 * bZ 2 2 = 0
      rw [hb22]; simp [c2]
    have hq2_dvd_y1 : (q2 : ℤ) ∣ y 1 := by
      have h := hy_mem.1
      rw [hy2, mul_zero, Int.modEq_iff_dvd, zero_sub] at h
      exact dvd_neg.mp h
    set c1 : ℤ := y 1 / (q2 : ℤ)
    have hc1_eq : (q2 : ℤ) * c1 = y 1 := Int.mul_ediv_cancel' hq2_dvd_y1
    let z : Fin 3 → ℤ := y - c1 • bZ 1
    have hz_mem : z ∈ v1ZeroCongLattice q2 q3 q4 lam2 lam3 lam4 :=
      Submodule.sub_mem _ hy_mem (Submodule.smul_mem _ c1 (hbZ_mem 1))
    have hz2 : z 2 = 0 := by
      show y 2 - c1 * bZ 1 2 = 0
      rw [hy2, hb12]; ring
    have hz1 : z 1 = 0 := by
      show y 1 - c1 * bZ 1 1 = 0
      rw [hb11]; linarith
    have hq3_dvd_z0 : (q3 : ℤ) ∣ z 0 := by
      have h := hz_mem.2.1
      rw [hz2, Int.modEq_iff_dvd, sub_zero] at h
      exact int_dvd_of_coprime_mul hlam3 h
    have hq4_dvd_z0 : (q4 : ℤ) ∣ z 0 := by
      have h := hz_mem.2.2
      rw [hz1, mul_zero, Int.modEq_iff_dvd, zero_sub] at h
      exact dvd_neg.mp h
    have hq34_dvd_z0 : (q3 : ℤ) * (q4 : ℤ) ∣ z 0 := by
      rw [← Nat.cast_mul, Int.natCast_dvd]
      exact hc34.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hq3_dvd_z0)
        (Int.natCast_dvd.mp hq4_dvd_z0)
    set c0 : ℤ := z 0 / ((q3 : ℤ) * (q4 : ℤ))
    have hc0_eq : (q3 : ℤ) * (q4 : ℤ) * c0 = z 0 := Int.mul_ediv_cancel' hq34_dvd_z0
    let c : Fin 3 → ℤ := fun i => if i = 0 then c0 else if i = 1 then c1 else c2
    have hc0' : c 0 = c0 := by simp [c]
    have hc1' : c 1 = c1 := by simp [c]
    have hc2' : c 2 = c2 := by simp [c]
    have hcoord0 : x 0 = (∑ i : Fin 3, c i • bZ i) 0 := by
      rw [Fin.sum_univ_three]
      change x 0 = c 0 * bZ 0 0 + c 1 * bZ 1 0 + c 2 * bZ 2 0
      have hz0_def : z 0 = x 0 - c2 * a02 - c1 * a01 := by
        show (x 0 - c2 * bZ 2 0) - c1 * bZ 1 0 = x 0 - c2 * a02 - c1 * a01
        rw [hb20, hb10]
      rw [hc0', hc1', hc2', hb00, hb10, hb20]
      linarith
    have hcoord1 : x 1 = (∑ i : Fin 3, c i • bZ i) 1 := by
      rw [Fin.sum_univ_three]
      change x 1 = c 0 * bZ 0 1 + c 1 * bZ 1 1 + c 2 * bZ 2 1
      have hy1_def : y 1 = x 1 - c2 * lam2 := by
        show x 1 - c2 * bZ 2 1 = x 1 - c2 * lam2
        rw [hb21]
      rw [hc0', hc1', hc2', hb01, hb11, hb21]
      linarith
    have hcoord2 : x 2 = (∑ i : Fin 3, c i • bZ i) 2 := by
      rw [Fin.sum_univ_three]
      change x 2 = c 0 * bZ 0 2 + c 1 * bZ 1 2 + c 2 * bZ 2 2
      rw [hc0', hc1', hc2', hb02, hb12, hb22]
      simp [c2]
    refine ⟨c, ?_⟩
    ext i
    fin_cases i
    · exact hcoord0
    · exact hcoord1
    · exact hcoord2
  have hΛ_eq_span : Λ = Submodule.span ℤ (Set.range bR) := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := hM_span x hx
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨bZ i, hbZ_mem i, rfl⟩
  have hbR_li : LinearIndependent ℝ bR := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 : c 2 = 0 := by
      have := congrFun hc 2
      simp [Fin.sum_univ_three, bR, bZ, v1ZeroIntToReal] at this
      exact this
    have h1 : c 1 = 0 := by
      have := congrFun hc 1
      simp [Fin.sum_univ_three, bR, bZ, v1ZeroIntToReal, h2] at this
      exact this.resolve_right hq2.ne'
    have h0 : c 0 = 0 := by
      have := congrFun hc 0
      simp [Fin.sum_univ_three, bR, bZ, v1ZeroIntToReal, h1, h2] at this
      rcases this with h | h | h
      · exact h
      · exact absurd h hq3.ne'
      · exact absurd h hq4.ne'
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hbR_span_top : ⊤ ≤ Submodule.span ℝ (Set.range bR) := by
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (Fin 3 → ℝ) := by simp
    exact (hbR_li.span_eq_top_of_card_eq_finrank hcard).ge
  let B_real : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Module.Basis.mk hbR_li hbR_span_top
  have hB_apply : ∀ i : Fin 3, B_real i = bR i := fun i => Module.Basis.mk_apply hbR_li hbR_span_top i
  have hΛ_eq_B : Λ = Submodule.span ℤ (Set.range B_real) := by
    rw [hΛ_eq_span]
    congr 1
    ext x
    simp [hB_apply]
  have hdisc : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    rw [Metric.isOpen_singleton_iff]
    refine ⟨1 / 2, by norm_num, fun y hy => ?_⟩
    apply Subtype.ext
    ext i
    have hdist : dist (y : Fin 3 → ℝ) (x : Fin 3 → ℝ) < 1 / 2 := hy
    have hcoord : |((y : Fin 3 → ℝ) i) - ((x : Fin 3 → ℝ) i)| < 1 / 2 := by
      calc |((y : Fin 3 → ℝ) i) - ((x : Fin 3 → ℝ) i)|
          = dist ((y : Fin 3 → ℝ) i) ((x : Fin 3 → ℝ) i) := (Real.dist_eq _ _).symm
        _ ≤ dist (y : Fin 3 → ℝ) (x : Fin 3 → ℝ) := dist_le_pi_dist _ _ i
        _ < 1 / 2 := hdist
    rcases x.2 with ⟨xZ, _, hxZ⟩
    rcases y.2 with ⟨yZ, _, hyZ⟩
    have hx_i : (x : Fin 3 → ℝ) i = (xZ i : ℝ) := by rw [← hxZ]; rfl
    have hy_i : (y : Fin 3 → ℝ) i = (yZ i : ℝ) := by rw [← hyZ]; rfl
    rw [hx_i, hy_i] at hcoord ⊢
    have hdiff : ((yZ i - xZ i : ℤ) : ℝ) = (yZ i : ℝ) - (xZ i : ℝ) := by push_cast; ring
    rw [← hdiff] at hcoord
    have hzero : yZ i - xZ i = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((yZ i - xZ i : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      linarith
    have heq : yZ i = xZ i := sub_eq_zero.mp hzero
    rw [heq]
  have hisLat : (haveI : DiscreteTopology Λ := hdisc; IsZLattice ℝ Λ) := by
    let : DiscreteTopology Λ := hdisc
    refine ⟨?_⟩
    rw [hΛ_eq_B]
    have hle : Submodule.span ℝ (Set.range B_real) ≤
        Submodule.span ℝ ((Submodule.span ℤ (Set.range B_real) : Submodule ℤ (Fin 3 → ℝ)) :
          Set (Fin 3 → ℝ)) :=
      Submodule.span_mono Submodule.subset_span
    exact top_unique (le_trans B_real.span_eq.ge hle)
  have hcov : latticeCovolume Λ = ((q2 * q3 * q4 : ℕ) : ℝ) := by
    let : DiscreteTopology Λ := hdisc
    have : IsZLattice ℝ Λ := hisLat
    unfold latticeCovolume
    have hfd : MeasureTheory.IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain B_real)
        MeasureTheory.volume := by
      rw [hΛ_eq_B]
      exact ZSpan.isAddFundamentalDomain B_real MeasureTheory.volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ MeasureTheory.volume hfd]
    change (MeasureTheory.volume (ZSpan.fundamentalDomain B_real)).toReal = ((q2 * q3 * q4 : ℕ) : ℝ)
    rw [ZSpan.volume_fundamentalDomain B_real]
    have hdet : (Matrix.of B_real).det = ((q2 * q3 * q4 : ℕ) : ℝ) := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, hB_apply, bR, v1ZeroIntToReal, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hb00, hb01, hb02, hb11, hb12, hb22]
      push_cast
      ring
    rw [hdet, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  exact ⟨⟨hdisc, hisLat⟩, hcov⟩

private lemma part1_bounds {B : ℝ} (hB : 100 < B) {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) :
    (∀ j : Fin 3, B ^ (0.996 : ℝ) ≤ (t.m j : ℝ) ∧ (t.m j : ℝ) ≤ B ^ (1.002 : ℝ)) ∧
    (∀ j k : Fin 3, j ≠ k → Nat.Coprime (t.qss j) (t.qss k)) ∧
    (∀ j : Fin 3, (1 : ℝ) ≤ |(t.cTilde j : ℝ)| ∧ |(t.cTilde j : ℝ)| ≤ B ^ (0.004 : ℝ)) ∧
    (∀ j : Fin 3, B ^ (0.992 : ℝ) ≤ (t.qss j : ℝ)) ∧
    B ^ (2.976 : ℝ) ≤ (v1ZeroQssProd t : ℝ) ∧
    Nat.Coprime (v1ZeroG0 t) (v1ZeroQssProd t) := by
  have hBpos : 0 < B := by linarith
  have hv := ht.valid
  have hm_bounds : ∀ j : Fin 3, B ^ (0.996 : ℝ) ≤ (t.m j : ℝ) ∧ (t.m j : ℝ) ≤ B ^ (1.002 : ℝ) := by
    intro j
    have hmm_lt : ∀ a b : Fin 3, a ≠ b → (t.m a : ℝ) * (t.m b : ℝ) < B ^ (2 : ℝ) := by
      intro a b hab
      obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
        fin_cases a <;> fin_cases b <;> simp_all <;> decide
      have hdd := hv.ddmm_lt c a b hca hcb hab
      have hda : (1 : ℝ) ≤ (t.d a : ℝ) := by exact_mod_cast hv.d_pos a
      have hdb : (1 : ℝ) ≤ (t.d b : ℝ) := by exact_mod_cast hv.d_pos b
      have hma : (0 : ℝ) ≤ (t.m a : ℝ) := Nat.cast_nonneg _
      have hmb : (0 : ℝ) ≤ (t.m b : ℝ) := Nat.cast_nonneg _
      have h1 : (t.m a : ℝ) * (t.m b : ℝ) ≤
          (t.d a : ℝ) * (t.d b : ℝ) * (t.m a : ℝ) * (t.m b : ℝ) := by
        have hdad : (1 : ℝ) ≤ (t.d a : ℝ) * (t.d b : ℝ) := by nlinarith
        nlinarith [mul_nonneg hma hmb]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith
    have h1 := hmm_lt j (j + 1) (fin3_ne_add_one j)
    have h2 := hmm_lt j (j + 2) (fin3_ne_add_two j)
    have h3 := hmm_lt (j + 1) (j + 2) (fin3_add_one_ne_add_two j)
    have g1 := ht.mm_ge j (j + 1) (fin3_ne_add_one j)
    have g2 := ht.mm_ge j (j + 2) (fin3_ne_add_two j)
    have g3 := ht.mm_ge (j + 1) (j + 2) (fin3_add_one_ne_add_two j)
    have hmj_pos : (0 : ℝ) < (t.m j : ℝ) := by exact_mod_cast hv.m_pos j
    have hmk_pos : (0 : ℝ) < (t.m (j + 1) : ℝ) := by exact_mod_cast hv.m_pos (j + 1)
    have hml_pos : (0 : ℝ) < (t.m (j + 2) : ℝ) := by exact_mod_cast hv.m_pos (j + 2)
    have hprod_id :
        (t.m j : ℝ) ^ 2 * ((t.m (j + 1) : ℝ) * (t.m (j + 2) : ℝ)) =
          ((t.m j : ℝ) * (t.m (j + 1) : ℝ)) * ((t.m j : ℝ) * (t.m (j + 2) : ℝ)) := by ring
    constructor
    · have hlo : B ^ (3.992 : ℝ) ≤ (t.m j : ℝ) ^ 2 * B ^ (2 : ℝ) := by
        have hmul : B ^ (1.996 : ℝ) * B ^ (1.996 : ℝ) ≤
            ((t.m j : ℝ) * (t.m (j + 1) : ℝ)) * ((t.m j : ℝ) * (t.m (j + 2) : ℝ)) :=
          mul_le_mul g1 g2 (Real.rpow_pos_of_pos hBpos _).le (mul_pos hmj_pos hmk_pos).le
        have hexp : B ^ (1.996 : ℝ) * B ^ (1.996 : ℝ) = B ^ (3.992 : ℝ) := by
          rw [← Real.rpow_add hBpos]; norm_num
        rw [hexp, ← hprod_id] at hmul
        have hlt' : (t.m j : ℝ) ^ 2 * ((t.m (j + 1) : ℝ) * (t.m (j + 2) : ℝ)) ≤
            (t.m j : ℝ) ^ 2 * B ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left h3.le (sq_nonneg _)
        linarith
      have hsq : (B ^ (0.996 : ℝ)) ^ 2 ≤ (t.m j : ℝ) ^ 2 := by
        have hexp : (B ^ (0.996 : ℝ)) ^ 2 * B ^ (2 : ℝ) = B ^ (3.992 : ℝ) := by
          rw [sq, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]; norm_num
        have hB2pos : 0 < B ^ (2 : ℝ) := Real.rpow_pos_of_pos hBpos _
        nlinarith
      have hpos : 0 ≤ B ^ (0.996 : ℝ) := (Real.rpow_pos_of_pos hBpos _).le
      nlinarith
    · have hhi : (t.m j : ℝ) ^ 2 * B ^ (1.996 : ℝ) ≤ B ^ (4 : ℝ) := by
        have hmul : ((t.m j : ℝ) * (t.m (j + 1) : ℝ)) * ((t.m j : ℝ) * (t.m (j + 2) : ℝ)) ≤
            B ^ (2 : ℝ) * B ^ (2 : ℝ) :=
          mul_le_mul h1.le h2.le (mul_pos hmj_pos hml_pos).le (Real.rpow_pos_of_pos hBpos _).le
        have hexp : B ^ (2 : ℝ) * B ^ (2 : ℝ) = B ^ (4 : ℝ) := by
          rw [← Real.rpow_add hBpos]; norm_num
        rw [hexp, ← hprod_id] at hmul
        have hle' : (t.m j : ℝ) ^ 2 * B ^ (1.996 : ℝ) ≤
            (t.m j : ℝ) ^ 2 * ((t.m (j + 1) : ℝ) * (t.m (j + 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left g3 (sq_nonneg _)
        linarith
      have hsq : (t.m j : ℝ) ^ 2 ≤ (B ^ (1.002 : ℝ)) ^ 2 := by
        have hexp : (B ^ (1.002 : ℝ)) ^ 2 * B ^ (1.996 : ℝ) = B ^ (4 : ℝ) := by
          rw [sq, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]; norm_num
        have hBpos' : 0 < B ^ (1.996 : ℝ) := Real.rpow_pos_of_pos hBpos _
        nlinarith
      have hpos : 0 ≤ B ^ (1.002 : ℝ) := (Real.rpow_pos_of_pos hBpos _).le
      nlinarith
  have hqss_cop : ∀ j k : Fin 3, j ≠ k → Nat.Coprime (t.qss j) (t.qss k) :=
    fun _ _ hjk => qss_coprime hv hjk
  have hcTilde_bounds :
      ∀ j : Fin 3, (1 : ℝ) ≤ |(t.cTilde j : ℝ)| ∧ |(t.cTilde j : ℝ)| ≤ B ^ (0.004 : ℝ) := by
    intro j
    have hc_ne : t.cTilde j ≠ 0 := cTilde_ne_zero hv j
    have hc_abs : |(t.cTilde j : ℝ)| = ((t.cTilde j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hc_abs]
    constructor
    · exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hc_ne)
    · have hgcd_pos : 0 < (Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs) ^ 2 :=
        pow_pos (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (hv.q_ne_zero j))) 2
      have hle_nat : (t.cTilde j).natAbs ≤ (Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs) ^ 2 :=
        Nat.le_of_dvd hgcd_pos (cTilde_natAbs_dvd_gcd_sq hv j)
      have hle_real : ((t.cTilde j).natAbs : ℝ) ≤
          ((Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs : ℝ)) ^ 2 := by
        exact_mod_cast hle_nat
      have hgcd_le := ht.q_gcd_le j (j + 1) (fin3_ne_add_one j)
      have hsq : ((Nat.gcd (t.q j).natAbs (t.q (j + 1)).natAbs : ℝ)) ^ 2 ≤
          (B ^ (0.002 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hgcd_le 2
      have hexp : (B ^ (0.002 : ℝ)) ^ 2 = B ^ (0.004 : ℝ) := by
        rw [sq, ← Real.rpow_add hBpos]; norm_num
      linarith
  have hqss_ge : ∀ j : Fin 3, B ^ (0.992 : ℝ) ≤ (t.qss j : ℝ) := by
    intro j
    have hmul : ((t.q j).natAbs : ℝ) = (t.qss j : ℝ) * |(t.cTilde j : ℝ)| := by
      have h := congrArg (fun z : ℤ => |(z : ℝ)|) (qss_mul_cTilde t j)
      simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast] at h
      have habs : |(t.q j : ℝ)| = ((t.q j).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have hq_ge := ht.q_ge j
    have hc_le := (hcTilde_bounds j).2
    have hprod_le : B ^ (0.996 : ℝ) ≤ (t.qss j : ℝ) * B ^ (0.004 : ℝ) := by
      calc B ^ (0.996 : ℝ) ≤ ((t.q j).natAbs : ℝ) := hq_ge
        _ = (t.qss j : ℝ) * |(t.cTilde j : ℝ)| := hmul
        _ ≤ (t.qss j : ℝ) * B ^ (0.004 : ℝ) :=
          mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg _)
    have hexp : B ^ (0.992 : ℝ) * B ^ (0.004 : ℝ) = B ^ (0.996 : ℝ) := by
      rw [← Real.rpow_add hBpos]; norm_num
    have hB004 : 0 < B ^ (0.004 : ℝ) := Real.rpow_pos_of_pos hBpos _
    nlinarith
  have hQss_ge : B ^ (2.976 : ℝ) ≤ (v1ZeroQssProd t : ℝ) := by
    have hprod : (v1ZeroQssProd t : ℝ) = (t.qss 0 : ℝ) * (t.qss 1 : ℝ) * (t.qss 2 : ℝ) := by
      simp [v1ZeroQssProd, V1ZeroTuple.qss]
    rw [hprod]
    have h0 := hqss_ge 0
    have h1 := hqss_ge 1
    have h2 := hqss_ge 2
    have hpos : 0 ≤ B ^ (0.992 : ℝ) := (Real.rpow_pos_of_pos hBpos _).le
    have h01 : B ^ (0.992 : ℝ) * B ^ (0.992 : ℝ) ≤ (t.qss 0 : ℝ) * (t.qss 1 : ℝ) :=
      mul_le_mul h0 h1 hpos (Nat.cast_nonneg _)
    have h012 : B ^ (0.992 : ℝ) * B ^ (0.992 : ℝ) * B ^ (0.992 : ℝ) ≤
        (t.qss 0 : ℝ) * (t.qss 1 : ℝ) * (t.qss 2 : ℝ) :=
      mul_le_mul h01 h2 hpos (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hexp : B ^ (0.992 : ℝ) * B ^ (0.992 : ℝ) * B ^ (0.992 : ℝ) = B ^ (2.976 : ℝ) := by
      rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]; norm_num
    linarith
  have hg0_cop : Nat.Coprime (v1ZeroG0 t) (v1ZeroQssProd t) := by
    have hg0_dvd : ∀ j : Fin 3, v1ZeroG0 t ∣ t.m j := by
      intro j
      fin_cases j
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_right _ _
    have hcop_j : ∀ j : Fin 3, Nat.Coprime (v1ZeroG0 t) (t.qss j) := by
      intro j
      have h1 := hv.q_dm_coprime j (j + 1) (j + 2) (fin3_ne_add_one j) (fin3_ne_add_two j)
        (fin3_add_one_ne_add_two j)
      have h2 : Nat.Coprime (t.q j).natAbs (t.m (j + 1)) :=
        h1.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      have h3 : Nat.Coprime (t.qss j) (t.m (j + 1)) :=
        h2.coprime_dvd_left (by rw [fin3_qss_eq]; exact v1ZeroQssAux_dvd_natAbs _ _)
      exact (h3.coprime_dvd_right (hg0_dvd (j + 1))).symm
    exact ((hcop_j 0).mul_right (hcop_j 1)).mul_right (hcop_j 2)
  exact ⟨hm_bounds, hqss_cop, hcTilde_bounds, hqss_ge, hQss_ge, hg0_cop⟩

private lemma card_admissible_lam_le {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t)
    (j : Fin 3) :
    Nat.card {x : ZMod (t.qss j) //
      Nat.Coprime x.val (t.qss j) ∧
      ∀ p : ℕ, p.Prime → p ∣ t.qss j →
        Int.ModEq
          ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
          ((t.d (j + 1) : ℤ) *
            (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
            (x.val : ℤ) ^ 3)
          ((t.d (j + 2) : ℤ) *
            (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)} ≤
      3 ^ smallOmega (t.qss j) := by
  classical
  set Q := t.qss j with hQ_def
  have hQpos : 0 < Q := by rw [hQ_def, fin3_qss_eq]; exact v1ZeroQssAux_pos _ _
  have : NeZero Q := ⟨hQpos.ne'⟩
  let S := {x : ZMod Q //
    Nat.Coprime x.val Q ∧
    ∀ p : ℕ, p.Prime → p ∣ Q →
      Int.ModEq
        ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          (x.val : ℤ) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)}
  set P := Q.primeFactors
  have hp_info : ∀ p : P,
      p.1.Prime ∧ p.1 ∣ Q ∧ 1 ≤ Q.factorization p.1 ∧
      Q.factorization p.1 =
        (t.q j).natAbs.factorization p.1 - 2 * (t.q (j + 1)).natAbs.factorization p.1 ∧
      IsUnit (((t.d (j + 1) : ℤ) *
        (t.q (j + 1) / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))) ^ 2 : ℤ) :
        ZMod (p.1 ^ Q.factorization p.1)) ∧
      IsUnit (((t.d (j + 2) : ℤ) *
        (t.q (j + 2) / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))) ^ 2 : ℤ) :
        ZMod (p.1 ^ Q.factorization p.1)) := by
    intro p
    have hmem := Nat.mem_primeFactors.mp p.2
    have hp : p.1.Prime := hmem.1
    have hpdvd : p.1 ∣ Q := hmem.2.1
    have hprops := prime_dvd_qss_props hv hp hpdvd
    have he_pos : 1 ≤ Q.factorization p.1 := (hp.dvd_iff_one_le_factorization hQpos.ne').mp hpdvd
    have hnd_qdiv : ∀ (k : Fin 3), (t.q k).natAbs.factorization p.1 =
        (t.q (j + 1)).natAbs.factorization p.1 →
        ¬ p.1 ∣ (t.q k / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))).natAbs := by
      intro k hval hdvd
      set b := (t.q (j + 1)).natAbs.factorization p.1
      have hpb_dvd : (p.1 : ℤ) ^ b ∣ t.q k := by
        rw [← Nat.cast_pow, Int.natCast_dvd, ← hval]
        exact Nat.ordProj_dvd _ _
      have hmul := Int.mul_ediv_cancel' hpb_dvd
      have hmul_abs : p.1 ^ b * (t.q k / ((p.1 : ℤ) ^ b)).natAbs = (t.q k).natAbs := by
        have := congrArg Int.natAbs hmul
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hpow_dvd : p.1 ^ (b + 1) ∣ (t.q k).natAbs := by
        rw [pow_succ, ← hmul_abs]
        exact Nat.mul_dvd_mul_left _ hdvd
      have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (hv.q_ne_zero k))).mp
        hpow_dvd
      omega
    have hcop_coeff : ∀ (k : Fin 3), ¬ p.1 ∣ t.d k →
        (t.q k).natAbs.factorization p.1 = (t.q (j + 1)).natAbs.factorization p.1 →
        IsUnit (((t.d k : ℤ) *
          (t.q k / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))) ^ 2 : ℤ) :
          ZMod (p.1 ^ Q.factorization p.1)) := by
      intro k hnd_d hval
      apply isUnit_intCast_zmod
      apply Nat.Coprime.pow_right
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hc1 : Nat.Coprime (t.d k) p.1 := (hp.coprime_iff_not_dvd.mpr hnd_d).symm
      have hc2 : Nat.Coprime
          (t.q k / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))).natAbs p.1 :=
        (hp.coprime_iff_not_dvd.mpr (hnd_qdiv k hval)).symm
      exact hc1.mul_left (hc2.pow_left 2)
    refine ⟨hp, hpdvd, he_pos, hprops.2.2.1,
      hcop_coeff (j + 1) hprops.2.2.2.2.1 rfl,
      hcop_coeff (j + 2) hprops.2.2.2.2.2.1 hprops.2.2.2.1⟩
  let U : ∀ p : P, (ZMod (p.1 ^ Q.factorization p.1))ˣ := fun p =>
    (hp_info p).2.2.2.2.1.unit⁻¹ * (hp_info p).2.2.2.2.2.unit
  have hunit_x : ∀ (x : S) (p : P),
      IsUnit (((x.1.val : ℤ) : ZMod (p.1 ^ Q.factorization p.1))) := by
    intro x p
    apply isUnit_intCast_zmod
    rw [Int.natAbs_natCast]
    exact x.2.1.coprime_dvd_right (Nat.ordProj_dvd Q p.1)
  let Φ : S → ∀ p : P, {y : (ZMod (p.1 ^ Q.factorization p.1))ˣ // y ^ 3 = U p} := fun x p =>
    ⟨(hunit_x x p).unit, by
      apply Units.ext
      have hcong := x.2.2 p.1 (hp_info p).1 (hp_info p).2.1
      rw [← (hp_info p).2.2.2.1] at hcong
      have hcast :
          (((t.d (j + 1) : ℤ) *
            (t.q (j + 1) / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))) ^ 2 *
            (x.1.val : ℤ) ^ 3 : ℤ) : ZMod (p.1 ^ Q.factorization p.1)) =
          (((t.d (j + 2) : ℤ) *
            (t.q (j + 2) / ((p.1 : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p.1))) ^ 2 : ℤ) :
            ZMod (p.1 ^ Q.factorization p.1)) := by
        rw [ZMod.intCast_eq_intCast_iff]
        simpa [Nat.cast_pow] using hcong
      have hmul_eq : ((hp_info p).2.2.2.2.1.unit : ZMod (p.1 ^ Q.factorization p.1)) *
          ((hunit_x x p).unit : ZMod (p.1 ^ Q.factorization p.1)) ^ 3 =
          ((hp_info p).2.2.2.2.2.unit : ZMod (p.1 ^ Q.factorization p.1)) := by
        simp only [IsUnit.unit_spec]
        simpa [Int.cast_mul, Int.cast_pow] using hcast
      have hmul_u : (hp_info p).2.2.2.2.1.unit * (hunit_x x p).unit ^ 3 =
          (hp_info p).2.2.2.2.2.unit := by
        apply Units.ext
        simpa using hmul_eq
      have hres : (hunit_x x p).unit ^ 3 = U p := by
        calc (hunit_x x p).unit ^ 3
            = (hp_info p).2.2.2.2.1.unit⁻¹ *
                ((hp_info p).2.2.2.2.1.unit * (hunit_x x p).unit ^ 3) := by group
          _ = U p := by rw [hmul_u]
      exact congrArg Units.val hres⟩
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ hEq
    apply Subtype.ext
    have hdvd_p : ∀ p ∈ Q.primeFactors,
        p ^ Q.factorization p ∣ ((x₂.1.val : ℤ) - (x₁.1.val : ℤ)).natAbs := by
      intro p hp
      have hfun := congrFun hEq ⟨p, hp⟩
      have hval : ((x₁.1.val : ℤ) : ZMod (p ^ Q.factorization p)) =
          ((x₂.1.val : ℤ) : ZMod (p ^ Q.factorization p)) := by
        have h1 := congrArg (fun z => (z.1 : ZMod (p ^ Q.factorization p))) hfun
        simpa [Φ, IsUnit.unit_spec] using h1
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Int.natCast_dvd] at hval
      exact hval
    have hdvd_Q : (Q : ℤ) ∣ (x₂.1.val : ℤ) - (x₁.1.val : ℤ) := by
      rw [Int.natCast_dvd]
      exact nat_dvd_of_primeFactors_pow_dvd hQpos.ne' hdvd_p
    have hmod : Int.ModEq (Q : ℤ) (x₁.1.val : ℤ) (x₂.1.val : ℤ) :=
      Int.modEq_iff_dvd.mpr hdvd_Q
    have hcast : ((x₁.1.val : ℤ) : ZMod Q) = ((x₂.1.val : ℤ) : ZMod Q) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
    simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hcast
  have : ∀ p : P, NeZero (p.1 ^ Q.factorization p.1) := fun p =>
    ⟨pow_ne_zero _ (hp_info p).1.ne_zero⟩
  have hcard1 : Nat.card S ≤
      Nat.card (∀ p : P, {y : (ZMod (p.1 ^ Q.factorization p.1))ˣ // y ^ 3 = U p}) :=
    Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_pi] at hcard1
  calc Nat.card S
      ≤ ∏ p : P, Nat.card {y : (ZMod (p.1 ^ Q.factorization p.1))ˣ // y ^ 3 = U p} := hcard1
    _ ≤ ∏ _p : P, 3 := by
        apply Finset.prod_le_prod'
        intro p _
        exact (card_unit_cube_roots_prime_pow (hp_info p).1 (hp_info p).2.2.1 (U p)).1
    _ = 3 ^ smallOmega Q := by
        simp [smallOmega, P]

private lemma extending_tuple_in_lattice {B : ℝ} {t t' : V1ZeroTuple}
    (ht' : IsV1ZeroCase3 B t') (hd : t'.d = t.d) (hq : t'.q = t.q) :
    IsPrimVec (fun j : Fin 3 => (t'.m j : ℤ) / (v1ZeroG0 t' : ℤ)) ∧
    ∃ r : ∀ j : Fin 3, ZMod (t.qss j),
      (∀ j : Fin 3, Nat.Coprime (r j).val (t.qss j)) ∧
      (∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
        Int.ModEq
          ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
          ((t.d (j + 1) : ℤ) *
            (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
            ((r j).val : ℤ) ^ 3)
          ((t.d (j + 2) : ℤ) *
            (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)) ∧
      v1ZeroIntToReal (fun j : Fin 3 => (t'.m j : ℤ) / (v1ZeroG0 t' : ℤ)) ∈
        v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
          ((r 0).val : ℤ) ((r 1).val : ℤ) ((r 2).val : ℤ) := by
  have hv' := ht'.valid
  have hqss_eq : ∀ j : Fin 3, t'.qss j = t.qss j := by
    intro j
    rw [fin3_qss_eq, fin3_qss_eq, hq]
  set g0 := v1ZeroG0 t'
  have hg0_dvd : ∀ j : Fin 3, g0 ∣ t'.m j := by
    intro j
    fin_cases j
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have hg0_pos : 0 < g0 := by
    apply Nat.gcd_pos_of_pos_right
    exact hv'.m_pos 2
  let u : Fin 3 → ℤ := fun j => (t'.m j : ℤ) / (g0 : ℤ)
  have hu_eq_nat : ∀ j : Fin 3, u j = ((t'.m j / g0 : ℕ) : ℤ) := fun j => by
    simp [u, Int.natCast_ediv]
  have hu_natAbs : ∀ j : Fin 3, (u j).natAbs = t'.m j / g0 := fun j => by
    rw [hu_eq_nat, Int.natAbs_natCast]
  have hg0_mul_u : ∀ j : Fin 3, (g0 : ℤ) * u j = (t'.m j : ℤ) := fun j =>
    Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr (hg0_dvd j))
  have hprim : IsPrimVec u := by
    unfold IsPrimVec
    set d := Finset.gcd Finset.univ (fun i : Fin 3 => (u i).natAbs)
    have hd_dvd : ∀ i : Fin 3, d ∣ t'.m i / g0 := fun i => by
      rw [← hu_natAbs i]
      exact Finset.gcd_dvd (Finset.mem_univ i)
    have hmul_dvd : ∀ i : Fin 3, g0 * d ∣ t'.m i := fun i => by
      have h := Nat.mul_dvd_mul_left g0 (hd_dvd i)
      rwa [Nat.mul_div_cancel' (hg0_dvd i)] at h
    have hgd : g0 * d ∣ g0 :=
      Nat.dvd_gcd (Nat.dvd_gcd (hmul_dvd 0) (hmul_dvd 1)) (hmul_dvd 2)
    have hd1 : d ∣ 1 := by
      rcases hgd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : g0 * 1 = g0 * (d * k) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hg0_pos this
    exact Nat.dvd_one.mp hd1
  have hu_cop : ∀ j : Fin 3, ∀ k : Fin 3, k ≠ j → Nat.Coprime (u k).natAbs (t.qss j) := by
    intro j k hkj
    rw [← hqss_eq j]
    have h1 : Nat.Coprime (t'.q j).natAbs (t'.m k) := by
      have hall := hv'.q_dm_coprime j (j + 1) (j + 2) (fin3_ne_add_one j) (fin3_ne_add_two j)
        (fin3_add_one_ne_add_two j)
      have hk_or : k = j + 1 ∨ k = j + 2 := by
        fin_cases j <;> fin_cases k <;> simp_all
      rcases hk_or with rfl | rfl
      · exact hall.coprime_dvd_right
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      · exact hall.coprime_dvd_right (dvd_mul_left _ _)
    have h2 : Nat.Coprime (t'.qss j) (t'.m k) :=
      h1.coprime_dvd_left (by rw [fin3_qss_eq]; exact v1ZeroQssAux_dvd_natAbs _ _)
    have h3 : (u k).natAbs ∣ t'.m k := by
      rw [hu_natAbs]; exact Nat.div_dvd_of_dvd (hg0_dvd k)
    exact (h2.coprime_dvd_right h3).symm
  have : ∀ j : Fin 3, NeZero (t.qss j) := fun j =>
    ⟨by rw [fin3_qss_eq]; exact (v1ZeroQssAux_pos _ _).ne'⟩
  have hu1_unit : ∀ j : Fin 3, IsUnit ((u (j + 1) : ℤ) : ZMod (t.qss j)) := fun j =>
    isUnit_intCast_zmod (hu_cop j (j + 1) (fin3_ne_add_one j).symm)
  have hu2_unit : ∀ j : Fin 3, IsUnit ((u (j + 2) : ℤ) : ZMod (t.qss j)) := fun j =>
    isUnit_intCast_zmod (hu_cop j (j + 2) (fin3_ne_add_two j).symm)
  let r : ∀ j : Fin 3, ZMod (t.qss j) := fun j =>
    ((hu1_unit j).unit * (hu2_unit j).unit⁻¹ : (ZMod (t.qss j))ˣ)
  have hr_cop : ∀ j : Fin 3, Nat.Coprime (r j).val (t.qss j) := by
    intro j
    have hunit : IsUnit (r j) := Units.isUnit _
    have hcast : ((r j).val : ZMod (t.qss j)) = r j := ZMod.natCast_zmod_val _
    rw [← hcast] at hunit
    exact (ZMod.isUnit_iff_coprime (r j).val (t.qss j)).mp hunit
  have hr_mod : ∀ j : Fin 3, Int.ModEq (t.qss j : ℤ) (u (j + 1)) (((r j).val : ℤ) * u (j + 2)) := by
    intro j
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 : ((hu1_unit j).unit : ZMod (t.qss j)) = ((u (j + 1) : ℤ) : ZMod (t.qss j)) :=
      (hu1_unit j).unit_spec
    have h2 : ((hu2_unit j).unit : ZMod (t.qss j)) = ((u (j + 2) : ℤ) : ZMod (t.qss j)) :=
      (hu2_unit j).unit_spec
    rw [← h1, ← h2]
    dsimp only [r]
    rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have hr_cubic : ∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
      Int.ModEq
        ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          ((r j).val : ℤ) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2) := by
    intro j p hp hpdvd
    have hpdvd' : p ∣ t'.qss j := by rwa [hqss_eq j]
    have hprops := prime_dvd_qss_props hv' hp hpdvd'
    set a := (t'.q j).natAbs.factorization p
    set b := (t'.q (j + 1)).natAbs.factorization p
    set e := a - 2 * b
    have h2b_lt : 2 * b < a := hprops.2.1
    have hpe_dvd_qss : p ^ e ∣ t'.qss j := by
      rw [← hprops.2.2.1]
      exact Nat.ordProj_dvd _ _
    have hpa_dvd_sub : (p : ℤ) ^ a ∣ t'.X (j + 1) - t'.X (j + 2) := by
      have h1 : (p : ℤ) ^ a ∣ t'.q j := by
        rw [← Nat.cast_pow, Int.natCast_dvd]
        exact Nat.ordProj_dvd _ _
      exact dvd_trans h1 (q_dvd_X_sub hv' j)
    have hpb_dvd1 : (p : ℤ) ^ b ∣ t'.q (j + 1) := by
      rw [← Nat.cast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd _ _
    have hpb_dvd2 : (p : ℤ) ^ b ∣ t'.q (j + 2) := by
      rw [← Nat.cast_pow, Int.natCast_dvd, ← hprops.2.2.2.1]
      exact Nat.ordProj_dvd _ _
    set q1' : ℤ := t'.q (j + 1) / (p : ℤ) ^ b
    set q2' : ℤ := t'.q (j + 2) / (p : ℤ) ^ b
    have hq1_eq : (p : ℤ) ^ b * q1' = t'.q (j + 1) := Int.mul_ediv_cancel' hpb_dvd1
    have hq2_eq : (p : ℤ) ^ b * q2' = t'.q (j + 2) := Int.mul_ediv_cancel' hpb_dvd2
    have hX_sub_eq : t'.X (j + 1) - t'.X (j + 2) =
        (p : ℤ) ^ (2 * b) * ((g0 : ℤ) ^ 3 *
          ((t'.d (j + 1) : ℤ) * q1' ^ 2 * (u (j + 1)) ^ 3 -
            (t'.d (j + 2) : ℤ) * q2' ^ 2 * (u (j + 2)) ^ 3)) := by
      rw [fin3_X_eq, fin3_X_eq, ← hq1_eq, ← hq2_eq, ← hg0_mul_u (j + 1), ← hg0_mul_u (j + 2)]
      rw [pow_mul]
      ring
    have hpa_split : (p : ℤ) ^ a = (p : ℤ) ^ (2 * b) * (p : ℤ) ^ e := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpa_split, hX_sub_eq] at hpa_dvd_sub
    have hp2b_ne : (p : ℤ) ^ (2 * b) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpe_dvd_g0 : (p : ℤ) ^ e ∣ (g0 : ℤ) ^ 3 *
        ((t'.d (j + 1) : ℤ) * q1' ^ 2 * (u (j + 1)) ^ 3 -
          (t'.d (j + 2) : ℤ) * q2' ^ 2 * (u (j + 2)) ^ 3) :=
      (mul_dvd_mul_iff_left hp2b_ne).mp hpa_dvd_sub
    have hnd_g0 : ¬ p ∣ g0 := fun h => hprops.2.2.2.2.2.2.1 (dvd_trans h (hg0_dvd (j + 1)))
    have hcop_g0 : Nat.Coprime ((g0 : ℤ) ^ 3).natAbs (p ^ e) := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact ((hp.coprime_iff_not_dvd.mpr hnd_g0).symm.pow_left 3).pow_right e
    have hpe_dvd_u : (p : ℤ) ^ e ∣
        (t'.d (j + 1) : ℤ) * q1' ^ 2 * (u (j + 1)) ^ 3 -
          (t'.d (j + 2) : ℤ) * q2' ^ 2 * (u (j + 2)) ^ 3 := by
      rw [← Nat.cast_pow] at hpe_dvd_g0 ⊢
      exact int_dvd_of_coprime_mul hcop_g0 hpe_dvd_g0
    have hmod_pe : Int.ModEq ((p : ℤ) ^ e) (u (j + 1)) (((r j).val : ℤ) * u (j + 2)) := by
      apply (hr_mod j).of_dvd
      rw [← hqss_eq j, ← Nat.cast_pow]
      exact Int.natCast_dvd_natCast.mpr hpe_dvd_qss
    have hmod_cube : Int.ModEq ((p : ℤ) ^ e) ((u (j + 1)) ^ 3)
        (((r j).val : ℤ) ^ 3 * (u (j + 2)) ^ 3) := by
      simpa [mul_pow] using hmod_pe.pow 3
    have hmod_X : Int.ModEq ((p : ℤ) ^ e)
        ((t'.d (j + 1) : ℤ) * q1' ^ 2 * (u (j + 1)) ^ 3)
        ((t'.d (j + 2) : ℤ) * q2' ^ 2 * (u (j + 2)) ^ 3) := by
      rw [Int.modEq_iff_dvd, ← neg_sub]
      exact dvd_neg.mpr hpe_dvd_u
    have hmod_sub : Int.ModEq ((p : ℤ) ^ e)
        ((t'.d (j + 1) : ℤ) * q1' ^ 2 * (((r j).val : ℤ) ^ 3 * (u (j + 2)) ^ 3))
        ((t'.d (j + 2) : ℤ) * q2' ^ 2 * (u (j + 2)) ^ 3) :=
      ((Int.ModEq.refl _).mul hmod_cube).symm.trans hmod_X
    rw [Int.modEq_iff_dvd] at hmod_sub
    have hfac : (t'.d (j + 2) : ℤ) * q2' ^ 2 * (u (j + 2)) ^ 3 -
        (t'.d (j + 1) : ℤ) * q1' ^ 2 * (((r j).val : ℤ) ^ 3 * (u (j + 2)) ^ 3) =
        (u (j + 2)) ^ 3 * ((t'.d (j + 2) : ℤ) * q2' ^ 2 -
          (t'.d (j + 1) : ℤ) * q1' ^ 2 * ((r j).val : ℤ) ^ 3) := by ring
    rw [hfac] at hmod_sub
    have hnd_u2 : ¬ p ∣ (u (j + 2)).natAbs := fun h =>
      hprops.2.2.2.2.2.2.2 (dvd_trans h (by rw [hu_natAbs]; exact Nat.div_dvd_of_dvd (hg0_dvd (j + 2))))
    have hcop_u2 : Nat.Coprime ((u (j + 2)) ^ 3).natAbs (p ^ e) := by
      rw [Int.natAbs_pow]
      exact ((hp.coprime_iff_not_dvd.mpr hnd_u2).symm.pow_left 3).pow_right e
    have hpe_final : (p : ℤ) ^ e ∣ (t'.d (j + 2) : ℤ) * q2' ^ 2 -
        (t'.d (j + 1) : ℤ) * q1' ^ 2 * ((r j).val : ℤ) ^ 3 := by
      rw [← Nat.cast_pow] at hmod_sub ⊢
      exact int_dvd_of_coprime_mul hcop_u2 hmod_sub
    have hmod_final : Int.ModEq ((p : ℤ) ^ e)
        ((t'.d (j + 1) : ℤ) * q1' ^ 2 * ((r j).val : ℤ) ^ 3)
        ((t'.d (j + 2) : ℤ) * q2' ^ 2) := Int.modEq_iff_dvd.mpr hpe_final
    simpa [a, b, e, q1', q2', hd, hq] using hmod_final
  have hu_mem : v1ZeroIntToReal u ∈
      v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
        ((r 0).val : ℤ) ((r 1).val : ℤ) ((r 2).val : ℤ) := by
    refine ⟨u, ?_, rfl⟩
    exact ⟨hr_mod 0, hr_mod 1, hr_mod 2⟩
  exact ⟨hprim, r, hr_cop, hr_cubic, hu_mem⟩

private lemma dual_vec_coords_and_cong {t : V1ZeroTuple}
    (lam : Fin 3 → ℤ) (y : Fin 3 → ℝ)
    (hy_dual : y ∈ dualLattice
      (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
        (lam 0) (lam 1) (lam 2)))
    (hy_ne : y ≠ 0) :
    ∃ z : Fin 3 → ℤ,
      z ≠ 0 ∧
      y 0 = (z 0 : ℝ) / ((v1ZeroQss3 t : ℝ) * (v1ZeroQss4 t : ℝ)) ∧
      y 1 = (z 1 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss4 t : ℝ)) ∧
      y 2 = (z 2 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ)) ∧
      (∀ j : Fin 3, (t.qss j : ℤ) ∣
        (t.qss (j + 1) : ℤ) * z (j + 1) * lam j + (t.qss (j + 2) : ℤ) * z (j + 2)) := by
  have hqss_pos : ∀ j : Fin 3, 0 < t.qss j := fun j => by
    rw [fin3_qss_eq]; exact v1ZeroQssAux_pos _ _
  have hq2_posR : (0 : ℝ) < (v1ZeroQss2 t : ℝ) := Nat.cast_pos.mpr (hqss_pos 0)
  have hq3_posR : (0 : ℝ) < (v1ZeroQss3 t : ℝ) := Nat.cast_pos.mpr (hqss_pos 1)
  have hq4_posR : (0 : ℝ) < (v1ZeroQss4 t : ℝ) := Nat.cast_pos.mpr (hqss_pos 2)
  have hqss_posR : ∀ j : Fin 3, (0 : ℝ) < (t.qss j : ℝ) := fun j =>
    Nat.cast_pos.mpr (hqss_pos j)
  have hmem_dual := mem_dualLattice.mp hy_dual
  let v0 : Fin 3 → ℤ := fun i => if i = 0 then (v1ZeroQss3 t : ℤ) * (v1ZeroQss4 t : ℤ) else 0
  let v1 : Fin 3 → ℤ := fun i => if i = 1 then (v1ZeroQss2 t : ℤ) * (v1ZeroQss4 t : ℤ) else 0
  let v2 : Fin 3 → ℤ := fun i => if i = 2 then (v1ZeroQss2 t : ℤ) * (v1ZeroQss3 t : ℤ) else 0
  have hv0_mem : v0 ∈ v1ZeroCongLattice (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
      (lam 0) (lam 1) (lam 2) := by
    have h0 : v0 0 = (v1ZeroQss3 t : ℤ) * (v1ZeroQss4 t : ℤ) := by simp [v0]
    have h1 : v0 1 = 0 := by simp [v0]
    have h2 : v0 2 = 0 := by simp [v0]
    refine ⟨by rw [h1, h2, mul_zero], ?_, ?_⟩
    · rw [h0, h2, Int.modEq_iff_dvd]; exact ⟨lam 1 * (v1ZeroQss4 t : ℤ), by ring⟩
    · rw [h0, h1, Int.modEq_iff_dvd]; exact ⟨-(v1ZeroQss3 t : ℤ), by ring⟩
  have hv1_mem : v1 ∈ v1ZeroCongLattice (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
      (lam 0) (lam 1) (lam 2) := by
    have h0 : v1 0 = 0 := by simp [v1]
    have h1 : v1 1 = (v1ZeroQss2 t : ℤ) * (v1ZeroQss4 t : ℤ) := by simp [v1]
    have h2 : v1 2 = 0 := by simp [v1]
    refine ⟨?_, by rw [h0, h2, mul_zero], ?_⟩
    · rw [h1, h2, Int.modEq_iff_dvd]; exact ⟨-(v1ZeroQss4 t : ℤ), by ring⟩
    · rw [h0, h1, Int.modEq_iff_dvd]; exact ⟨lam 2 * (v1ZeroQss2 t : ℤ), by ring⟩
  have hv2_mem : v2 ∈ v1ZeroCongLattice (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
      (lam 0) (lam 1) (lam 2) := by
    have h0 : v2 0 = 0 := by simp [v2]
    have h1 : v2 1 = 0 := by simp [v2]
    have h2 : v2 2 = (v1ZeroQss2 t : ℤ) * (v1ZeroQss3 t : ℤ) := by simp [v2]
    refine ⟨?_, ?_, by rw [h0, h1, mul_zero]⟩
    · rw [h1, h2, Int.modEq_iff_dvd]; exact ⟨lam 0 * (v1ZeroQss3 t : ℤ), by ring⟩
    · rw [h0, h2, Int.modEq_iff_dvd]; exact ⟨-(v1ZeroQss2 t : ℤ), by ring⟩
  obtain ⟨z0, hz0⟩ := hmem_dual _ ⟨v0, hv0_mem, rfl⟩
  obtain ⟨z1, hz1⟩ := hmem_dual _ ⟨v1, hv1_mem, rfl⟩
  obtain ⟨z2, hz2⟩ := hmem_dual _ ⟨v2, hv2_mem, rfl⟩
  let z : Fin 3 → ℤ := fun i => if i = 0 then z0 else if i = 1 then z1 else z2
  have hz_0 : z 0 = z0 := by simp [z]
  have hz_1 : z 1 = z1 := by simp [z]
  have hz_2 : z 2 = z2 := by simp [z]
  have hy0_eq : y 0 = (z 0 : ℝ) / ((v1ZeroQss3 t : ℝ) * (v1ZeroQss4 t : ℝ)) := by
    rw [eq_div_iff (mul_pos hq3_posR hq4_posR).ne', hz_0]
    simpa [dotProduct, Fin.sum_univ_three, v1ZeroIntToReal, v0] using hz0
  have hy1_eq : y 1 = (z 1 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss4 t : ℝ)) := by
    rw [eq_div_iff (mul_pos hq2_posR hq4_posR).ne', hz_1]
    simpa [dotProduct, Fin.sum_univ_three, v1ZeroIntToReal, v1] using hz1
  have hy2_eq : y 2 = (z 2 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ)) := by
    rw [eq_div_iff (mul_pos hq2_posR hq3_posR).ne', hz_2]
    simpa [dotProduct, Fin.sum_univ_three, v1ZeroIntToReal, v2] using hz2
  have hy_eq_gen : ∀ j : Fin 3,
      y j = (z j : ℝ) / ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) := by
    intro j
    fin_cases j
    · exact hy0_eq
    · simpa [V1ZeroTuple.qss, mul_comm] using hy1_eq
    · exact hy2_eq
  have hz_ne : z ≠ 0 := by
    intro hz0'
    apply hy_ne
    ext j
    rw [hy_eq_gen j, hz0', Pi.zero_apply, Int.cast_zero, zero_div]
    rfl
  have hcong : ∀ j : Fin 3,
      (t.qss j : ℤ) ∣ (t.qss (j + 1) : ℤ) * z (j + 1) * lam j +
        (t.qss (j + 2) : ℤ) * z (j + 2) := by
    intro j
    let w : Fin 3 → ℤ := fun i =>
      if i = j + 1 then lam j * ((t.qss (j + 1) : ℤ) * (t.qss (j + 2) : ℤ))
      else if i = j + 2 then (t.qss (j + 1) : ℤ) * (t.qss (j + 2) : ℤ)
      else 0
    have hw_mem : w ∈ v1ZeroCongLattice (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
        (lam 0) (lam 1) (lam 2) := by
      fin_cases j
      · have hw0 : w 0 = 0 := by simp [w]
        have hw1 : w 1 = lam 0 * ((v1ZeroQss3 t : ℤ) * (v1ZeroQss4 t : ℤ)) := by
          simp [w, V1ZeroTuple.qss]
        have hw2 : w 2 = (v1ZeroQss3 t : ℤ) * (v1ZeroQss4 t : ℤ) := by
          simp [w, V1ZeroTuple.qss]
        refine ⟨by rw [hw1, hw2], ?_, ?_⟩
        · rw [hw0, hw2, Int.modEq_iff_dvd]; exact ⟨-(v1ZeroQss4 t : ℤ), by ring⟩
        · rw [hw0, hw1, Int.modEq_iff_dvd]; exact ⟨lam 2 * lam 0 * (v1ZeroQss3 t : ℤ), by ring⟩
      · have hw0 : w 0 = (v1ZeroQss4 t : ℤ) * (v1ZeroQss2 t : ℤ) := by
          simp [w, V1ZeroTuple.qss]
        have hw1 : w 1 = 0 := by simp [w]
        have hw2 : w 2 = lam 1 * ((v1ZeroQss4 t : ℤ) * (v1ZeroQss2 t : ℤ)) := by
          simp [w, V1ZeroTuple.qss]
        refine ⟨?_, by rw [hw0, hw2], ?_⟩
        · rw [hw1, hw2, Int.modEq_iff_dvd]; exact ⟨lam 0 * lam 1 * (v1ZeroQss4 t : ℤ), by ring⟩
        · rw [hw0, hw1, Int.modEq_iff_dvd]; exact ⟨-(v1ZeroQss2 t : ℤ), by ring⟩
      · have hw0 : w 0 = lam 2 * ((v1ZeroQss2 t : ℤ) * (v1ZeroQss3 t : ℤ)) := by
          simp [w, V1ZeroTuple.qss]
        have hw1 : w 1 = (v1ZeroQss2 t : ℤ) * (v1ZeroQss3 t : ℤ) := by
          simp [w, V1ZeroTuple.qss]
        have hw2 : w 2 = 0 := by simp [w]
        refine ⟨?_, ?_, by rw [hw0, hw1]⟩
        · rw [hw1, hw2, Int.modEq_iff_dvd]; exact ⟨-(v1ZeroQss3 t : ℤ), by ring⟩
        · rw [hw0, hw2, Int.modEq_iff_dvd]; exact ⟨lam 1 * lam 2 * (v1ZeroQss2 t : ℤ), by ring⟩
    obtain ⟨m, hm⟩ := hmem_dual _ ⟨w, hw_mem, rfl⟩
    have hdot_eq : dotProduct y (v1ZeroIntToReal w) =
        (((t.qss (j + 1) : ℤ) * z (j + 1) * lam j + (t.qss (j + 2) : ℤ) * z (j + 2) : ℤ) : ℝ) /
          (t.qss j : ℝ) := by
      have hsum : dotProduct y (v1ZeroIntToReal w) =
          y (j + 1) * ((lam j : ℝ) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ))) +
          y (j + 2) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) := by
        fin_cases j
        · simp [dotProduct, Fin.sum_univ_three, v1ZeroIntToReal, w]
        · simp [dotProduct, Fin.sum_univ_three, v1ZeroIntToReal, w]
          ring
        · simp [dotProduct, Fin.sum_univ_three, v1ZeroIntToReal, w]
      rw [hsum, hy_eq_gen (j + 1), hy_eq_gen (j + 2)]
      have hidx1 : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
      have hidx2 : j + 1 + 2 = j := by fin_cases j <;> decide
      have hidx3 : j + 2 + 1 = j := by fin_cases j <;> decide
      have hidx4 : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
      rw [hidx1, hidx2, hidx3, hidx4]
      have hq0ne : (t.qss j : ℝ) ≠ 0 := (hqss_posR j).ne'
      have hq1ne : (t.qss (j + 1) : ℝ) ≠ 0 := (hqss_posR (j + 1)).ne'
      have hq2ne : (t.qss (j + 2) : ℝ) ≠ 0 := (hqss_posR (j + 2)).ne'
      push_cast
      field_simp
    rw [hdot_eq, div_eq_iff (hqss_posR j).ne'] at hm
    have hm_int : (t.qss (j + 1) : ℤ) * z (j + 1) * lam j + (t.qss (j + 2) : ℤ) * z (j + 2) =
        (t.qss j : ℤ) * m := by
      have hm' : (((t.qss (j + 1) : ℤ) * z (j + 1) * lam j +
          (t.qss (j + 2) : ℤ) * z (j + 2) : ℤ) : ℝ) = (((t.qss j : ℤ) * m : ℤ) : ℝ) := by
        rw [hm, Int.cast_mul, Int.cast_natCast, mul_comm]
      exact_mod_cast hm'
    exact ⟨m, hm_int⟩
  exact ⟨z, hz_ne, hy0_eq, hy1_eq, hy2_eq, hcong⟩

private lemma dual_vec_size_bounds {B : ℝ} (hB : 100 < B) {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t)
    (y : Fin 3 → ℝ) (z : Fin 3 → ℤ) (T : ℝ)
    (hz_ne : z ≠ 0)
    (hy0_eq : y 0 = (z 0 : ℝ) / ((v1ZeroQss3 t : ℝ) * (v1ZeroQss4 t : ℝ)))
    (hy1_eq : y 1 = (z 1 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss4 t : ℝ)))
    (hy2_eq : y 2 = (z 2 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ)))
    (hT : B ^ (0.9 : ℝ) < T)
    (hnorm : dualNorm
      {x : Fin 3 → ℝ | ∀ j : Fin 3,
        x j ∈ Set.Icc (-(B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ)))
          (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))}
      y < 2 * T⁻¹) :
    (∀ j : Fin 3, |(z j : ℝ)| < 8 * B / T) ∧ T < 8 * B := by
  have hv := ht.valid
  have hBpos : 0 < B := by linarith
  have hTpos : 0 < T := lt_trans (Real.rpow_pos_of_pos hBpos _) hT
  have hqss_posR : ∀ j : Fin 3, (0 : ℝ) < (t.qss j : ℝ) := fun j =>
    Nat.cast_pos.mpr (by rw [fin3_qss_eq]; exact v1ZeroQssAux_pos _ _)
  have hy_eq_gen : ∀ j : Fin 3,
      y j = (z j : ℝ) / ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) := by
    intro j
    fin_cases j
    · exact hy0_eq
    · simpa [V1ZeroTuple.qss, mul_comm] using hy1_eq
    · exact hy2_eq
  set R : ℝ := B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ)
  have hg0_pos : 0 < v1ZeroG0 t := Nat.gcd_pos_of_pos_right _ (hv.m_pos 2)
  have hg0_posR : (0 : ℝ) < (v1ZeroG0 t : ℝ) := Nat.cast_pos.mpr hg0_pos
  have hR_pos : 0 < R := div_pos (Real.rpow_pos_of_pos hBpos _) hg0_posR
  set K : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ j : Fin 3, x j ∈ Set.Icc (-R) R}
  have hK_bdd : BddAbove ((fun x : Fin 3 → ℝ => |dotProduct y x|) '' K) := by
    refine ⟨∑ j : Fin 3, |y j| * R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc |dotProduct y x|
        = |∑ j : Fin 3, y j * x j| := rfl
      _ ≤ ∑ j : Fin 3, |y j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, |y j| * R := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr (hx j)) (abs_nonneg _)
  have hg0_le : (v1ZeroG0 t : ℝ) ≤ B ^ (0.002 : ℝ) := by
    have hdvd : v1ZeroG0 t ∣ Nat.gcd (t.m 0) (t.m 1) := Nat.gcd_dvd_left _ _
    have hpos_gcd : 0 < Nat.gcd (t.m 0) (t.m 1) := Nat.gcd_pos_of_pos_left _ (hv.m_pos 0)
    have hle_nat : v1ZeroG0 t ≤ Nat.gcd (t.m 0) (t.m 1) := Nat.le_of_dvd hpos_gcd hdvd
    have hle_real : (v1ZeroG0 t : ℝ) ≤ (Nat.gcd (t.m 0) (t.m 1) : ℝ) := by exact_mod_cast hle_nat
    exact le_trans hle_real (ht.m_gcd_le 0 1 (by decide))
  have hqss_lt : ∀ k : Fin 3, (t.qss k : ℝ) < 2 * B := by
    intro k
    have hdvd : t.qss k ∣ (t.q k).natAbs := by
      rw [fin3_qss_eq]; exact v1ZeroQssAux_dvd_natAbs _ _
    have hle : (t.qss k : ℝ) ≤ ((t.q k).natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (hv.q_ne_zero k)) hdvd
    have hdd := hv.ddq_lt k (k + 1) (k + 2) (fin3_ne_add_one k) (fin3_ne_add_two k)
      (fin3_add_one_ne_add_two k)
    have hd1 : (1 : ℝ) ≤ (t.d (k + 1) : ℝ) := by exact_mod_cast hv.d_pos (k + 1)
    have hd2 : (1 : ℝ) ≤ (t.d (k + 2) : ℝ) := by exact_mod_cast hv.d_pos (k + 2)
    have h1 : ((t.q k).natAbs : ℝ) ≤
        (t.d (k + 1) : ℝ) * (t.d (k + 2) : ℝ) * ((t.q k).natAbs : ℝ) := by
      have hprod : (1 : ℝ) ≤ (t.d (k + 1) : ℝ) * (t.d (k + 2) : ℝ) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (t.q k).natAbs]
    linarith
  have hz_bound : ∀ j : Fin 3, |(z j : ℝ)| < 8 * B / T := by
    intro j
    let ej : Fin 3 → ℝ := fun i => if i = j then R else 0
    have hej_mem : ej ∈ K := by
      intro i
      by_cases hi : i = j
      · simp only [ej, if_pos hi, Set.mem_Icc]
        exact ⟨by linarith, le_rfl⟩
      · simp only [ej, if_neg hi, Set.mem_Icc]
        exact ⟨by linarith, hR_pos.le⟩
    have hdot_le : |dotProduct y ej| < 2 * T⁻¹ :=
      lt_of_le_of_lt (le_csSup hK_bdd ⟨ej, hej_mem, rfl⟩) hnorm
    have hdot_eq : dotProduct y ej = y j * R := by
      simp [dotProduct, ej]
    rw [hdot_eq, abs_mul, abs_of_pos hR_pos, hy_eq_gen j, abs_div,
      abs_of_pos (mul_pos (hqss_posR (j + 1)) (hqss_posR (j + 2)))] at hdot_le
    have hB1002_pos : 0 < B ^ (1.002 : ℝ) := Real.rpow_pos_of_pos hBpos _
    have hq1ne : (t.qss (j + 1) : ℝ) ≠ 0 := (hqss_posR (j + 1)).ne'
    have hq2ne : (t.qss (j + 2) : ℝ) ≠ 0 := (hqss_posR (j + 2)).ne'
    have hg0ne : (v1ZeroG0 t : ℝ) ≠ 0 := hg0_posR.ne'
    have hmul_lt : |(z j : ℝ)| * B ^ (1.002 : ℝ) <
        2 * T⁻¹ * (v1ZeroG0 t : ℝ) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) := by
      have hdenom_pos : 0 < ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) * (v1ZeroG0 t : ℝ) :=
        mul_pos (mul_pos (hqss_posR (j + 1)) (hqss_posR (j + 2))) hg0_posR
      have h1 := mul_lt_mul_of_pos_right hdot_le hdenom_pos
      have hlhs : |(z j : ℝ)| / ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) * R *
          (((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) * (v1ZeroG0 t : ℝ)) =
          |(z j : ℝ)| * B ^ (1.002 : ℝ) := by
        simp only [R]
        field_simp
      have hrhs : 2 * T⁻¹ *
          (((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) * (v1ZeroG0 t : ℝ)) =
          2 * T⁻¹ * (v1ZeroG0 t : ℝ) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) := by ring
      linarith
    have hprod_le : (v1ZeroG0 t : ℝ) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) ≤
        B ^ (0.002 : ℝ) * ((2 * B) * (2 * B)) := by
      have hqprod : (t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ) ≤ (2 * B) * (2 * B) :=
        mul_le_mul (hqss_lt (j + 1)).le (hqss_lt (j + 2)).le (hqss_posR (j + 2)).le (by positivity)
      exact mul_le_mul hg0_le hqprod
        (mul_pos (hqss_posR (j + 1)) (hqss_posR (j + 2))).le (Real.rpow_pos_of_pos hBpos _).le
    have hTinv_pos : 0 < 2 * T⁻¹ := by positivity
    have hupper : 2 * T⁻¹ * (v1ZeroG0 t : ℝ) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ)) ≤
        (8 * B / T) * B ^ (1.002 : ℝ) := by
      have hexp : B ^ (0.002 : ℝ) * B = B ^ (1.002 : ℝ) := by
        calc B ^ (0.002 : ℝ) * B
            = B ^ (0.002 : ℝ) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = B ^ (0.002 + 1 : ℝ) := (Real.rpow_add hBpos _ _).symm
          _ = B ^ (1.002 : ℝ) := by norm_num
      have h1 : 2 * T⁻¹ * ((v1ZeroG0 t : ℝ) * ((t.qss (j + 1) : ℝ) * (t.qss (j + 2) : ℝ))) ≤
          2 * T⁻¹ * (B ^ (0.002 : ℝ) * ((2 * B) * (2 * B))) :=
        mul_le_mul_of_nonneg_left hprod_le hTinv_pos.le
      have h2 : 2 * T⁻¹ * (B ^ (0.002 : ℝ) * ((2 * B) * (2 * B))) =
          (8 * B / T) * B ^ (1.002 : ℝ) := by
        rw [← hexp, div_eq_mul_inv]
        ring
      linarith
    have hfinal : |(z j : ℝ)| * B ^ (1.002 : ℝ) < (8 * B / T) * B ^ (1.002 : ℝ) :=
      lt_of_lt_of_le hmul_lt hupper
    exact lt_of_mul_lt_mul_right hfinal hB1002_pos.le
  have hT_lt : T < 8 * B := by
    have hex : ∃ j : Fin 3, z j ≠ 0 := by
      by_contra h
      push Not at h
      exact hz_ne (funext h)
    obtain ⟨j, hj⟩ := hex
    have h1 : (1 : ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have h2 : (1 : ℝ) < 8 * B / T := lt_of_le_of_lt h1 (hz_bound j)
    rwa [one_lt_div hTpos] at h2
  exact ⟨hz_bound, hT_lt⟩

private lemma dual_vec_two_nonzero {B T : ℝ} (hB : 100 < B) (hT : B ^ (0.9 : ℝ) < T)
    {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) (lam z : Fin 3 → ℤ)
    (hz_ne : z ≠ 0) (hz_bound : ∀ j : Fin 3, |(z j : ℝ)| < 8 * B / T)
    (hcong : ∀ j : Fin 3, (t.qss j : ℤ) ∣
      (t.qss (j + 1) : ℤ) * z (j + 1) * lam j + (t.qss (j + 2) : ℤ) * z (j + 2)) :
    ∃ j k : Fin 3, j ≠ k ∧ z j ≠ 0 ∧ z k ≠ 0 := by
  have hBpos : 0 < B := by linarith
  have hqss_cop : ∀ j k : Fin 3, j ≠ k → Nat.Coprime (t.qss j) (t.qss k) :=
    fun _ _ hjk => qss_coprime ht.valid hjk
  by_contra hno
  push Not at hno
  have hex : ∃ a : Fin 3, z a ≠ 0 := by
    by_contra h
    push Not at h
    exact hz_ne (funext h)
  obtain ⟨a, ha⟩ := hex
  have ha2 : z (a + 2) = 0 := hno a (a + 2) (fin3_ne_add_two a) ha
  have hdiv := hcong (a + 1)
  have hidx1 : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
  have hidx2 : a + 1 + 2 = a := by fin_cases a <;> decide
  rw [hidx1, hidx2, ha2, mul_zero, zero_mul, zero_add] at hdiv
  have hcop_a : Nat.Coprime (t.qss a : ℤ).natAbs (t.qss (a + 1)) := by
    simpa using hqss_cop a (a + 1) (fin3_ne_add_one a)
  have hdvd_za : (t.qss (a + 1) : ℤ) ∣ z a := int_dvd_of_coprime_mul hcop_a hdiv
  have hqss_le_za : (t.qss (a + 1) : ℝ) ≤ |(z a : ℝ)| := by
    have h1 : t.qss (a + 1) ≤ (z a).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp hdvd_za)
    have h2 : |(z a : ℝ)| = ((z a).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h2]
    exact_mod_cast h1
  have hqss_ge : B ^ (0.992 : ℝ) ≤ (t.qss (a + 1) : ℝ) :=
    (part1_bounds hB ht).2.2.2.1 (a + 1)
  have hza_lt : |(z a : ℝ)| < 8 * B ^ (0.1 : ℝ) := by
    have h1 := hz_bound a
    have h2 : 8 * B / T < 8 * B / B ^ (0.9 : ℝ) :=
      div_lt_div_of_pos_left (by positivity) (Real.rpow_pos_of_pos hBpos _) hT
    have h3 : 8 * B / B ^ (0.9 : ℝ) = 8 * B ^ (0.1 : ℝ) := by
      rw [mul_div_assoc]
      congr 1
      rw [div_eq_iff (Real.rpow_pos_of_pos hBpos _).ne', ← Real.rpow_add hBpos]
      norm_num
    linarith
  have hlt_pow : B ^ (0.992 : ℝ) < 8 * B ^ (0.1 : ℝ) := by linarith
  have hexp : B ^ (0.892 : ℝ) * B ^ (0.1 : ℝ) = B ^ (0.992 : ℝ) := by
    rw [← Real.rpow_add hBpos]; norm_num
  have hpos01 : 0 < B ^ (0.1 : ℝ) := Real.rpow_pos_of_pos hBpos _
  rw [← hexp] at hlt_pow
  have hlt_0892 : B ^ (0.892 : ℝ) < 8 := lt_of_mul_lt_mul_right hlt_pow hpos01.le
  have hge_half : B ^ (0.5 : ℝ) ≤ B ^ (0.892 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hgt_8 : (8 : ℝ) < B ^ (0.5 : ℝ) := by
    have hsq : (B ^ (0.5 : ℝ)) ^ 2 = B := by
      rw [sq, ← Real.rpow_add hBpos]; norm_num
    have hpos05 : 0 ≤ B ^ (0.5 : ℝ) := (Real.rpow_pos_of_pos hBpos _).le
    nlinarith only [hsq, hB, hpos05]
  linarith

private lemma dual_vec_cubic_div {B : ℝ} {t : V1ZeroTuple} (hv : IsV1ZeroTuple B t)
    (lam z : Fin 3 → ℤ)
    (hlam_cubic : ∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
      Int.ModEq
        ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          (lam j) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2))
    (hcong : ∀ j : Fin 3, (t.qss j : ℤ) ∣
      (t.qss (j + 1) : ℤ) * z (j + 1) * lam j + (t.qss (j + 2) : ℤ) * z (j + 2))
    (j : Fin 3) :
    (t.qss j : ℤ) ∣
      (t.d (j + 2) : ℤ) * (t.cTilde (j + 2)) ^ 2 * (t.qss (j + 1) : ℤ) * (z (j + 1)) ^ 3 +
        (t.d (j + 1) : ℤ) * (t.cTilde (j + 1)) ^ 2 * (t.qss (j + 2) : ℤ) * (z (j + 2)) ^ 3 := by
  have hqss_pos : ∀ k : Fin 3, 0 < t.qss k := fun k => by
    rw [fin3_qss_eq]; exact v1ZeroQssAux_pos _ _
  have hqss_cop : ∀ a b : Fin 3, a ≠ b → Nat.Coprime (t.qss a) (t.qss b) :=
    fun _ _ hab => qss_coprime hv hab
  set E : ℤ :=
    (t.d (j + 2) : ℤ) * (t.cTilde (j + 2)) ^ 2 * (t.qss (j + 1) : ℤ) * (z (j + 1)) ^ 3 +
      (t.d (j + 1) : ℤ) * (t.cTilde (j + 1)) ^ 2 * (t.qss (j + 2) : ℤ) * (z (j + 2)) ^ 3
  rw [Int.natCast_dvd]
  apply nat_dvd_of_primeFactors_pow_dvd (hqss_pos j).ne'
  intro p hp_mem
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hpdvd : p ∣ t.qss j := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hprops := prime_dvd_qss_props hv hp hpdvd
  set a := (t.q j).natAbs.factorization p
  set b := (t.q (j + 1)).natAbs.factorization p
  set e := (t.qss j).factorization p
  have he_eq : e = a - 2 * b := hprops.2.2.1
  have hpe_dvd_qss : p ^ e ∣ t.qss j := Nat.ordProj_dvd _ _
  have hcong_pe : Int.ModEq ((p : ℤ) ^ e)
      ((t.qss (j + 1) : ℤ) * z (j + 1) * lam j)
      (-((t.qss (j + 2) : ℤ) * z (j + 2))) := by
    rw [Int.modEq_iff_dvd]
    have h1 : (p : ℤ) ^ e ∣ (t.qss j : ℤ) := by
      rw [← Nat.cast_pow]; exact Int.natCast_dvd_natCast.mpr hpe_dvd_qss
    have h2 := dvd_trans h1 (hcong j)
    have heq : -((t.qss (j + 2) : ℤ) * z (j + 2)) -
        (t.qss (j + 1) : ℤ) * z (j + 1) * lam j =
        -((t.qss (j + 1) : ℤ) * z (j + 1) * lam j +
          (t.qss (j + 2) : ℤ) * z (j + 2)) := by ring
    rw [heq]
    exact dvd_neg.mpr h2
  have hcube : Int.ModEq ((p : ℤ) ^ e)
      (((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * (lam j) ^ 3)
      (-(((t.qss (j + 2) : ℤ) * z (j + 2)) ^ 3)) := by
    have h := hcong_pe.pow 3
    have h1 : ((t.qss (j + 1) : ℤ) * z (j + 1) * lam j) ^ 3 =
        ((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * (lam j) ^ 3 := by ring
    have h2 : (-((t.qss (j + 2) : ℤ) * z (j + 2))) ^ 3 =
        -(((t.qss (j + 2) : ℤ) * z (j + 2)) ^ 3) := by ring
    rwa [h1, h2] at h
  set q1' : ℤ := t.q (j + 1) / (p : ℤ) ^ b
  set q2' : ℤ := t.q (j + 2) / (p : ℤ) ^ b
  have hpb_dvd1 : (p : ℤ) ^ b ∣ t.q (j + 1) := by
    rw [← Nat.cast_pow, Int.natCast_dvd]; exact Nat.ordProj_dvd _ _
  have hpb_dvd2 : (p : ℤ) ^ b ∣ t.q (j + 2) := by
    rw [← Nat.cast_pow, Int.natCast_dvd, ← hprops.2.2.2.1]; exact Nat.ordProj_dvd _ _
  have hq1_eq : (p : ℤ) ^ b * q1' = (t.qss (j + 1) : ℤ) * t.cTilde (j + 1) := by
    rw [Int.mul_ediv_cancel' hpb_dvd1, qss_mul_cTilde]
  have hq2_eq : (p : ℤ) ^ b * q2' = (t.qss (j + 2) : ℤ) * t.cTilde (j + 2) := by
    rw [Int.mul_ediv_cancel' hpb_dvd2, qss_mul_cTilde]
  have hlam_c : Int.ModEq ((p : ℤ) ^ e)
      ((t.d (j + 1) : ℤ) * q1' ^ 2 * (lam j) ^ 3)
      ((t.d (j + 2) : ℤ) * q2' ^ 2) := by
    rw [he_eq]
    exact hlam_cubic j p hp hpdvd
  have hcomb1 : Int.ModEq ((p : ℤ) ^ e)
      (((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * ((t.d (j + 1) : ℤ) * q1' ^ 2 * (lam j) ^ 3))
      (((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * ((t.d (j + 2) : ℤ) * q2' ^ 2)) :=
    (Int.ModEq.refl _).mul hlam_c
  have hcomb2 : Int.ModEq ((p : ℤ) ^ e)
      (((t.d (j + 1) : ℤ) * q1' ^ 2) *
        (((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * (lam j) ^ 3))
      (((t.d (j + 1) : ℤ) * q1' ^ 2) *
        (-(((t.qss (j + 2) : ℤ) * z (j + 2)) ^ 3))) :=
    (Int.ModEq.refl _).mul hcube
  have hcomm_eq :
      ((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * ((t.d (j + 1) : ℤ) * q1' ^ 2 * (lam j) ^ 3) =
      ((t.d (j + 1) : ℤ) * q1' ^ 2) *
        (((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * (lam j) ^ 3) := by ring
  rw [hcomm_eq] at hcomb1
  have htrans := hcomb1.symm.trans hcomb2
  rw [Int.modEq_iff_dvd] at htrans
  have hsum_dvd : (p : ℤ) ^ e ∣
      (t.d (j + 2) : ℤ) * q2' ^ 2 * (t.qss (j + 1) : ℤ) ^ 3 * (z (j + 1)) ^ 3 +
        (t.d (j + 1) : ℤ) * q1' ^ 2 * (t.qss (j + 2) : ℤ) ^ 3 * (z (j + 2)) ^ 3 := by
    have heq :
        ((t.d (j + 1) : ℤ) * q1' ^ 2) * (-(((t.qss (j + 2) : ℤ) * z (j + 2)) ^ 3)) -
          ((t.qss (j + 1) : ℤ) * z (j + 1)) ^ 3 * ((t.d (j + 2) : ℤ) * q2' ^ 2) =
        -((t.d (j + 2) : ℤ) * q2' ^ 2 * (t.qss (j + 1) : ℤ) ^ 3 * (z (j + 1)) ^ 3 +
          (t.d (j + 1) : ℤ) * q1' ^ 2 * (t.qss (j + 2) : ℤ) ^ 3 * (z (j + 2)) ^ 3) := by ring
    rw [heq] at htrans
    exact dvd_neg.mp htrans
  have hmul_E : ((t.qss (j + 1) : ℤ) * (t.qss (j + 2) : ℤ)) ^ 2 * E =
      (p : ℤ) ^ (2 * b) *
        ((t.d (j + 2) : ℤ) * q2' ^ 2 * (t.qss (j + 1) : ℤ) ^ 3 * (z (j + 1)) ^ 3 +
          (t.d (j + 1) : ℤ) * q1' ^ 2 * (t.qss (j + 2) : ℤ) ^ 3 * (z (j + 2)) ^ 3) := by
    have hsq1 : ((t.qss (j + 1) : ℤ) * t.cTilde (j + 1)) ^ 2 = (p : ℤ) ^ (2 * b) * q1' ^ 2 := by
      rw [← hq1_eq, mul_pow, ← pow_mul, mul_comm b 2]
    have hsq2 : ((t.qss (j + 2) : ℤ) * t.cTilde (j + 2)) ^ 2 = (p : ℤ) ^ (2 * b) * q2' ^ 2 := by
      rw [← hq2_eq, mul_pow, ← pow_mul, mul_comm b 2]
    calc ((t.qss (j + 1) : ℤ) * (t.qss (j + 2) : ℤ)) ^ 2 * E
        = (t.d (j + 2) : ℤ) * ((t.qss (j + 2) : ℤ) * t.cTilde (j + 2)) ^ 2 *
            (t.qss (j + 1) : ℤ) ^ 3 * (z (j + 1)) ^ 3 +
          (t.d (j + 1) : ℤ) * ((t.qss (j + 1) : ℤ) * t.cTilde (j + 1)) ^ 2 *
            (t.qss (j + 2) : ℤ) ^ 3 * (z (j + 2)) ^ 3 := by simp only [E]; ring
      _ = (t.d (j + 2) : ℤ) * ((p : ℤ) ^ (2 * b) * q2' ^ 2) *
            (t.qss (j + 1) : ℤ) ^ 3 * (z (j + 1)) ^ 3 +
          (t.d (j + 1) : ℤ) * ((p : ℤ) ^ (2 * b) * q1' ^ 2) *
            (t.qss (j + 2) : ℤ) ^ 3 * (z (j + 2)) ^ 3 := by rw [hsq1, hsq2]
      _ = (p : ℤ) ^ (2 * b) *
            ((t.d (j + 2) : ℤ) * q2' ^ 2 * (t.qss (j + 1) : ℤ) ^ 3 * (z (j + 1)) ^ 3 +
              (t.d (j + 1) : ℤ) * q1' ^ 2 * (t.qss (j + 2) : ℤ) ^ 3 * (z (j + 2)) ^ 3) := by
            ring
  have hpe_dvd_mulE : ((p ^ e : ℕ) : ℤ) ∣
      ((t.qss (j + 1) : ℤ) * (t.qss (j + 2) : ℤ)) ^ 2 * E := by
    rw [Nat.cast_pow, hmul_E]
    exact dvd_mul_of_dvd_right hsum_dvd _
  have hcop_prod :
      Nat.Coprime (((t.qss (j + 1) : ℤ) * (t.qss (j + 2) : ℤ)) ^ 2).natAbs (p ^ e) := by
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hc1 : Nat.Coprime (t.qss (j + 1)) (p ^ e) :=
      (hqss_cop (j + 1) j (fin3_ne_add_one j).symm).coprime_dvd_right hpe_dvd_qss
    have hc2 : Nat.Coprime (t.qss (j + 2)) (p ^ e) :=
      (hqss_cop (j + 2) j (fin3_ne_add_two j).symm).coprime_dvd_right hpe_dvd_qss
    exact (hc1.mul_left hc2).pow_left 2
  exact Int.natCast_dvd.mp (int_dvd_of_coprime_mul hcop_prod hpe_dvd_mulE)

theorem v1_zero_case3_lattice {B : ℝ} (hB : 100 < B) {t : V1ZeroTuple}
    (ht : IsV1ZeroCase3 B t) :
    ((∀ j : Fin 3, B ^ (0.996 : ℝ) ≤ (t.m j : ℝ) ∧ (t.m j : ℝ) ≤ B ^ (1.002 : ℝ)) ∧
      (∀ j k : Fin 3, j ≠ k → Nat.Coprime (t.qss j) (t.qss k)) ∧
      (∀ j : Fin 3, (1 : ℝ) ≤ |(t.cTilde j : ℝ)| ∧ |(t.cTilde j : ℝ)| ≤ B ^ (0.004 : ℝ)) ∧
      (∀ j : Fin 3, B ^ (0.992 : ℝ) ≤ (t.qss j : ℝ)) ∧
      B ^ (2.976 : ℝ) ≤ (v1ZeroQssProd t : ℝ) ∧
      Nat.Coprime (v1ZeroG0 t) (v1ZeroQssProd t)) ∧
    (∃ L : Finset (Submodule ℤ (Fin 3 → ℝ)),
      L.card ≤ 3 ^ smallOmega (v1ZeroQssProd t) ∧
      (∀ Λ ∈ L,
        (∃ h : DiscreteTopology Λ, (haveI : DiscreteTopology Λ := h; IsZLattice ℝ Λ)) ∧
        latticeCovolume Λ = (v1ZeroQssProd t : ℝ) ∧
        ∃ lam : Fin 3 → ℤ,
          Λ = v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
            (lam 0) (lam 1) (lam 2) ∧
          (∀ j : Fin 3, Nat.Coprime (lam j).natAbs (t.qss j)) ∧
          (∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
            Int.ModEq
              ((p : ℤ) ^
                ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
              ((t.d (j + 1) : ℤ) *
                (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
                (lam j) ^ 3)
              ((t.d (j + 2) : ℤ) *
                (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2))) ∧
      (∀ t' : V1ZeroTuple, IsV1ZeroCase3 B t' → t'.d = t.d → t'.q = t.q →
        IsPrimVec (fun j : Fin 3 => (t'.m j : ℤ) / (v1ZeroG0 t' : ℤ)) ∧
        ∃ Λ ∈ L, v1ZeroIntToReal (fun j : Fin 3 => (t'.m j : ℤ) / (v1ZeroG0 t' : ℤ)) ∈ Λ)) ∧
    (∀ lam : Fin 3 → ℤ,
      (∀ j : Fin 3, Nat.Coprime (lam j).natAbs (t.qss j)) →
      (∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
        Int.ModEq
          ((p : ℤ) ^
            ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
          ((t.d (j + 1) : ℤ) *
            (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
            (lam j) ^ 3)
          ((t.d (j + 2) : ℤ) *
            (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)) →
      ∀ (y : Fin 3 → ℝ) (T : ℝ),
        y ∈ dualLattice
          (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
            (lam 0) (lam 1) (lam 2)) →
        y ≠ 0 →
        B ^ (0.9 : ℝ) < T →
        dualNorm
          {x : Fin 3 → ℝ | ∀ j : Fin 3,
            x j ∈ Set.Icc (-(B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ)))
              (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))}
          y < 2 * T⁻¹ →
        ∃ z : Fin 3 → ℤ,
          z ≠ 0 ∧
          y 0 = (z 0 : ℝ) / ((v1ZeroQss3 t : ℝ) * (v1ZeroQss4 t : ℝ)) ∧
          y 1 = (z 1 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss4 t : ℝ)) ∧
          y 2 = (z 2 : ℝ) / ((v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ)) ∧
          (∀ j : Fin 3, |(z j : ℝ)| < 8 * B / T) ∧
          T < 8 * B ∧
          (∃ j k : Fin 3, j ≠ k ∧ z j ≠ 0 ∧ z k ≠ 0) ∧
          (∀ j : Fin 3, z (j + 1) * z (j + 2) ≠ 0 →
            (t.qss j : ℤ) ∣
              (t.d (j + 2) : ℤ) * (t.cTilde (j + 2)) ^ 2 * (t.qss (j + 1) : ℤ) * (z (j + 1)) ^ 3 +
                (t.d (j + 1) : ℤ) * (t.cTilde (j + 1)) ^ 2 * (t.qss (j + 2) : ℤ) *
                  (z (j + 2)) ^ 3)) := by
  classical
  refine ⟨part1_bounds hB ht, ?_, ?_⟩
  · have hv := ht.valid
    have hqss_pos : ∀ j : Fin 3, 0 < t.qss j := fun j => by
      rw [fin3_qss_eq]; exact v1ZeroQssAux_pos _ _
    have : ∀ j : Fin 3, NeZero (t.qss j) := fun j => ⟨(hqss_pos j).ne'⟩
    have hqss_cop : ∀ j k : Fin 3, j ≠ k → Nat.Coprime (t.qss j) (t.qss k) :=
      fun _ _ hjk => qss_coprime hv hjk
    let S : ∀ j : Fin 3, Finset (ZMod (t.qss j)) := fun j =>
      Finset.univ.filter fun x : ZMod (t.qss j) =>
        Nat.Coprime x.val (t.qss j) ∧
        ∀ p : ℕ, p.Prime → p ∣ t.qss j →
          Int.ModEq
            ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
            ((t.d (j + 1) : ℤ) *
              (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
              (x.val : ℤ) ^ 3)
            ((t.d (j + 2) : ℤ) *
              (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)
    let Sall : Finset (ZMod (t.qss 0) × ZMod (t.qss 1) × ZMod (t.qss 2)) :=
      S 0 ×ˢ (S 1 ×ˢ S 2)
    let f : ZMod (t.qss 0) × ZMod (t.qss 1) × ZMod (t.qss 2) → Submodule ℤ (Fin 3 → ℝ) :=
      fun r => v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
        (r.1.val : ℤ) (r.2.1.val : ℤ) (r.2.2.val : ℤ)
    refine ⟨Sall.image f, ?_, ?_, ?_⟩
    · have hcard_j : ∀ j : Fin 3, (S j).card ≤ 3 ^ smallOmega (t.qss j) := fun j => by
        have h1 := card_admissible_lam_le hv j
        have h2 : (S j).card = Nat.card {x : ZMod (t.qss j) //
            Nat.Coprime x.val (t.qss j) ∧
            ∀ p : ℕ, p.Prime → p ∣ t.qss j →
              Int.ModEq
                ((p : ℤ) ^ ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
                ((t.d (j + 1) : ℤ) *
                  (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
                  (x.val : ℤ) ^ 3)
                ((t.d (j + 2) : ℤ) *
                  (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)} := by
          rw [← Fintype.card_coe (S j), ← Nat.card_eq_fintype_card]
          exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [S])
        omega
      have homega : smallOmega (v1ZeroQssProd t) =
          smallOmega (t.qss 0) + smallOmega (t.qss 1) + smallOmega (t.qss 2) := by
        change smallOmega (t.qss 0 * t.qss 1 * t.qss 2) = _
        have hc01 : Nat.Coprime (t.qss 0) (t.qss 1) := hqss_cop 0 1 (by decide)
        have hc01_2 : Nat.Coprime (t.qss 0 * t.qss 1) (t.qss 2) :=
          (hqss_cop 0 2 (by decide)).mul_left (hqss_cop 1 2 (by decide))
        rw [smallOmega_mul_of_coprime (mul_ne_zero (hqss_pos 0).ne' (hqss_pos 1).ne')
              (hqss_pos 2).ne' hc01_2,
            smallOmega_mul_of_coprime (hqss_pos 0).ne' (hqss_pos 1).ne' hc01]
      calc (Sall.image f).card
          ≤ Sall.card := Finset.card_image_le
        _ = (S 0).card * ((S 1).card * (S 2).card) := by
              simp [Sall, Finset.card_product]
        _ ≤ 3 ^ smallOmega (t.qss 0) *
              (3 ^ smallOmega (t.qss 1) * 3 ^ smallOmega (t.qss 2)) :=
              Nat.mul_le_mul (hcard_j 0) (Nat.mul_le_mul (hcard_j 1) (hcard_j 2))
        _ = 3 ^ smallOmega (v1ZeroQssProd t) := by
              rw [homega, pow_add, pow_add, mul_assoc]
    · intro Λ hΛ
      rcases Finset.mem_image.mp hΛ with ⟨⟨r0, r1, r2⟩, hr_mem, rfl⟩
      have hr0 := (Finset.mem_filter.mp (Finset.mem_product.mp hr_mem).1).2
      have hr12 := Finset.mem_product.mp (Finset.mem_product.mp hr_mem).2
      have hr1 := (Finset.mem_filter.mp hr12.1).2
      have hr2 := (Finset.mem_filter.mp hr12.2).2
      have hlat := congLattice_basis_props (hqss_pos 0) (hqss_pos 1) (hqss_pos 2)
        (hqss_cop 1 2 (by decide))
        (r0.val : ℤ) (r1.val : ℤ) (r2.val : ℤ) (by rw [Int.natAbs_natCast]; exact hr1.1)
      let lam : Fin 3 → ℤ := fun j =>
        if j = 0 then (r0.val : ℤ) else if j = 1 then (r1.val : ℤ) else (r2.val : ℤ)
      refine ⟨hlat.1, hlat.2, lam, rfl, ?_, ?_⟩
      · have hc0 : Nat.Coprime (lam 0).natAbs (t.qss 0) := by
          change Nat.Coprime (r0.val : ℤ).natAbs (t.qss 0)
          rw [Int.natAbs_natCast]; exact hr0.1
        have hc1 : Nat.Coprime (lam 1).natAbs (t.qss 1) := by
          change Nat.Coprime (r1.val : ℤ).natAbs (t.qss 1)
          rw [Int.natAbs_natCast]; exact hr1.1
        have hc2 : Nat.Coprime (lam 2).natAbs (t.qss 2) := by
          change Nat.Coprime (r2.val : ℤ).natAbs (t.qss 2)
          rw [Int.natAbs_natCast]; exact hr2.1
        intro j
        fin_cases j
        · exact hc0
        · exact hc1
        · exact hc2
      · intro j p hp hpdvd
        fin_cases j
        · simpa [lam] using hr0.2 p hp hpdvd
        · simpa [lam] using hr1.2 p hp hpdvd
        · simpa [lam] using hr2.2 p hp hpdvd
    · intro t' ht' hd hq
      obtain ⟨hprim, r, hr_cop, hr_cubic, hu_mem⟩ := extending_tuple_in_lattice ht' hd hq
      refine ⟨hprim, f (r 0, r 1, r 2), ?_, hu_mem⟩
      apply Finset.mem_image_of_mem
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_cop 0, hr_cubic 0⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_cop 1, hr_cubic 1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_cop 2, hr_cubic 2⟩⟩⟩
  · intro lam _ hlam_cubic y T hy_dual hy_ne hT hnorm
    obtain ⟨z, hz_ne, hy0_eq, hy1_eq, hy2_eq, hcong⟩ :=
      dual_vec_coords_and_cong lam y hy_dual hy_ne
    obtain ⟨hz_bound, hT_lt⟩ :=
      dual_vec_size_bounds hB ht y z T hz_ne hy0_eq hy1_eq hy2_eq hT hnorm
    have htwo_nz := dual_vec_two_nonzero hB hT ht lam z hz_ne hz_bound hcong
    refine ⟨z, hz_ne, hy0_eq, hy1_eq, hy2_eq, hz_bound, hT_lt, htwo_nz, fun j _ => ?_⟩
    exact dual_vec_cubic_div ht.valid lam z hlam_cubic hcong j

end Cl3SecondMoment
end
