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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.L3_2_exists
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma exists_squarefree_mul_sq (n : ℕ) (hn : 0 < n) :
    ∃ s1 s2 : ℕ, 1 ≤ s1 ∧ 1 ≤ s2 ∧ Squarefree s1 ∧ n = s1 * s2 ^ 2 := (by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hn, le_rfl, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨d, hd_dvd, hd_nu⟩
      have hd_ne_zero : d ≠ 0 := by
        rintro rfl
        simp at hd_dvd
        omega
      have hd_ne_one : d ≠ 1 := by
        rintro rfl
        exact hd_nu isUnit_one
      have hd_ge : 2 ≤ d := by omega
      rcases hd_dvd with ⟨m, hm⟩
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by
        have : 4 ≤ d * d := by nlinarith only [hd_ge]
        nlinarith only [hm, hm_pos, this]
      rcases ih m hm_lt hm_pos with ⟨s1, s2, hs1, hs2, hs1_sf, hm_eq⟩
      refine ⟨s1, s2 * d, hs1, Nat.mul_pos hs2 (show 0 < d by omega), hs1_sf, ?_⟩
      rw [hm, hm_eq]
      ring
  )

private lemma mul_dvd_of_squarefree_mul_sq_dvd_sq {s1 s2 m : ℕ}
    (hs1 : Squarefree s1) (hdvd : s1 * s2 ^ 2 ∣ m ^ 2) :
    s1 * s2 ∣ m := by
  by_cases hs2 : s2 = 0
  · subst hs2
    simp at hdvd ⊢
    exact hdvd
  have hs2_dvd_sq : s2 ^ 2 ∣ m ^ 2 := dvd_trans (dvd_mul_left _ _) hdvd
  have hs2_dvd : s2 ∣ m := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hs2_dvd_sq
  rcases hs2_dvd with ⟨m', rfl⟩
  have hs1_dvd_sq : s1 ∣ m' ^ 2 := by
    have h1 : s2 ^ 2 * s1 ∣ s2 ^ 2 * m' ^ 2 := by
      have hsq : (s2 * m') ^ 2 = s2 ^ 2 * m' ^ 2 := by ring
      rw [mul_comm (s2 ^ 2) s1, ← hsq]
      exact hdvd
    exact (Nat.mul_dvd_mul_iff_left (pow_pos (Nat.pos_of_ne_zero hs2) 2)).mp h1
  have hs1_dvd : s1 ∣ m' := by
    by_cases hm' : m' = 0
    · subst hm'; exact dvd_zero _
    have hs1_ne : s1 ≠ 0 := hs1.ne_zero
    rw [← Nat.factorization_le_iff_dvd hs1_ne hm']
    intro p
    by_cases h0 : s1.factorization p = 0
    · omega
    have hmem : p ∈ s1.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr h0
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem
    have hps1 : p ∣ s1 := Nat.dvd_of_mem_primeFactors hmem
    have hle1 : s1.factorization p ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ s1.factorization p := by omega
      have hp2 : p ^ 2 ∣ s1 := (hp.pow_dvd_iff_le_factorization hs1_ne).mpr hge2
      have hpp : p * p ∣ s1 := by rwa [sq] at hp2
      exact hp.ne_one (Nat.isUnit_iff.mp (hs1 p hpp))
    have hpm' : p ∣ m' := hp.dvd_of_dvd_pow (dvd_trans hps1 hs1_dvd_sq)
    have hge1 : 1 ≤ m'.factorization p :=
      (hp.pow_dvd_iff_le_factorization hm').mp (by simpa using hpm')
    omega
  rcases hs1_dvd with ⟨q, rfl⟩
  exact ⟨q, by ring⟩

private lemma y_lt_sq_of_three_mul_sq_le {D y : ℕ} {B : ℝ}
    (hB_pos : 0 < B)
    (hD_hi : (D : ℝ) < 2 * B ^ 4)
    (hy_sq : 3 * y ^ 2 ≤ D) :
    (y : ℝ) < B ^ 2 := by
  have hsq : 3 * (y : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hy_sq
  have hB4_pos : 0 < B ^ 4 := pow_pos hB_pos 4
  have hlt_sq : (y : ℝ) ^ 2 < (B ^ 2) ^ 2 := by
    have hring : (B ^ 2) ^ 2 = B ^ 4 := by ring
    linarith only [hsq, hD_hi, hB4_pos, hring]
  nlinarith only [hlt_sq, Nat.cast_nonneg (α := ℝ) y, sq_nonneg B]

private lemma abs_lt_two_mul_of_norm_eq {D y : ℕ} {w q : ℤ} {B : ℝ}
    (hB_pos : 0 < B)
    (hD_lo : B ^ 4 ≤ (D : ℝ))
    (hy_lt : (y : ℝ) < B ^ 2)
    (hnorm : w ^ 2 + (D : ℤ) * q ^ 2 = 4 * (y : ℤ) ^ 3) :
    |(q : ℝ)| < 2 * B := by
  have hnormR : (w : ℝ) ^ 2 + (D : ℝ) * (q : ℝ) ^ 2 = 4 * (y : ℝ) ^ 3 := by
    exact_mod_cast hnorm
  have hy_nonneg : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hy_cube : (y : ℝ) ^ 3 < (B ^ 2) ^ 3 := by
    have hsq : (y : ℝ) ^ 2 < (B ^ 2) ^ 2 := by nlinarith only [hy_lt, hy_nonneg]
    nlinarith only [hy_lt, hy_nonneg, hsq, sq_nonneg B]
  have hDq : B ^ 4 * (q : ℝ) ^ 2 ≤ (D : ℝ) * (q : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hD_lo (sq_nonneg _)
  have hq_sq : B ^ 4 * (q : ℝ) ^ 2 < B ^ 4 * (2 * B) ^ 2 := by
    have hring : 4 * (B ^ 2) ^ 3 = B ^ 4 * (2 * B) ^ 2 := by ring
    linarith only [hnormR, hy_cube, hDq, hring, sq_nonneg (w : ℝ)]
  have hq_sq' : (q : ℝ) ^ 2 < (2 * B) ^ 2 :=
    lt_of_mul_lt_mul_left hq_sq (pow_nonneg hB_pos.le 4)
  exact abs_lt.mpr ⟨by nlinarith only [hq_sq', hB_pos], by nlinarith only [hq_sq', hB_pos]⟩

private lemma datum_size_bounds {pair : Rank2Pair} (d : Rank2Datum pair) {B : ℝ}
    (hB_pos : 0 < B)
    (hD_lo : B ^ 4 ≤ (pair.D : ℝ))
    (hD_hi : (pair.D : ℝ) < 2 * B ^ 4)
    (hv1 : 1 ≤ d.v1) :
    (d.y2 : ℝ) < B ^ 2 ∧
    (d.y3 : ℝ) < B ^ 2 ∧
    (d.v1 : ℝ) < 2 * B ∧
    |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| < 8 * B ^ 3 := by
  have hy2_lt : (d.y2 : ℝ) < B ^ 2 := y_lt_sq_of_three_mul_sq_le hB_pos hD_hi d.hy2_sq
  have hy3_lt : (d.y3 : ℝ) < B ^ 2 := y_lt_sq_of_three_mul_sq_le hB_pos hD_hi d.hy3_sq
  have hy4_lt : (d.y4 : ℝ) < B ^ 2 := y_lt_sq_of_three_mul_sq_le hB_pos hD_hi d.hy4_sq
  have hnorms := (datum_syzygy_and_norms d).2.1
  have hv1_lt : (d.v1 : ℝ) < 2 * B := by
    have hu1R : (d.u1 : ℝ) ^ 2 + (pair.D : ℝ) * (d.v1 : ℝ) ^ 2 =
        4 * (d.y2 : ℝ) * (d.y3 : ℝ) * (d.y4 : ℝ) := by
      exact_mod_cast hnorms.1.1
    have hy23 : (d.y2 : ℝ) * (d.y3 : ℝ) < B ^ 2 * B ^ 2 :=
      mul_lt_mul'' hy2_lt hy3_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hy234 : (d.y2 : ℝ) * (d.y3 : ℝ) * (d.y4 : ℝ) < B ^ 2 * B ^ 2 * B ^ 2 :=
      mul_lt_mul'' hy23 hy4_lt
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hDv : B ^ 4 * (d.v1 : ℝ) ^ 2 ≤ (pair.D : ℝ) * (d.v1 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hD_lo (sq_nonneg _)
    have hv_sq : B ^ 4 * (d.v1 : ℝ) ^ 2 < B ^ 4 * (2 * B) ^ 2 := by
      have hring : 4 * (B ^ 2 * B ^ 2 * B ^ 2) = B ^ 4 * (2 * B) ^ 2 := by ring
      linarith only [hu1R, hy234, hDv, hring, sq_nonneg (d.u1 : ℝ)]
    have hv_sq' : (d.v1 : ℝ) ^ 2 < (2 * B) ^ 2 :=
      lt_of_mul_lt_mul_left hv_sq (pow_nonneg hB_pos.le 4)
    have hv_nonneg : (0 : ℝ) ≤ (d.v1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ d.v1)
    nlinarith only [hv_sq', hv_nonneg, hB_pos]
  have hq2_lt : |(d.q2 : ℝ)| < 2 * B :=
    abs_lt_two_mul_of_norm_eq hB_pos hD_lo hy2_lt hnorms.2.1.1
  have hq3_lt : |(d.q3 : ℝ)| < 2 * B :=
    abs_lt_two_mul_of_norm_eq hB_pos hD_lo hy3_lt hnorms.2.1.2.1
  have hq4_lt : |(d.q4 : ℝ)| < 2 * B :=
    abs_lt_two_mul_of_norm_eq hB_pos hD_lo hy4_lt hnorms.2.1.2.2
  have hq_prod_lt8 : |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| < 8 * B ^ 3 := by
    rw [abs_mul, abs_mul]
    have h12 : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| < (2 * B) * (2 * B) :=
      mul_lt_mul'' hq2_lt hq3_lt (abs_nonneg _) (abs_nonneg _)
    have h123 : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| < (2 * B) * (2 * B) * (2 * B) :=
      mul_lt_mul'' h12 hq4_lt (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hring : (2 * B) * (2 * B) * (2 * B) = 8 * B ^ 3 := by ring
    linarith only [h123, hring]
  exact ⟨hy2_lt, hy3_lt, hv1_lt, hq_prod_lt8⟩

private lemma s2_good_coprime_and_cong
    {g v1' s1 s2 k : ℕ} {n2' n3' q2 q3 q4 u1 : ℤ}
    (hs2_pos : 1 ≤ s2)
    (hgcd_v1'_s : Nat.gcd v1' (s1 * s2 ^ 2) = 1)
    (hq_prod_eq : q2 * q3 * q4 =
      (g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2))
    (hkey : (g : ℤ) * (s2 : ℤ) * u1 =
      (k : ℤ) ^ 3 * (s1 : ℤ) * (v1' : ℤ) * q4 * (n2' ^ 3 * q3 + n3' ^ 3 * q2)) :
    ∃ s2_bad s2_good : ℕ,
      s2_bad =
        (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
          p ^ (s2.factorization p)) ∧
      s2 = s2_bad * s2_good ∧
      Nat.gcd s2_good (g * k * s1 * v1' * (q2 * q3 * q4).natAbs) = 1 ∧
      n2' ^ 3 * q3 + n3' ^ 3 * q2 ≡ 0 [ZMOD (s2_good : ℤ)] := by
  let s2_bad : ℕ :=
    ∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1), p ^ (s2.factorization p)
  let s2_good : ℕ :=
    ∏ p ∈ s2.primeFactors.filter (fun p => ¬ p ∣ g * k * s1), p ^ (s2.factorization p)
  have hs2_prod : ∏ p ∈ s2.primeFactors, p ^ (s2.factorization p) = s2 := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hs2_split : s2 = s2_bad * s2_good := by
    dsimp only [s2_bad, s2_good]
    rw [Finset.prod_filter_mul_prod_filter_not, hs2_prod]
  have hp_of_dvd_good : ∀ p : ℕ, Nat.Prime p → p ∣ s2_good → p ∣ s2 ∧ ¬ p ∣ g * k * s1 := by
    intro p hp hpd
    dsimp only [s2_good] at hpd
    rw [hp.prime.dvd_finsetProd_iff] at hpd
    rcases hpd with ⟨q, hq_mem, hpq_pow⟩
    rw [Finset.mem_filter] at hq_mem
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hpq_pow
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    subst hpeq
    exact ⟨Nat.dvd_of_mem_primeFactors hq_mem.1, hq_mem.2⟩
  have hgcd_good :
      Nat.gcd s2_good (g * k * s1 * v1' * (q2 * q3 * q4).natAbs) = 1 := by
    by_contra hne1
    let p := (Nat.gcd s2_good (g * k * s1 * v1' * (q2 * q3 * q4).natAbs)).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hpd : p ∣ Nat.gcd s2_good (g * k * s1 * v1' * (q2 * q3 * q4).natAbs) :=
      Nat.minFac_dvd _
    have hp_good : p ∣ s2_good := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hp_rhs : p ∣ g * k * s1 * v1' * (q2 * q3 * q4).natAbs :=
      dvd_trans hpd (Nat.gcd_dvd_right _ _)
    obtain ⟨hp_s2, hp_not_gks1⟩ := hp_of_dvd_good p hp hp_good
    have hp_not_g : ¬ p ∣ g := fun h => hp_not_gks1 (dvd_trans h ⟨k * s1, by ring⟩)
    have hp_not_v1' : ¬ p ∣ v1' := by
      intro h
      have hp_s1s2 : p ∣ s1 * s2 ^ 2 := dvd_trans hp_s2 ⟨s1 * s2, by ring⟩
      have hp1 : p ∣ 1 := hgcd_v1'_s ▸ Nat.dvd_gcd h hp_s1s2
      exact hp.not_dvd_one hp1
    have hp_not_pref : ¬ p ∣ g * k * s1 * v1' := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact hp_not_gks1 h1
      · exact hp_not_v1' h2
    have hp_q : p ∣ (q2 * q3 * q4).natAbs :=
      (hp.dvd_mul.mp hp_rhs).resolve_left hp_not_pref
    have hp_qZ : (p : ℤ) ∣ q2 * q3 * q4 := Int.natCast_dvd.mpr hp_q
    have hp_gsZ : (p : ℤ) ∣ (g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2 := by
      have hp_s2Z : (p : ℤ) ∣ (s2 : ℤ) := Int.natCast_dvd_natCast.mpr hp_s2
      exact dvd_trans hp_s2Z ⟨(g : ℤ) * (s1 : ℤ) * (s2 : ℤ), by ring⟩
    have hp_gvZ : (p : ℤ) ∣ ((g ^ 3 * v1' ^ 3 : ℕ) : ℤ) := by
      have heq : ((g ^ 3 * v1' ^ 3 : ℕ) : ℤ) =
          q2 * q3 * q4 + (g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2 := by
        rw [hq_prod_eq]; push_cast; ring
      rw [heq]
      exact dvd_add hp_qZ hp_gsZ
    have hp_gv : p ∣ g ^ 3 * v1' ^ 3 := Int.natCast_dvd_natCast.mp hp_gvZ
    rcases hp.dvd_mul.mp hp_gv with hpg | hpv
    · exact hp_not_g (hp.dvd_of_dvd_pow hpg)
    · exact hp_not_v1' (hp.dvd_of_dvd_pow hpv)
  have hcong : n2' ^ 3 * q3 + n3' ^ 3 * q2 ≡ 0 [ZMOD (s2_good : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd]
    have hcop_all : Nat.Coprime s2_good (g * k * s1 * v1' * (q2 * q3 * q4).natAbs) :=
      hgcd_good
    have hcop_k : Nat.Coprime s2_good k :=
      hcop_all.coprime_dvd_right ⟨g * s1 * v1' * (q2 * q3 * q4).natAbs, by ring⟩
    have hcop_s1 : Nat.Coprime s2_good s1 :=
      hcop_all.coprime_dvd_right ⟨g * k * v1' * (q2 * q3 * q4).natAbs, by ring⟩
    have hcop_v1' : Nat.Coprime s2_good v1' :=
      hcop_all.coprime_dvd_right ⟨g * k * s1 * (q2 * q3 * q4).natAbs, by ring⟩
    have hcop_q4 : Nat.Coprime s2_good q4.natAbs := by
      apply hcop_all.coprime_dvd_right
      refine ⟨g * k * s1 * v1' * q2.natAbs * q3.natAbs, ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_mul]
      ring
    have hcop_coeff : Nat.Coprime s2_good (k ^ 3 * s1 * v1' * q4.natAbs) :=
      (((hcop_k.pow_right 3).mul_right hcop_s1).mul_right hcop_v1').mul_right hcop_q4
    have hdvd_Z : (s2_good : ℤ) ∣
        ((k : ℤ) ^ 3 * (s1 : ℤ) * (v1' : ℤ) * q4) * (n2' ^ 3 * q3 + n3' ^ 3 * q2) := by
      rw [← hkey]
      have hs2_dvd : s2_good ∣ s2 := ⟨s2_bad, by rw [hs2_split, mul_comm]⟩
      have hs2_dvdZ : (s2_good : ℤ) ∣ (s2 : ℤ) := Int.natCast_dvd_natCast.mpr hs2_dvd
      exact dvd_trans hs2_dvdZ ⟨(g : ℤ) * u1, by ring⟩
    have hdvd_N : s2_good ∣
        (k ^ 3 * s1 * v1' * q4.natAbs) * (n2' ^ 3 * q3 + n3' ^ 3 * q2).natAbs := by
      have h := Int.natCast_dvd.mp hdvd_Z
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at h
      exact h
    exact hcop_coeff.dvd_of_dvd_mul_left hdvd_N
  exact ⟨s2_bad, s2_good, rfl, hs2_split, hgcd_good, hcong⟩

theorem n_zero_reduction {pair : Rank2Pair} (d : Rank2Datum pair) {B : ℝ}
    (hB : 2 ≤ B)
    (hD_lo : B ^ 4 ≤ (pair.D : ℝ))
    (hD_hi : (pair.D : ℝ) < 2 * B ^ 4)
    (hv1 : 1 ≤ d.v1)
    (hM1 : d.M1 ≠ 0)
    (hn4 : d.n4 = 0) :
    d.n2 * d.n3 ≠ 0 ∧
    d.M1 < 0 ∧
    ∃ (g v1' s1 s2 k : ℕ) (n2' n3' : ℤ),
      1 ≤ g ∧ 1 ≤ v1' ∧ 1 ≤ s1 ∧ 1 ≤ s2 ∧ 1 ≤ k ∧
      Squarefree s1 ∧
      Nat.gcd v1' (s1 * s2 ^ 2) = 1 ∧
      IsPrimVec (![n2', n3'] : Fin 2 → ℤ) ∧
      n2' * n3' ≠ 0 ∧
      (d.v1 = (g : ℤ) * (v1' : ℤ) ∧
        (d.v1 : ℝ) < 2 * B ∧
        d.M1 = -((g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2) ∧
        1 ≤ g * s1 * s2 ^ 2 ∧
        (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 < 16 * B ^ 3 ∧
        d.q2 * d.q3 * d.q4 =
          (g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2) ∧
        d.q2 * d.q3 * d.q4 ≠ 0 ∧
        |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| < 24 * B ^ 3) ∧
      (d.n2 = (s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n2' ∧
        d.n3 = (s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n3' ∧
        (v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' ^ 2 = (d.y2 : ℤ) ∧
        (d.y2 : ℝ) < B ^ 2 ∧
        (v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n3' ^ 2 = (d.y3 : ℤ) ∧
        (d.y3 : ℝ) < B ^ 2) ∧
      (∃ s2_bad s2_good : ℕ,
        s2_bad =
          (∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1),
            p ^ (s2.factorization p)) ∧
        s2 = s2_bad * s2_good ∧
        Nat.gcd s2_good (g * k * s1 * v1' * (d.q2 * d.q3 * d.q4).natAbs) = 1 ∧
        n2' ^ 3 * d.q3 + n3' ^ 3 * d.q2 ≡ 0 [ZMOD (s2_good : ℤ)]) := by
  have h012 := datum_norm_and_quad_eq d 0 1 2 (by decide) (by decide) (by decide)
  simp only [Rank2Datum.yF_zero, Rank2Datum.yF_one, Rank2Datum.yF_two,
    Rank2Datum.qF_zero, Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two] at h012
  have h102 := (datum_norm_and_quad_eq d 1 0 2 (by decide) (by decide) (by decide)).2
  simp only [Rank2Datum.yF_one, Rank2Datum.qF_one,
    Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two] at h102
  have h201 := (datum_norm_and_quad_eq d 2 0 1 (by decide) (by decide) (by decide)).2
  simp only [Rank2Datum.yF_two, Rank2Datum.qF_two,
    Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two] at h201
  have hnorm2 : d.n2 ^ 2 * (d.y2 : ℤ) + d.n2 * d.q2 * d.u1 +
      d.q2 ^ 2 * (d.y3 : ℤ) * (d.y4 : ℤ) = d.v1 ^ 2 * (d.y2 : ℤ) ^ 2 := h012.1
  have hquad2 : -d.v1 * d.n2 ^ 2 = (d.y2 : ℤ) * d.M1 := by
    have h := h012.2; rw [hn4] at h; linarith only [h]
  have hquad3 : -d.v1 * d.n3 ^ 2 = (d.y3 : ℤ) * d.M1 := by
    rw [hn4] at h102; linarith only [h102]
  have hquad4 : d.q4 * d.n2 * d.n3 = (d.y4 : ℤ) * d.M1 := by
    rw [hn4] at h201; linarith only [h201]
  have hy2_pos : (0 : ℤ) < (d.y2 : ℤ) := by exact_mod_cast (lt_trans Nat.one_pos d.hy2_gt)
  have hy3_pos : (0 : ℤ) < (d.y3 : ℤ) := by exact_mod_cast (lt_trans Nat.one_pos d.hy3_gt)
  have hn2_ne : d.n2 ≠ 0 := by
    intro h0
    rw [h0] at hquad2
    have : (d.y2 : ℤ) * d.M1 = 0 := by linarith only [hquad2]
    exact (mul_eq_zero.mp this).elim hy2_pos.ne' hM1
  have hn3_ne : d.n3 ≠ 0 := by
    intro h0
    rw [h0] at hquad3
    have : (d.y3 : ℤ) * d.M1 = 0 := by linarith only [hquad3]
    exact (mul_eq_zero.mp this).elim hy3_pos.ne' hM1
  have hn23_ne : d.n2 * d.n3 ≠ 0 := mul_ne_zero hn2_ne hn3_ne
  have hM1_neg : d.M1 < 0 := by
    have hpos : 0 < d.v1 * d.n2 ^ 2 := mul_pos (by omega) (sq_pos_of_ne_zero hn2_ne)
    have hneg : (d.y2 : ℤ) * d.M1 < 0 := by linarith only [hquad2, hpos]
    by_contra hge
    push Not at hge
    linarith only [hneg, mul_nonneg hy2_pos.le hge]
  refine ⟨hn23_ne, hM1_neg, ?_⟩
  obtain ⟨v1N, hv1N_def⟩ : ∃ v1N : ℕ, v1N = d.v1.natAbs := ⟨d.v1.natAbs, rfl⟩
  obtain ⟨M1N, hM1N_def⟩ : ∃ M1N : ℕ, M1N = d.M1.natAbs := ⟨d.M1.natAbs, rfl⟩
  have hv1N_cast : (v1N : ℤ) = d.v1 := by rw [hv1N_def]; omega
  have hM1N_cast : (M1N : ℤ) = -d.M1 := by rw [hM1N_def]; omega
  have hv1N_pos : 1 ≤ v1N := by omega
  have hM1N_pos : 1 ≤ M1N := by omega
  obtain ⟨g, hg_def⟩ : ∃ g : ℕ, g = Nat.gcd v1N M1N := ⟨Nat.gcd v1N M1N, rfl⟩
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h => by
    rw [hg_def] at h
    have := Nat.gcd_eq_zero_iff.mp h
    omega)
  obtain ⟨v1', hv1'_def⟩ : ∃ v1' : ℕ, v1' = v1N / g := ⟨v1N / g, rfl⟩
  obtain ⟨M1', hM1'_def⟩ : ∃ M1' : ℕ, M1' = M1N / g := ⟨M1N / g, rfl⟩
  have hv1N_eq : v1N = g * v1' := by
    rw [hv1'_def, hg_def]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left v1N M1N)).symm
  have hM1N_eq : M1N = g * M1' := by
    rw [hM1'_def, hg_def]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v1N M1N)).symm
  have hv1'_pos : 1 ≤ v1' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hv1N_eq; omega)
  have hM1'_pos : 1 ≤ M1' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hM1N_eq; omega)
  have hgcd_v1'_M1' : Nat.gcd v1' M1' = 1 := by
    have hmul : g * Nat.gcd v1' M1' = g * 1 := by
      rw [mul_one, ← Nat.gcd_mul_left, ← hv1N_eq, ← hM1N_eq, ← hg_def]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  rcases exists_squarefree_mul_sq M1' hM1'_pos with ⟨s1, s2, hs1_pos, hs2_pos, hs1_sf, hM1'_eq⟩
  have hgcd_v1'_s : Nat.gcd v1' (s1 * s2 ^ 2) = 1 := by rwa [← hM1'_eq]
  have hn2_eq_nat : v1N * d.n2.natAbs ^ 2 = d.y2 * M1N := by
    have hZ : (v1N : ℤ) * (d.n2.natAbs : ℤ) ^ 2 = (d.y2 : ℤ) * (M1N : ℤ) := by
      rw [Int.natAbs_sq, hv1N_cast, hM1N_cast]
      linarith only [hquad2]
    exact_mod_cast hZ
  have hn3_eq_nat : v1N * d.n3.natAbs ^ 2 = d.y3 * M1N := by
    have hZ : (v1N : ℤ) * (d.n3.natAbs : ℤ) ^ 2 = (d.y3 : ℤ) * (M1N : ℤ) := by
      rw [Int.natAbs_sq, hv1N_cast, hM1N_cast]
      linarith only [hquad3]
    exact_mod_cast hZ
  have hn2_eq_nat' : v1' * d.n2.natAbs ^ 2 = d.y2 * M1' := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (v1' * d.n2.natAbs ^ 2)
        = (g * v1') * d.n2.natAbs ^ 2 := by ring
      _ = v1N * d.n2.natAbs ^ 2 := by rw [← hv1N_eq]
      _ = d.y2 * M1N := hn2_eq_nat
      _ = d.y2 * (g * M1') := by rw [hM1N_eq]
      _ = g * (d.y2 * M1') := by ring
  have hn3_eq_nat' : v1' * d.n3.natAbs ^ 2 = d.y3 * M1' := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (v1' * d.n3.natAbs ^ 2)
        = (g * v1') * d.n3.natAbs ^ 2 := by ring
      _ = v1N * d.n3.natAbs ^ 2 := by rw [← hv1N_eq]
      _ = d.y3 * M1N := hn3_eq_nat
      _ = d.y3 * (g * M1') := by rw [hM1N_eq]
      _ = g * (d.y3 * M1') := by ring
  have hcop_M1'_v1' : Nat.Coprime M1' v1' := by
    rw [Nat.Coprime, Nat.gcd_comm, hgcd_v1'_M1']
  have hs12_dvd_n2 : s1 * s2 ∣ d.n2.natAbs := by
    have hd1 : M1' ∣ v1' * d.n2.natAbs ^ 2 := ⟨d.y2, hn2_eq_nat'.trans (mul_comm _ _)⟩
    have hd2 : M1' ∣ d.n2.natAbs ^ 2 := hcop_M1'_v1'.dvd_of_dvd_mul_left hd1
    rw [hM1'_eq] at hd2
    exact mul_dvd_of_squarefree_mul_sq_dvd_sq hs1_sf hd2
  have hs12_dvd_n3 : s1 * s2 ∣ d.n3.natAbs := by
    have hd1 : M1' ∣ v1' * d.n3.natAbs ^ 2 := ⟨d.y3, hn3_eq_nat'.trans (mul_comm _ _)⟩
    have hd2 : M1' ∣ d.n3.natAbs ^ 2 := hcop_M1'_v1'.dvd_of_dvd_mul_left hd1
    rw [hM1'_eq] at hd2
    exact mul_dvd_of_squarefree_mul_sq_dvd_sq hs1_sf hd2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = Nat.gcd d.n2.natAbs d.n3.natAbs :=
    ⟨Nat.gcd d.n2.natAbs d.n3.natAbs, rfl⟩
  have hG_pos : 1 ≤ G := Nat.pos_of_ne_zero (fun h => by
    rw [hG_def] at h
    exact hn2_ne (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1))
  have hs12_dvd_G : s1 * s2 ∣ G := by
    rw [hG_def]; exact Nat.dvd_gcd hs12_dvd_n2 hs12_dvd_n3
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = G / (s1 * s2) := ⟨G / (s1 * s2), rfl⟩
  have hG_eq : G = s1 * s2 * k := by
    rw [hk_def]; exact (Nat.mul_div_cancel' hs12_dvd_G).symm
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hG_eq; omega)
  have hG_dvd_n2 : (G : ℤ) ∣ d.n2 := by
    rw [hG_def]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hG_dvd_n3 : (G : ℤ) ∣ d.n3 := by
    rw [hG_def]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  rcases hG_dvd_n2 with ⟨n2', hn2_G⟩
  rcases hG_dvd_n3 with ⟨n3', hn3_G⟩
  have hn2_eq : d.n2 = (s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n2' := by
    rw [hn2_G, hG_eq]; push_cast; ring
  have hn3_eq : d.n3 = (s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n3' := by
    rw [hn3_G, hG_eq]; push_cast; ring
  have hn2'_ne : n2' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hn2_eq; exact hn2_ne hn2_eq
  have hn3'_ne : n3' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hn3_eq; exact hn3_ne hn3_eq
  have hn23'_ne : n2' * n3' ≠ 0 := mul_ne_zero hn2'_ne hn3'_ne
  have hgcd_n' : Nat.gcd n2'.natAbs n3'.natAbs = 1 := by
    have ha2 : d.n2.natAbs = G * n2'.natAbs := by
      rw [hn2_G, Int.natAbs_mul, Int.natAbs_natCast]
    have ha3 : d.n3.natAbs = G * n3'.natAbs := by
      rw [hn3_G, Int.natAbs_mul, Int.natAbs_natCast]
    have hmul : G * Nat.gcd n2'.natAbs n3'.natAbs = G * 1 := by
      rw [mul_one, ← Nat.gcd_mul_left, ← ha2, ← ha3, ← hG_def]
    exact Nat.eq_of_mul_eq_mul_left hG_pos hmul
  have hprim : IsPrimVec (![n2', n3'] : Fin 2 → ℤ) := by
    unfold IsPrimVec
    have hd0 : Finset.gcd Finset.univ (fun i : Fin 2 => (![n2', n3'] i).natAbs) ∣ n2'.natAbs :=
      Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2))
    have hd1 : Finset.gcd Finset.univ (fun i : Fin 2 => (![n2', n3'] i).natAbs) ∣ n3'.natAbs :=
      Finset.gcd_dvd (Finset.mem_univ (1 : Fin 2))
    have hd : Finset.gcd Finset.univ (fun i : Fin 2 => (![n2', n3'] i).natAbs) ∣
        Nat.gcd n2'.natAbs n3'.natAbs := Nat.dvd_gcd hd0 hd1
    rw [hgcd_n'] at hd
    exact Nat.dvd_one.mp hd
  have hv1_eq : d.v1 = (g : ℤ) * (v1' : ℤ) := by
    rw [← hv1N_cast, hv1N_eq]; push_cast; ring
  have hM1_eq : d.M1 = -((g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2) := by
    have hcast : (M1N : ℤ) = (g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2 := by
      rw [hM1N_eq, hM1'_eq]; push_cast; ring
    linarith only [hcast, hM1N_cast]
  have hgs_pos : 1 ≤ g * s1 * s2 ^ 2 :=
    Nat.mul_pos (Nat.mul_pos hg_pos hs1_pos) (Nat.pow_pos hs2_pos)
  have hq_prod_eq : d.q2 * d.q3 * d.q4 =
      (g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2) := by
    have hM1_def : d.M1 = d.q2 * d.q3 * d.q4 - d.v1 ^ 3 := rfl
    rw [hv1_eq, hM1_eq] at hM1_def
    linear_combination -hM1_def
  have hq2_ne : d.q2 ≠ 0 := (datum_q_ne_zero_and_gcd d 0).1
  have hq3_ne : d.q3 ≠ 0 := (datum_q_ne_zero_and_gcd d 1).1
  have hq4_ne : d.q4 ≠ 0 := (datum_q_ne_zero_and_gcd d 2).1
  have hq_prod_ne : d.q2 * d.q3 * d.q4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq2_ne hq3_ne) hq4_ne
  have hgs_neZ : (g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2 ≠ 0 := by
    exact_mod_cast (by omega : g * s1 * s2 ^ 2 ≠ 0)
  have hy2_eq : (v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' ^ 2 = (d.y2 : ℤ) := by
    apply mul_left_cancel₀ hgs_neZ
    have h1 := hquad2
    rw [hv1_eq, hn2_eq, hM1_eq] at h1
    linear_combination -h1
  have hy3_eq : (v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n3' ^ 2 = (d.y3 : ℤ) := by
    apply mul_left_cancel₀ hgs_neZ
    have h1 := hquad3
    rw [hv1_eq, hn3_eq, hM1_eq] at h1
    linear_combination -h1
  have hgy4_eq : (g : ℤ) * (d.y4 : ℤ) = -d.q4 * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' * n3' := by
    have hs12_neZ : (s1 : ℤ) * (s2 : ℤ) ^ 2 ≠ 0 := by
      have : 1 ≤ s1 * s2 ^ 2 := Nat.mul_pos hs1_pos (Nat.pow_pos hs2_pos)
      exact_mod_cast (by omega : s1 * s2 ^ 2 ≠ 0)
    apply mul_left_cancel₀ hs12_neZ
    have h1 := hquad4
    rw [hn2_eq, hn3_eq, hM1_eq] at h1
    linear_combination h1
  have hB_pos : (0 : ℝ) < B := by linarith only [hB]
  obtain ⟨hy2_lt, hy3_lt, hv1_lt, hq_prod_lt8⟩ :=
    datum_size_bounds d hB_pos hD_lo hD_hi hv1
  have hq_prod_lt24 : |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| < 24 * B ^ 3 := by
    linarith only [hq_prod_lt8, pow_pos hB_pos 3]
  have hgs_lt : (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 < 16 * B ^ 3 := by
    have hcast : (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 =
        (d.v1 : ℝ) ^ 3 - (d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) := by
      have hZ : (g : ℤ) * (s1 : ℤ) * (s2 : ℤ) ^ 2 = d.v1 ^ 3 - d.q2 * d.q3 * d.q4 := by
        have hM1_def : d.M1 = d.q2 * d.q3 * d.q4 - d.v1 ^ 3 := rfl
        linarith only [hM1_def, hM1_eq]
      exact_mod_cast hZ
    have hv_nonneg : (0 : ℝ) ≤ (d.v1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ d.v1)
    have hv_cube : (d.v1 : ℝ) ^ 3 < 8 * B ^ 3 := by
      have hsq : (d.v1 : ℝ) ^ 2 < (2 * B) ^ 2 := by nlinarith only [hv1_lt, hv_nonneg]
      have hc : (d.v1 : ℝ) ^ 3 < (2 * B) ^ 3 := by nlinarith only [hv1_lt, hv_nonneg, hsq, hB_pos]
      have hring : (2 * B) ^ 3 = 8 * B ^ 3 := by ring
      linarith only [hc, hring]
    have hneg_q : -(8 * B ^ 3) < (d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) :=
      (abs_lt.mp hq_prod_lt8).1
    linarith only [hcast, hv_cube, hneg_q]
  have hkey : (g : ℤ) * (s2 : ℤ) * d.u1 =
      (k : ℤ) ^ 3 * (s1 : ℤ) * (v1' : ℤ) * d.q4 * (n2' ^ 3 * d.q3 + n3' ^ 3 * d.q2) := by
    have hfac_ne : (s1 : ℤ) * (k : ℤ) * n2' * d.q2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hn2'_ne) hq2_ne
      · exact_mod_cast (by omega : s1 ≠ 0)
      · exact_mod_cast (by omega : k ≠ 0)
    apply mul_left_cancel₀ hfac_ne
    have hg_norm : (g : ℤ) * d.n2 * d.q2 * d.u1 =
        (g : ℤ) * d.v1 ^ 2 * (d.y2 : ℤ) ^ 2 - (g : ℤ) * d.n2 ^ 2 * (d.y2 : ℤ) -
          d.q2 ^ 2 * (d.y3 : ℤ) * ((g : ℤ) * (d.y4 : ℤ)) := by
      linear_combination (g : ℤ) * hnorm2
    calc (s1 : ℤ) * (k : ℤ) * n2' * d.q2 * ((g : ℤ) * (s2 : ℤ) * d.u1)
        = (g : ℤ) * ((s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n2') * d.q2 * d.u1 := by ring
      _ = (g : ℤ) * d.n2 * d.q2 * d.u1 := by rw [← hn2_eq]
      _ = (g : ℤ) * d.v1 ^ 2 * (d.y2 : ℤ) ^ 2 - (g : ℤ) * d.n2 ^ 2 * (d.y2 : ℤ) -
            d.q2 ^ 2 * (d.y3 : ℤ) * ((g : ℤ) * (d.y4 : ℤ)) := hg_norm
      _ = (g : ℤ) * ((g : ℤ) * (v1' : ℤ)) ^ 2 *
            ((v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' ^ 2) ^ 2 -
          (g : ℤ) * ((s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n2') ^ 2 *
            ((v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' ^ 2) -
          d.q2 ^ 2 * ((v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n3' ^ 2) *
            (-d.q4 * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' * n3') := by
          rw [hv1_eq, hn2_eq, ← hy2_eq, ← hy3_eq, hgy4_eq]
      _ = (s1 : ℤ) ^ 2 * (k : ℤ) ^ 4 * (v1' : ℤ) * n2' ^ 4 *
            ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2)) +
          d.q2 ^ 2 * d.q4 * (s1 : ℤ) ^ 2 * (k : ℤ) ^ 4 * (v1' : ℤ) * n2' * n3' ^ 3 := by ring
      _ = (s1 : ℤ) ^ 2 * (k : ℤ) ^ 4 * (v1' : ℤ) * n2' ^ 4 * (d.q2 * d.q3 * d.q4) +
          d.q2 ^ 2 * d.q4 * (s1 : ℤ) ^ 2 * (k : ℤ) ^ 4 * (v1' : ℤ) * n2' * n3' ^ 3 := by
          rw [← hq_prod_eq]
      _ = (s1 : ℤ) * (k : ℤ) * n2' * d.q2 *
            ((k : ℤ) ^ 3 * (s1 : ℤ) * (v1' : ℤ) * d.q4 * (n2' ^ 3 * d.q3 + n3' ^ 3 * d.q2)) := by
          ring
  have hpart3 := s2_good_coprime_and_cong hs2_pos hgcd_v1'_s hq_prod_eq hkey
  exact ⟨g, v1', s1, s2, k, n2', n3',
    hg_pos, hv1'_pos, hs1_pos, hs2_pos, hk_pos,
    hs1_sf, hgcd_v1'_s, hprim, hn23'_ne,
    ⟨hv1_eq, hv1_lt, hM1_eq, hgs_pos, hgs_lt, hq_prod_eq, hq_prod_ne, hq_prod_lt24⟩,
    ⟨hn2_eq, hn3_eq, hy2_eq, hy2_lt, hy3_eq, hy3_lt⟩,
    hpart3⟩

end Cl3SecondMoment
end
