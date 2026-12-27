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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_datum_s3
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.L3_5
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma localTypeAt_bF_eq {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) (i : Fin 3) :
    (d.localTypeAt p).bF i = truncValNat p (d.localTypeAt p).e (d.qF i) := by
  fin_cases i <;> rfl

private lemma localTypeAt_fF_eq {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) (i : Fin 3) :
    (d.localTypeAt p).fF i = truncValNat p (d.localTypeAt p).e (d.nF i) := by
  fin_cases i <;> rfl

private lemma exists_pow_mul_of_le_factorization {p k : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : x ≠ 0) (hk : k ≤ x.natAbs.factorization p) :
    ∃ X : ℤ, x = (p : ℤ) ^ k * X := by
  have hdvd_nat : p ^ k ∣ x.natAbs :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mpr hk
  have hdvd : (p : ℤ) ^ k ∣ x := by
    have h : ((p ^ k : ℕ) : ℤ) ∣ x := Int.natCast_dvd.mpr hdvd_nat
    simpa [Nat.cast_pow] using h
  exact hdvd

private lemma exists_pow_mul_and_not_dvd_of_factorization_eq {p k : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : x ≠ 0) (hk : x.natAbs.factorization p = k) :
    ∃ X : ℤ, x = (p : ℤ) ^ k * X ∧ ¬ (p : ℤ) ∣ X := by
  rcases exists_pow_mul_of_le_factorization hp hx hk.ge with ⟨X, hX⟩
  refine ⟨X, hX, fun hdvd => ?_⟩
  rcases hdvd with ⟨Y, rfl⟩
  have hdvd' : (p : ℤ) ^ (k + 1) ∣ x := ⟨Y, by rw [hX]; ring⟩
  have hdvd_nat : p ^ (k + 1) ∣ x.natAbs := by
    have h : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x := by simpa [Nat.cast_pow] using hdvd'
    exact Int.natCast_dvd.mp h
  have hle : k + 1 ≤ x.natAbs.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mp hdvd_nat
  omega

private lemma contra_of_dvd_y_and_three_le_fac_q {pair : Rank2Pair} (d : Rank2Datum pair)
    (i : Fin 3) {p : ℕ} (hp : p.Prime) (hy : p ∣ d.yF i)
    (hq : 3 ≤ (d.qF i).natAbs.factorization p) : False := by
  have h := (datum_q_ne_zero_and_gcd d i).2.2.2.2.2.2 p hp hy
  by_cases hD : p ∣ pair.D
  · have h1 := (h.2 hD).2
    omega
  · have h0 := h.1 hD
    omega

theorem no_local_type_6_2 {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} (hp : p ∈ d.badPrimes) (hodd : Odd p)
    (he : (d.localTypeAt p).e = 6) (ha : (d.localTypeAt p).a = 2)
    (hextra : (d.localTypeAt p).extra = 0)
    (j : Fin 3) (hfj : (d.localTypeAt p).fF j = 1) (hbj : (d.localTypeAt p).bF j = 0)
    (hk : ∀ k : Fin 3, k ≠ j →
      (d.localTypeAt p).fF k = 2 ∧ (d.localTypeAt p).bF k ∈ ({3, 4, 5, 6} : Finset ℕ)) :
    False := by
  have _ := hodd
  have _ := hextra
  have hp_prime : p.Prime :=
    d.badPrimeSpec.prime_of_mem_primes (by rwa [d.badPrimeSpec_primes])
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  have hσ0 : σ 0 = j := Equiv.swap_apply_left 0 j
  have hσ1 : σ 1 ≠ j := by
    intro h
    have : (1 : Fin 3) = 0 := σ.injective (h.trans hσ0.symm)
    exact absurd this (by decide)
  have hσ2 : σ 2 ≠ j := by
    intro h
    have : (2 : Fin 3) = 0 := σ.injective (h.trans hσ0.symm)
    exact absurd this (by decide)
  rcases datum_permute_s3 d σ with
    ⟨d', _, _, hv1_eq, hM1_eq, _, _, hqF_eq, _, hnF_eq, hnondeg_iff, _, _, _⟩
  have hd' : d'.IsNondeg := hnondeg_iff.mpr hd
  have hv1_ne : d'.v1 ≠ 0 := by have := hd'.1; omega
  have hM1_ne : d'.M1 ≠ 0 := hd'.2.1
  have hn2_ne : d'.n2 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd'.2.2).1).1
  have hn3_ne : d'.n3 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd'.2.2).1).2
  have hn4_ne : d'.n4 ≠ 0 := (mul_ne_zero_iff.mp hd'.2.2).2
  have hq2_ne : d'.q2 ≠ 0 := (datum_q_ne_zero_and_gcd d' 0).1
  have hq3_ne : d'.q3 ≠ 0 := (datum_q_ne_zero_and_gcd d' 1).1
  have hq4_ne : d'.q4 ≠ 0 := (datum_q_ne_zero_and_gcd d' 2).1
  have hfac_M1 : d'.M1.natAbs.factorization p = 6 := by
    rw [hM1_eq]
    exact he
  have hfac_v1 : d'.v1.natAbs.factorization p = 2 := by
    have htr : truncValNat p 6 d'.v1 = 2 := by
      rw [hv1_eq, ← he]
      exact ha
    rw [truncValNat_of_ne_zero hv1_ne] at htr
    omega
  have hfac_q2 : d'.q2.natAbs.factorization p = 0 := by
    have htr : truncValNat p 6 d'.q2 = 0 := by
      change truncValNat p 6 (d'.qF 0) = 0
      rw [hqF_eq 0, hσ0, ← he, ← localTypeAt_bF_eq]
      exact hbj
    rw [truncValNat_of_ne_zero hq2_ne] at htr
    omega
  have hfac_q3 : 3 ≤ d'.q3.natAbs.factorization p := by
    have hmem := (hk (σ 1) hσ1).2
    have hge : 3 ≤ (d.localTypeAt p).bF (σ 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    rw [localTypeAt_bF_eq, he, ← hqF_eq 1] at hge
    change 3 ≤ truncValNat p 6 d'.q3 at hge
    rw [truncValNat_of_ne_zero hq3_ne] at hge
    omega
  have hfac_q4 : 3 ≤ d'.q4.natAbs.factorization p := by
    have hmem := (hk (σ 2) hσ2).2
    have hge : 3 ≤ (d.localTypeAt p).bF (σ 2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    rw [localTypeAt_bF_eq, he, ← hqF_eq 2] at hge
    change 3 ≤ truncValNat p 6 d'.q4 at hge
    rw [truncValNat_of_ne_zero hq4_ne] at hge
    omega
  have hfac_n2 : d'.n2.natAbs.factorization p = 1 := by
    have htr : truncValNat p 6 d'.n2 = 1 := by
      change truncValNat p 6 (d'.nF 0) = 1
      rw [hnF_eq 0, hσ0, ← he, ← localTypeAt_fF_eq]
      exact hfj
    rw [truncValNat_of_ne_zero hn2_ne] at htr
    omega
  have hfac_n3 : d'.n3.natAbs.factorization p = 2 := by
    have htr : truncValNat p 6 d'.n3 = 2 := by
      change truncValNat p 6 (d'.nF 1) = 2
      rw [hnF_eq 1, ← he, ← localTypeAt_fF_eq]
      exact (hk (σ 1) hσ1).1
    rw [truncValNat_of_ne_zero hn3_ne] at htr
    omega
  have hfac_n4 : d'.n4.natAbs.factorization p = 2 := by
    have htr : truncValNat p 6 d'.n4 = 2 := by
      change truncValNat p 6 (d'.nF 2) = 2
      rw [hnF_eq 2, ← he, ← localTypeAt_fF_eq]
      exact (hk (σ 2) hσ2).1
    rw [truncValNat_of_ne_zero hn4_ne] at htr
    omega
  rcases exists_pow_mul_and_not_dvd_of_factorization_eq hp_prime hv1_ne hfac_v1 with
    ⟨V1, hV1, hV1_ndvd⟩
  rcases exists_pow_mul_and_not_dvd_of_factorization_eq hp_prime hq2_ne hfac_q2 with
    ⟨Q2, hQ2, hQ2_ndvd⟩
  rw [pow_zero, one_mul] at hQ2
  rcases exists_pow_mul_of_le_factorization hp_prime hq3_ne hfac_q3 with ⟨Q3, hQ3⟩
  rcases exists_pow_mul_of_le_factorization hp_prime hq4_ne hfac_q4 with ⟨Q4, hQ4⟩
  rcases exists_pow_mul_and_not_dvd_of_factorization_eq hp_prime hn2_ne hfac_n2 with
    ⟨X2, hX2, hX2_ndvd⟩
  rw [pow_one] at hX2
  rcases exists_pow_mul_and_not_dvd_of_factorization_eq hp_prime hn3_ne hfac_n3 with
    ⟨X3, hX3, hX3_ndvd⟩
  rcases exists_pow_mul_and_not_dvd_of_factorization_eq hp_prime hn4_ne hfac_n4 with
    ⟨X4, hX4, _⟩
  rcases exists_pow_mul_and_not_dvd_of_factorization_eq hp_prime hM1_ne hfac_M1 with
    ⟨M1', hM1', hM1'_ndvd⟩
  have hp_z : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hquad2 := (datum_norm_and_quad_eq d' 0 1 2 (by decide) (by decide) (by decide)).2
  have hquad3 := (datum_norm_and_quad_eq d' 1 0 2 (by decide) (by decide) (by decide)).2
  have hquad4 := (datum_norm_and_quad_eq d' 2 0 1 (by decide) (by decide) (by decide)).2
  simp only [Rank2Datum.yF_zero, Rank2Datum.yF_one, Rank2Datum.yF_two,
    Rank2Datum.qF_zero, Rank2Datum.qF_one, Rank2Datum.qF_two,
    Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two] at hquad2 hquad3 hquad4
  have h2_int : Q2 * X3 * X4 - V1 * X2 ^ 2 = (p : ℤ) ^ 2 * M1' * (d'.y2 : ℤ) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hp_z)
    calc (p : ℤ) ^ 4 * (Q2 * X3 * X4 - V1 * X2 ^ 2)
        = d'.q2 * d'.n3 * d'.n4 - d'.v1 * d'.n2 ^ 2 := by rw [hQ2, hX3, hX4, hV1, hX2]; ring
      _ = (d'.y2 : ℤ) * d'.M1 := hquad2
      _ = (p : ℤ) ^ 4 * ((p : ℤ) ^ 2 * M1' * (d'.y2 : ℤ)) := by rw [hM1']; ring
  have h3_int : M1' * (d'.y3 : ℤ) = Q3 * X2 * X4 - V1 * X3 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hp_z)
    calc (p : ℤ) ^ 6 * (M1' * (d'.y3 : ℤ))
        = (d'.y3 : ℤ) * d'.M1 := by rw [hM1']; ring
      _ = d'.q3 * d'.n2 * d'.n4 - d'.v1 * d'.n3 ^ 2 := hquad3.symm
      _ = (p : ℤ) ^ 6 * (Q3 * X2 * X4 - V1 * X3 ^ 2) := by rw [hQ3, hX2, hX4, hV1, hX3]; ring
  have h4_int : M1' * (d'.y4 : ℤ) = Q4 * X2 * X3 - V1 * X4 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hp_z)
    calc (p : ℤ) ^ 6 * (M1' * (d'.y4 : ℤ))
        = (d'.y4 : ℤ) * d'.M1 := by rw [hM1']; ring
      _ = d'.q4 * d'.n2 * d'.n3 - d'.v1 * d'.n4 ^ 2 := hquad4.symm
      _ = (p : ℤ) ^ 6 * (Q4 * X2 * X3 - V1 * X4 ^ 2) := by rw [hQ4, hX2, hX3, hV1, hX4]; ring
  have hu_raw := (datum_rational_formulas d' hd').1
  have hu_int : (p : ℤ) * M1' ^ 2 * d'.u1 =
      V1 * (X2 ^ 3 * Q3 * Q4 + X3 ^ 3 * Q2 * Q4 + X4 ^ 3 * Q2 * Q3) -
        X2 * X3 * X4 * (2 * Q2 * Q3 * Q4 + V1 ^ 3) := by
    apply mul_left_cancel₀ (pow_ne_zero 11 hp_z)
    calc (p : ℤ) ^ 11 * ((p : ℤ) * M1' ^ 2 * d'.u1)
        = d'.M1 ^ 2 * d'.u1 := by rw [hM1']; ring
      _ = d'.v1 * (d'.n2 ^ 3 * d'.q3 * d'.q4 + d'.n3 ^ 3 * d'.q2 * d'.q4 +
            d'.n4 ^ 3 * d'.q2 * d'.q3) -
            d'.n2 * d'.n3 * d'.n4 * (2 * d'.q2 * d'.q3 * d'.q4 + d'.v1 ^ 3) := hu_raw
      _ = (p : ℤ) ^ 11 *
            (V1 * (X2 ^ 3 * Q3 * Q4 + X3 ^ 3 * Q2 * Q4 + X4 ^ 3 * Q2 * Q3) -
              X2 * X3 * X4 * (2 * Q2 * Q3 * Q4 + V1 ^ 3)) := by
          rw [hV1, hQ2, hQ3, hQ4, hX2, hX3, hX4]; ring
  haveI : Fact p.Prime := ⟨hp_prime⟩
  let v : ZMod p := (V1 : ZMod p)
  let q2 : ZMod p := (Q2 : ZMod p)
  let q3 : ZMod p := (Q3 : ZMod p)
  let q4 : ZMod p := (Q4 : ZMod p)
  let x2 : ZMod p := (X2 : ZMod p)
  let x3 : ZMod p := (X3 : ZMod p)
  let x4 : ZMod p := (X4 : ZMod p)
  let m : ZMod p := (M1' : ZMod p)
  let Y3 : ZMod p := (d'.y3 : ZMod p)
  let Y4 : ZMod p := (d'.y4 : ZMod p)
  have hv_ne : v ≠ 0 := by
    intro h; exact hV1_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd V1 p).mp h)
  have hq2_z_ne : q2 ≠ 0 := by
    intro h; exact hQ2_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd Q2 p).mp h)
  have hx2_z_ne : x2 ≠ 0 := by
    intro h; exact hX2_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd X2 p).mp h)
  have hx3_z_ne : x3 ≠ 0 := by
    intro h; exact hX3_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd X3 p).mp h)
  have hm_ne : m ≠ 0 := by
    intro h; exact hM1'_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd M1' p).mp h)
  have _ := hx2_z_ne
  have h2_mod : q2 * x3 * x4 = v * x2 ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod p)) h2_int
    push_cast at h
    have hsub : q2 * x3 * x4 - v * x2 ^ 2 = 0 := by
      simpa [q2, x3, x4, v, x2, ZMod.natCast_self] using h
    exact sub_eq_zero.mp hsub
  have h3_mod : m * Y3 = q3 * x2 * x4 - v * x3 ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod p)) h3_int
    push_cast at h
    simpa [m, Y3, q3, x2, x4, v, x3] using h
  have h4_mod : m * Y4 = q4 * x2 * x3 - v * x4 ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod p)) h4_int
    push_cast at h
    simpa [m, Y4, q4, x2, x3, v, x4] using h
  have hu_mod : (0 : ZMod p) =
      v * (x2 ^ 3 * q3 * q4 + x3 ^ 3 * q2 * q4 + x4 ^ 3 * q2 * q3) -
        x2 * x3 * x4 * (2 * q2 * q3 * q4 + v ^ 3) := by
    have h := congrArg (Int.cast (R := ZMod p)) hu_int
    push_cast at h
    simpa [v, x2, q3, q4, x3, q2, x4, ZMod.natCast_self] using h
  have h3' : q2 * x3 * m * Y3 = v * (q3 * x2 ^ 3 - q2 * x3 ^ 3) := by
    calc q2 * x3 * m * Y3
        = q2 * x3 * (m * Y3) := by ring
      _ = q2 * x3 * (q3 * x2 * x4 - v * x3 ^ 2) := by rw [h3_mod]
      _ = q3 * x2 * (q2 * x3 * x4) - v * q2 * x3 ^ 3 := by ring
      _ = q3 * x2 * (v * x2 ^ 2) - v * q2 * x3 ^ 3 := by rw [h2_mod]
      _ = v * (q3 * x2 ^ 3 - q2 * x3 ^ 3) := by ring
  have h4' : q2 ^ 2 * x3 ^ 2 * m * Y4 = x2 * (q2 ^ 2 * q4 * x3 ^ 3 - v ^ 3 * x2 ^ 3) := by
    calc q2 ^ 2 * x3 ^ 2 * m * Y4
        = q2 ^ 2 * x3 ^ 2 * (m * Y4) := by ring
      _ = q2 ^ 2 * x3 ^ 2 * (q4 * x2 * x3 - v * x4 ^ 2) := by rw [h4_mod]
      _ = q2 ^ 2 * q4 * x2 * x3 ^ 3 - v * (q2 * x3 * x4) ^ 2 := by ring
      _ = q2 ^ 2 * q4 * x2 * x3 ^ 3 - v * (v * x2 ^ 2) ^ 2 := by rw [h2_mod]
      _ = x2 * (q2 ^ 2 * q4 * x3 ^ 3 - v ^ 3 * x2 ^ 3) := by ring
  have hprod : v * (q2 * x3 ^ 3 - q3 * x2 ^ 3) * (q2 ^ 2 * q4 * x3 ^ 3 - v ^ 3 * x2 ^ 3) = 0 := by
    calc v * (q2 * x3 ^ 3 - q3 * x2 ^ 3) * (q2 ^ 2 * q4 * x3 ^ 3 - v ^ 3 * x2 ^ 3)
        = v * q2 ^ 2 * q3 * q4 * x2 ^ 3 * x3 ^ 3 + v * q2 ^ 3 * q4 * x3 ^ 6 +
            v * q3 * (v * x2 ^ 2) ^ 3 -
            q2 * x2 * x3 ^ 3 * (v * x2 ^ 2) * (2 * q2 * q3 * q4 + v ^ 3) := by ring
      _ = v * q2 ^ 2 * q3 * q4 * x2 ^ 3 * x3 ^ 3 + v * q2 ^ 3 * q4 * x3 ^ 6 +
            v * q3 * (q2 * x3 * x4) ^ 3 -
            q2 * x2 * x3 ^ 3 * (q2 * x3 * x4) * (2 * q2 * q3 * q4 + v ^ 3) := by rw [← h2_mod]
      _ = q2 ^ 2 * x3 ^ 3 *
            (v * (x2 ^ 3 * q3 * q4 + x3 ^ 3 * q2 * q4 + x4 ^ 3 * q2 * q3) -
              x2 * x3 * x4 * (2 * q2 * q3 * q4 + v ^ 3)) := by ring
      _ = q2 ^ 2 * x3 ^ 3 * 0 := by rw [← hu_mod]
      _ = 0 := mul_zero _
  rcases mul_eq_zero.mp hprod with hfac1 | hfac2
  · have hf1 : q2 * x3 ^ 3 - q3 * x2 ^ 3 = 0 := (mul_eq_zero.mp hfac1).resolve_left hv_ne
    have hY3_mul : q2 * x3 * m * Y3 = 0 := by
      rw [h3', show q3 * x2 ^ 3 - q2 * x3 ^ 3 = -(q2 * x3 ^ 3 - q3 * x2 ^ 3) by ring,
        hf1, neg_zero, mul_zero]
    have hcoeff : q2 * x3 * m ≠ 0 := mul_ne_zero (mul_ne_zero hq2_z_ne hx3_z_ne) hm_ne
    have hY3_zero : Y3 = 0 := (mul_eq_zero.mp hY3_mul).resolve_left hcoeff
    have hpy3 : p ∣ d'.y3 := (ZMod.natCast_eq_zero_iff d'.y3 p).mp hY3_zero
    exact contra_of_dvd_y_and_three_le_fac_q d' 1 hp_prime hpy3 hfac_q3
  · have hY4_mul : q2 ^ 2 * x3 ^ 2 * m * Y4 = 0 := by
      rw [h4', hfac2, mul_zero]
    have hcoeff : q2 ^ 2 * x3 ^ 2 * m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq2_z_ne) (pow_ne_zero 2 hx3_z_ne)) hm_ne
    have hY4_zero : Y4 = 0 := (mul_eq_zero.mp hY4_mul).resolve_left hcoeff
    have hpy4 : p ∣ d'.y4 := (ZMod.natCast_eq_zero_iff d'.y4 p).mp hY4_zero
    exact contra_of_dvd_y_and_three_le_fac_q d' 2 hp_prime hpy4 hfac_q4

end Cl3SecondMoment
end
