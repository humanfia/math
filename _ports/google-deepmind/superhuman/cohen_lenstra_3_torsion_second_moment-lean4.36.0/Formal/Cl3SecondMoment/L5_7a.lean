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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.L1_prime_splitting
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma prime_pow_dvd_of_dvd_mul_right {p : ℤ} (hp : Prime p) {k : ℕ} {a b : ℤ}
    (hdvd : p ^ k ∣ a * b) (hb : ¬ p ∣ b) : p ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hpa : p ∣ a := by
      have hpab : p ∣ a * b := dvd_trans ⟨p ^ k, by ring⟩ hdvd
      exact (hp.dvd_or_dvd hpab).resolve_right hb
    rcases hpa with ⟨a', rfl⟩
    have hdvd' : p ^ k ∣ a' * b := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : p * (a' * b) = p * (p ^ k * c) := by
        calc p * (a' * b) = p * a' * b := by ring
          _ = p ^ (k + 1) * c := hc
          _ = p * (p ^ k * c) := by ring
      exact mul_left_cancel₀ hp.ne_zero hmul
    rcases ih hdvd' with ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩

private lemma factorization_eq_zero_and_not_dvd_of_truncValNat_two_eq_zero
    {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : truncValNat p 2 x = 0) :
    x.natAbs.factorization p = 0 ∧ ¬ (p : ℤ) ∣ x := by
  unfold truncValNat at hx
  by_cases hx0 : x = 0
  · subst hx0
    simp at hx
  · rw [if_neg hx0] at hx
    have hfac : x.natAbs.factorization p = 0 := by omega
    refine ⟨hfac, (intPadicVal_eq_zero_iff hp x).mp ?_⟩
    rw [intPadicVal_of_ne_zero hx0, hfac]
    simp

private lemma pow_three_dvd_cross_diff {p : ℤ} (hp : Prime p)
    (hp2 : ¬ p ∣ 2) {D u1 v1 w q n y : ℤ}
    (hu1 : ¬ p ∣ u1) (hq : ¬ p ∣ q) (hy : p ∣ y)
    (hB : p ^ 3 ∣ u1 ^ 2 + D * v1 ^ 2)
    (hnorm : w ^ 2 + D * q ^ 2 = 4 * y ^ 3)
    (hcross : 2 * y * n = v1 * w - u1 * q) :
    p ^ 3 ∣ v1 * w - u1 * q := by
  have hy3 : p ^ 3 ∣ 4 * y ^ 3 := by
    rcases hy with ⟨k, rfl⟩
    exact ⟨4 * k ^ 3, by ring⟩
  have hprod : p ^ 3 ∣ (v1 * w - u1 * q) * (v1 * w + u1 * q) := by
    have hid : (v1 * w - u1 * q) * (v1 * w + u1 * q) =
        v1 ^ 2 * (4 * y ^ 3) - (u1 ^ 2 + D * v1 ^ 2) * q ^ 2 := by
      rw [← hnorm]
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hy3 _) (dvd_mul_of_dvd_left hB _)
  have hplus : ¬ p ∣ v1 * w + u1 * q := by
    intro hsum
    have hdiff : p ∣ v1 * w - u1 * q := by
      rw [← hcross]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _
    have h2uq : p ∣ 2 * u1 * q := by
      have hsub : 2 * u1 * q = (v1 * w + u1 * q) - (v1 * w - u1 * q) := by ring
      rw [hsub]
      exact dvd_sub hsum hdiff
    rcases hp.dvd_or_dvd h2uq with h2u | hq'
    · rcases hp.dvd_or_dvd h2u with h2' | hu1'
      · exact hp2 h2'
      · exact hu1 hu1'
    · exact hq hq'
  exact prime_pow_dvd_of_dvd_mul_right hp hprod hplus

theorem family2_not_all_y_dvd {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} (hp_bad : p ∈ d.badPrimes) (hp_odd : Odd p)
    (htau : d.localTypeAt p = LocalType.mk 2 0 0 0 0 1 1 1 0) :
    ¬ (p ∣ d.y2 ∧ p ∣ d.y3 ∧ p ∣ d.y4) := by
  rintro ⟨hy2, hy3, hy4⟩
  have hM1_ne : d.M1 ≠ 0 := hd.2.1
  have hp : p.Prime := ((d.mem_badPrimes_iff hM1_ne p).mp hp_bad).1
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2_ndvd : ¬ (p : ℤ) ∣ 2 := by
    rcases hp_odd with ⟨k, hk⟩
    have hp_ge : 3 ≤ p := by
      have := hp.two_le
      omega
    intro h2
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) h2
    omega
  have he : d.M1.natAbs.factorization p = 2 := by
    have h := congrArg LocalType.e htau
    simpa [Rank2Datum.localTypeAt] using h
  have hv1_ndvd : ¬ (p : ℤ) ∣ d.v1 := by
    have ha : truncValNat p 2 d.v1 = 0 := by
      have h := congrArg LocalType.a htau
      simpa [Rank2Datum.localTypeAt, he] using h
    exact (factorization_eq_zero_and_not_dvd_of_truncValNat_two_eq_zero hp ha).2
  have hq2_info : d.q2.natAbs.factorization p = 0 ∧ ¬ (p : ℤ) ∣ d.q2 := by
    have hb2 : truncValNat p 2 d.q2 = 0 := by
      have h := congrArg LocalType.b2 htau
      simpa [Rank2Datum.localTypeAt, he] using h
    exact factorization_eq_zero_and_not_dvd_of_truncValNat_two_eq_zero hp hb2
  have hq3_ndvd : ¬ (p : ℤ) ∣ d.q3 := by
    have hb3 : truncValNat p 2 d.q3 = 0 := by
      have h := congrArg LocalType.b3 htau
      simpa [Rank2Datum.localTypeAt, he] using h
    exact (factorization_eq_zero_and_not_dvd_of_truncValNat_two_eq_zero hp hb3).2
  have hq4_ndvd : ¬ (p : ℤ) ∣ d.q4 := by
    have hb4 : truncValNat p 2 d.q4 = 0 := by
      have h := congrArg LocalType.b4 htau
      simpa [Rank2Datum.localTypeAt, he] using h
    exact (factorization_eq_zero_and_not_dvd_of_truncValNat_two_eq_zero hp hb4).2
  have hD_ndvd_nat : ¬ p ∣ pair.D := by
    intro hD
    have hq2_one : d.q2.natAbs.factorization p = 1 :=
      ((datum_q_ne_zero_and_gcd d 0).2.2.2.2.2.2 p hp hy2).2 hD |>.2
    omega
  have hD_ndvd : ¬ (p : ℤ) ∣ (pair.D : ℤ) := by
    intro hD
    exact hD_ndvd_nat (Int.natCast_dvd_natCast.mp hD)
  have hy2z : (p : ℤ) ∣ (d.y2 : ℤ) := Int.natCast_dvd_natCast.mpr hy2
  have hy3z : (p : ℤ) ∣ (d.y3 : ℤ) := Int.natCast_dvd_natCast.mpr hy3
  have hy4z : (p : ℤ) ∣ (d.y4 : ℤ) := Int.natCast_dvd_natCast.mpr hy4
  have hids := datum_syzygy_and_norms d
  have hnorm_u1 : d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2 =
      4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) := hids.2.1.1.1
  have hB : (p : ℤ) ^ 3 ∣ d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2 := by
    rw [hnorm_u1]
    rcases hy2z with ⟨k2, hk2⟩
    rcases hy3z with ⟨k3, hk3⟩
    rcases hy4z with ⟨k4, hk4⟩
    rw [hk2, hk3, hk4]
    exact ⟨4 * k2 * k3 * k4, by ring⟩
  have hu1_ndvd : ¬ (p : ℤ) ∣ d.u1 := by
    intro hu1
    have hBp : (p : ℤ) ∣ d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2 :=
      dvd_trans ⟨(p : ℤ) ^ 2, by ring⟩ hB
    have hu1_sq : (p : ℤ) ∣ d.u1 ^ 2 := dvd_pow hu1 (by norm_num)
    have hDv : (p : ℤ) ∣ (pair.D : ℤ) * d.v1 ^ 2 := by
      have hsub : (pair.D : ℤ) * d.v1 ^ 2 =
          (d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2) - d.u1 ^ 2 := by ring
      rw [hsub]
      exact dvd_sub hBp hu1_sq
    rcases hp_int.dvd_or_dvd hDv with hD | hv_sq
    · exact hD_ndvd hD
    · exact hv1_ndvd (hp_int.dvd_of_dvd_pow hv_sq)
  have hA2 : (p : ℤ) ^ 3 ∣ d.v1 * d.w2 - d.u1 * d.q2 :=
    pow_three_dvd_cross_diff hp_int hp2_ndvd hu1_ndvd hq2_info.2 hy2z hB
      hids.2.1.2.1.1 hids.2.2.1.2.1.1
  have hA3 : (p : ℤ) ^ 3 ∣ d.v1 * d.w3 - d.u1 * d.q3 :=
    pow_three_dvd_cross_diff hp_int hp2_ndvd hu1_ndvd hq3_ndvd hy3z hB
      hids.2.1.2.1.2.1 hids.2.2.1.2.1.2.1
  have hA4 : (p : ℤ) ^ 3 ∣ d.v1 * d.w4 - d.u1 * d.q4 :=
    pow_three_dvd_cross_diff hp_int hp2_ndvd hu1_ndvd hq4_ndvd hy4z hB
      hids.2.1.2.1.2.2 hids.2.2.1.2.1.2.2
  have him :
      (ImagQuadField.mkHalf pair.D (d.w2 : ℚ) (d.q2 : ℚ) *
        ImagQuadField.mkHalf pair.D (d.w3 : ℚ) (d.q3 : ℚ) *
        ImagQuadField.mkHalf pair.D (d.w4 : ℚ) (d.q4 : ℚ)).im =
      ((ImagQuadField.mkHalf pair.D (d.u1 : ℚ) (d.v1 : ℚ)) ^ 3).im := by
    have hsyz : (d.alpha2 : ImagQuadField pair.D) * (d.alpha3 : ImagQuadField pair.D) *
        (d.alpha4 : ImagQuadField pair.D) = (d.beta1 : ImagQuadField pair.D) ^ 3 := by
      have h1 := congrArg
        (algebraMap (NumberField.RingOfIntegers (ImagQuadField pair.D))
          (ImagQuadField pair.D)) hids.1
      simpa only [map_mul, map_pow] using h1
    rw [d.halpha2_eq, d.halpha3_eq, d.halpha4_eq, d.hbeta1_eq] at hsyz
    exact congrArg QuadraticAlgebra.im hsyz
  have hI_rat :
      ((d.w2 * d.w3 * d.q4 + d.w2 * d.q3 * d.w4 + d.q2 * d.w3 * d.w4 -
          (pair.D : ℤ) * d.q2 * d.q3 * d.q4 : ℤ) : ℚ) =
      ((3 * d.u1 ^ 2 * d.v1 - (pair.D : ℤ) * d.v1 ^ 3 : ℤ) : ℚ) := by
    calc _ = 8 * (ImagQuadField.mkHalf pair.D (d.w2 : ℚ) (d.q2 : ℚ) *
                  ImagQuadField.mkHalf pair.D (d.w3 : ℚ) (d.q3 : ℚ) *
                  ImagQuadField.mkHalf pair.D (d.w4 : ℚ) (d.q4 : ℚ)).im := by
                simp [ImagQuadField.mkHalf]
                push_cast
                ring
         _ = 8 * ((ImagQuadField.mkHalf pair.D (d.u1 : ℚ) (d.v1 : ℚ)) ^ 3).im := by
                rw [him]
         _ = _ := by
                simp [pow_succ, ImagQuadField.mkHalf]
                push_cast
                ring
  have hI :
      d.w2 * d.w3 * d.q4 + d.w2 * d.q3 * d.w4 + d.q2 * d.w3 * d.w4 -
          (pair.D : ℤ) * d.q2 * d.q3 * d.q4 =
      3 * d.u1 ^ 2 * d.v1 - (pair.D : ℤ) * d.v1 ^ 3 :=
    Int.cast_injective hI_rat
  have hcomb :
      d.M1 * (4 * d.u1 ^ 2) =
        d.v1 ^ 2 * ((d.w2 * d.w3 * d.q4 + d.w2 * d.q3 * d.w4 + d.q2 * d.w3 * d.w4 -
            (pair.D : ℤ) * d.q2 * d.q3 * d.q4) -
          (3 * d.u1 ^ 2 * d.v1 - (pair.D : ℤ) * d.v1 ^ 3)) -
        (d.v1 * d.w2 - d.u1 * d.q2) * (d.v1 * d.w3 * d.q4 + d.v1 * d.w4 * d.q3) -
        (d.v1 * d.w3 - d.u1 * d.q3) * (d.u1 * d.q2 * d.q4 + d.v1 * d.w4 * d.q2) -
        (d.v1 * d.w4 - d.u1 * d.q4) * (d.u1 * d.q2 * d.q3 + d.u1 * d.q3 * d.q2) +
        (d.u1 ^ 2 + (pair.D : ℤ) * d.v1 ^ 2) * (d.q2 * d.q3 * d.q4 - d.v1 ^ 3) := by
    unfold Rank2Datum.M1
    ring
  rw [hI, sub_self, mul_zero, zero_sub] at hcomb
  have hp3_mul : (p : ℤ) ^ 3 ∣ d.M1 * (4 * d.u1 ^ 2) := by
    rw [hcomb]
    refine dvd_add ?_ (dvd_mul_of_dvd_left hB _)
    refine dvd_sub ?_ (dvd_mul_of_dvd_left hA4 _)
    refine dvd_sub ?_ (dvd_mul_of_dvd_left hA3 _)
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hA2 _)
  have h4u1_ndvd : ¬ (p : ℤ) ∣ 4 * d.u1 ^ 2 := by
    intro h
    rcases hp_int.dvd_or_dvd h with h4 | hu_sq
    · have h22 : (4 : ℤ) = 2 ^ 2 := by norm_num
      rw [h22] at h4
      exact hp2_ndvd (hp_int.dvd_of_dvd_pow h4)
    · exact hu1_ndvd (hp_int.dvd_of_dvd_pow hu_sq)
  have hp3_M1 : (p : ℤ) ^ 3 ∣ d.M1 :=
    prime_pow_dvd_of_dvd_mul_right hp_int hp3_mul h4u1_ndvd
  have hp3_M1_nat : p ^ 3 ∣ d.M1.natAbs :=
    Int.natCast_dvd.mp (by simpa using hp3_M1)
  have hle : 3 ≤ d.M1.natAbs.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1_ne)).mp hp3_M1_nat
  omega

end Cl3SecondMoment
end
