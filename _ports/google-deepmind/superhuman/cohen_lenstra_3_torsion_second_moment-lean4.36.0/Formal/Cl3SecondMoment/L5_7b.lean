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
import Formal.Cl3SecondMoment.L3_5
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.L5_7a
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

theorem family2_linear_cong {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} [Fact p.Prime] (hp_bad : p ∈ d.badPrimes) (hp_odd : Odd p)
    (htau : d.localTypeAt p = LocalType.mk 2 0 0 0 0 1 1 1 0) :
    ¬ p ∣ d.y2 * d.y3 * d.y4 ∧
    (∀ i : Fin 3, p ∣ d.FF i ∧ ¬ p ∣ (d.FF i / p)) ∧
    ∃ (M1' : ℤ) (θ3 θ4 S0 : (ZMod p)ˣ) (c U : Fin 3 → ZMod p),
      d.M1 = (p : ℤ) ^ 2 * M1' ∧
      ¬ (p : ℤ) ∣ M1' ∧
      (θ3 : ZMod p) ^ 3 = (d.q3 : ZMod p) * (d.q2 : ZMod p)⁻¹ ∧
      (θ4 : ZMod p) = (d.v1 : ZMod p) * ((d.q2 : ZMod p) * (θ3 : ZMod p))⁻¹ ∧
      c = ![1, (θ3 : ZMod p)⁻¹, (θ4 : ZMod p)⁻¹] ∧
      (∀ i : Fin 3, U i = ((d.FF i / p : ℕ) : ZMod p) * (d.uF i : ZMod p)) ∧
      (S0 : ZMod p) = (θ3 : ZMod p) ^ 2 * U 0 ^ 2 + (θ3 : ZMod p) * U 0 * U 1 + U 1 ^ 2 ∧
      (∑ i : Fin 3, c i * U i) = 0 ∧
      (d.y2 : ZMod p) =
        (-(d.q2 : ZMod p) * (θ4 : ZMod p) * (S0 : ZMod p)) / ((M1' : ZMod p) * (θ3 : ZMod p)) ∧
      (d.y3 : ZMod p) =
        (-(d.q2 : ZMod p) * (θ3 : ZMod p) * (θ4 : ZMod p) * (S0 : ZMod p)) / (M1' : ZMod p) ∧
      (d.y4 : ZMod p) =
        (-(d.q2 : ZMod p) * (θ4 : ZMod p) ^ 3 * (S0 : ZMod p)) /
          ((M1' : ZMod p) * (θ3 : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hM1_ne : d.M1 ≠ 0 := hd.2.1
  have hM1_abs_ne : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM1_ne
  have he : d.M1.natAbs.factorization p = 2 := congrArg LocalType.e htau
  -- Factor M1 = p^2 * M1' with p ∤ M1'.
  have hp2_dvd_nat : p ^ 2 ∣ d.M1.natAbs :=
    (hp.pow_dvd_iff_le_factorization hM1_abs_ne).mpr (by omega)
  have hp_dvd_M1_nat : p ∣ d.M1.natAbs :=
    dvd_trans (dvd_pow_self p (by norm_num)) hp2_dvd_nat
  have hp3_ndvd_nat : ¬ p ^ 3 ∣ d.M1.natAbs := fun h => by
    have hle := (hp.pow_dvd_iff_le_factorization hM1_abs_ne).mp h
    omega
  have hp2_dvd_int : (p : ℤ) ^ 2 ∣ d.M1 := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using hp2_dvd_nat
  rcases hp2_dvd_int with ⟨M1', hM1_eq⟩
  have hM1'_ndvd : ¬ (p : ℤ) ∣ M1' := by
    rintro ⟨k, rfl⟩
    apply hp3_ndvd_nat
    have h3 : (p : ℤ) ^ 3 ∣ d.M1 := ⟨k, by rw [hM1_eq]; ring⟩
    rw [← Int.natAbs_dvd_natAbs] at h3
    simpa using h3
  have hM1'_ne : (M1' : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- Nonvanishing of v1, q2, q3, q4 in ZMod p, and q2 * q3 * q4 = v1^3 in ZMod p.
  have hne_of_trunc0 : ∀ {x : ℤ}, truncValNat p 2 x = 0 → (x : ZMod p) ≠ 0 := by
    intro x hx
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, truncValNat_zero] at hx
      omega
    rw [truncValNat_of_ne_zero hx_ne] at hx
    have hfac0 : x.natAbs.factorization p = 0 := by omega
    have hndvd : ¬ (p : ℤ) ∣ x := by
      rw [← intPadicVal_eq_zero_iff hp, intPadicVal_of_ne_zero hx_ne, hfac0]
      simp
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv1_ne : (d.v1 : ZMod p) ≠ 0 := hne_of_trunc0 (by
    have h := congrArg LocalType.a htau
    dsimp only [Rank2Datum.localTypeAt] at h
    rwa [he] at h)
  have hq2_ne : (d.q2 : ZMod p) ≠ 0 := hne_of_trunc0 (by
    have h := congrArg LocalType.b2 htau
    dsimp only [Rank2Datum.localTypeAt] at h
    rwa [he] at h)
  have hq3_ne : (d.q3 : ZMod p) ≠ 0 := hne_of_trunc0 (by
    have h := congrArg LocalType.b3 htau
    dsimp only [Rank2Datum.localTypeAt] at h
    rwa [he] at h)
  have hq4_ne : (d.q4 : ZMod p) ≠ 0 := hne_of_trunc0 (by
    have h := congrArg LocalType.b4 htau
    dsimp only [Rank2Datum.localTypeAt] at h
    rwa [he] at h)
  have hq_prod : (d.q2 : ZMod p) * (d.q3 : ZMod p) * (d.q4 : ZMod p) = (d.v1 : ZMod p) ^ 3 := by
    have h : ((d.q2 * d.q3 * d.q4 - d.v1 ^ 3 : ℤ) : ZMod p) = 0 := by
      change (d.M1 : ZMod p) = 0
      rw [hM1_eq]
      simp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow] at h
    exact sub_eq_zero.mp h
  -- Exact divisibility v_p(F_j) = 1 and factorization n_j = p * U_int j.
  rcases bad_data_valid_and_local_factor d hd with
    ⟨_, _, _, hg0_cop, _, _, _, _, _, _, hFF_dvd_nF, _⟩
  have hFF_p : ∀ i : Fin 3, p ∣ d.FF i ∧ ¬ p ∣ (d.FF i / p) := by
    intro i
    have htau_i : (d.localTypeAt p).fF i + (d.localTypeAt p).extra = 1 := by
      rw [htau]
      fin_cases i <;> rfl
    let R : ℕ := d.g0 * ∏ q ∈ d.badPrimes.erase p,
      q ^ ((d.badPrimeSpec.tau q).fF i + (d.badPrimeSpec.tau q).extra)
    have hFF_eq : d.FF i = p * R := by
      change d.badPrimeSpec.FF d.g0 i = p * R
      rw [BadPrimeSpec.FF_eq, Rank2Datum.badPrimeSpec_primes,
        ← Finset.mul_prod_erase _ _ hp_bad, Rank2Datum.badPrimeSpec_tau d hp_bad,
        htau_i, pow_one]
      dsimp only [R]
      ring
    refine ⟨⟨R, hFF_eq⟩, ?_⟩
    rw [hFF_eq, Nat.mul_div_cancel_left R hp.pos]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hdg0 | hdprod
    · have hp_dvd_g : p ∣ Nat.gcd d.g0 d.M1.natAbs := Nat.dvd_gcd hdg0 hp_dvd_M1_nat
      rw [hg0_cop.gcd_eq_one] at hp_dvd_g
      exact hp.not_dvd_one hp_dvd_g
    · rw [Prime.dvd_finsetProd_iff hp.prime] at hdprod
      rcases hdprod with ⟨q, hq_er, hp_dvd_qpow⟩
      have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_er).1
      have hq_mem : q ∈ d.badPrimes := (Finset.mem_erase.mp hq_er).2
      have hq_prime : q.Prime :=
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq_mem).1).1
      have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hp_dvd_qpow
      exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_dvd_q).symm
  let U_int : Fin 3 → ℤ := fun i => ((d.FF i / p : ℕ) : ℤ) * d.uF i
  let U : Fin 3 → ZMod p := fun i => (U_int i : ZMod p)
  have hU_eq : ∀ i : Fin 3, U i = ((d.FF i / p : ℕ) : ZMod p) * (d.uF i : ZMod p) := by
    intro i
    dsimp only [U, U_int]
    rw [Int.cast_mul, Int.cast_natCast]
  have hnF_eq : ∀ i : Fin 3, d.nF i = (p : ℤ) * U_int i := by
    intro i
    have h1 : d.nF i = (d.FF i : ℤ) * d.uF i := (Int.mul_ediv_cancel' (hFF_dvd_nF i)).symm
    have h2 : (d.FF i : ℤ) = (p : ℤ) * ((d.FF i / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hFF_p i).1).symm
    rw [h1, h2, mul_assoc]
  have hnF_zero : ∀ i : Fin 3, (d.nF i : ZMod p) = 0 := by
    intro i
    rw [hnF_eq i]
    simp
  -- Reduce the norm equations (L3_2_quad.1) mod p to get q_j^2 y_k y_l = v1^2 y_j^2.
  have hnorm_mod : ∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      (d.qF j : ZMod p) ^ 2 * (d.yF k : ZMod p) * (d.yF l : ZMod p) =
        (d.v1 : ZMod p) ^ 2 * (d.yF j : ZMod p) ^ 2 := by
    intro j k l hjk hjl hkl
    have h1 := (datum_norm_and_quad_eq d j k l hjk hjl hkl).1
    have h1z := congrArg (Int.cast (R := ZMod p)) h1
    push_cast at h1z
    rw [hnF_zero j] at h1z
    simpa using h1z
  have hA : (d.q2 : ZMod p) ^ 2 * (d.y3 : ZMod p) * (d.y4 : ZMod p) =
      (d.v1 : ZMod p) ^ 2 * (d.y2 : ZMod p) ^ 2 :=
    hnorm_mod 0 1 2 (by decide) (by decide) (by decide)
  have hB : (d.q3 : ZMod p) ^ 2 * (d.y2 : ZMod p) * (d.y4 : ZMod p) =
      (d.v1 : ZMod p) ^ 2 * (d.y3 : ZMod p) ^ 2 :=
    hnorm_mod 1 0 2 (by decide) (by decide) (by decide)
  have hC : (d.q4 : ZMod p) ^ 2 * (d.y2 : ZMod p) * (d.y3 : ZMod p) =
      (d.v1 : ZMod p) ^ 2 * (d.y4 : ZMod p) ^ 2 :=
    hnorm_mod 2 0 1 (by decide) (by decide) (by decide)
  -- Deduce p ∤ y2 * y3 * y4 from family2_not_all_y_dvd.
  have hnot_all := family2_not_all_y_dvd d hd hp_bad hp_odd htau
  have hnot_all_zmod :
      ¬ ((d.y2 : ZMod p) = 0 ∧ (d.y3 : ZMod p) = 0 ∧ (d.y4 : ZMod p) = 0) := by
    rintro ⟨h2, h3, h4⟩
    exact hnot_all
      ⟨(ZMod.natCast_eq_zero_iff _ _).mp h2,
       (ZMod.natCast_eq_zero_iff _ _).mp h3,
       (ZMod.natCast_eq_zero_iff _ _).mp h4⟩
  have hzero_of_v1_sq : ∀ {x : ZMod p}, (d.v1 : ZMod p) ^ 2 * x ^ 2 = 0 → x = 0 := fun hx =>
    _root_.sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hv1_ne))
  have hy2_ne : (d.y2 : ZMod p) ≠ 0 := by
    intro h2
    have h3 : (d.y3 : ZMod p) = 0 := by
      have hb := hB
      rw [h2] at hb
      exact hzero_of_v1_sq (by simpa using hb.symm)
    have h4 : (d.y4 : ZMod p) = 0 := by
      have hc := hC
      rw [h2] at hc
      exact hzero_of_v1_sq (by simpa using hc.symm)
    exact hnot_all_zmod ⟨h2, h3, h4⟩
  have hy3_ne : (d.y3 : ZMod p) ≠ 0 := by
    intro h3
    have h2 : (d.y2 : ZMod p) = 0 := by
      have ha := hA
      rw [h3] at ha
      exact hzero_of_v1_sq (by simpa using ha.symm)
    have h4 : (d.y4 : ZMod p) = 0 := by
      have hc := hC
      rw [h3] at hc
      exact hzero_of_v1_sq (by simpa using hc.symm)
    exact hnot_all_zmod ⟨h2, h3, h4⟩
  have hy4_ne : (d.y4 : ZMod p) ≠ 0 := by
    intro h4
    have h2 : (d.y2 : ZMod p) = 0 := by
      have ha := hA
      rw [h4] at ha
      exact hzero_of_v1_sq (by simpa using ha.symm)
    have h3 : (d.y3 : ZMod p) = 0 := by
      have hb := hB
      rw [h4] at hb
      exact hzero_of_v1_sq (by simpa using hb.symm)
    exact hnot_all_zmod ⟨h2, h3, h4⟩
  have hndvd_y : ¬ p ∣ d.y2 * d.y3 * d.y4 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact mul_ne_zero (mul_ne_zero hy2_ne hy3_ne) hy4_ne
  -- Define θ3 = q3 * y2 / (q2 * y3) and θ4 = v1 / (q2 * θ3) directly in (ZMod p)ˣ.
  let t3 : ZMod p := (d.q3 : ZMod p) * (d.y2 : ZMod p) * ((d.q2 : ZMod p) * (d.y3 : ZMod p))⁻¹
  have ht3_ne : t3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq3_ne hy2_ne) (inv_ne_zero (mul_ne_zero hq2_ne hy3_ne))
  let t4 : ZMod p := (d.v1 : ZMod p) * ((d.q2 : ZMod p) * t3)⁻¹
  have ht4_ne : t4 ≠ 0 :=
    mul_ne_zero hv1_ne (inv_ne_zero (mul_ne_zero hq2_ne ht3_ne))
  -- Algebraic relations: t3^2 = y3/y2, t3^3 = q3/q2, t4^2 = y4/y2, t4^3 = q4/q2.
  have hq3y2_eq : (d.q3 : ZMod p) ^ 2 * (d.y2 : ZMod p) ^ 3 =
      (d.q2 : ZMod p) ^ 2 * (d.y3 : ZMod p) ^ 3 := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hv1_ne) hy4_ne)
    calc
      (d.q3 : ZMod p) ^ 2 * (d.y2 : ZMod p) ^ 3 * ((d.v1 : ZMod p) ^ 2 * (d.y4 : ZMod p))
          = ((d.q3 : ZMod p) ^ 2 * (d.y2 : ZMod p) * (d.y4 : ZMod p)) *
              ((d.v1 : ZMod p) ^ 2 * (d.y2 : ZMod p) ^ 2) := by ring
      _ = ((d.v1 : ZMod p) ^ 2 * (d.y3 : ZMod p) ^ 2) *
              ((d.q2 : ZMod p) ^ 2 * (d.y3 : ZMod p) * (d.y4 : ZMod p)) := by rw [hB, ← hA]
      _ = (d.q2 : ZMod p) ^ 2 * (d.y3 : ZMod p) ^ 3 *
              ((d.v1 : ZMod p) ^ 2 * (d.y4 : ZMod p)) := by ring
  have hy3_eq : (d.y3 : ZMod p) = (d.y2 : ZMod p) * t3 ^ 2 := by
    dsimp only [t3]
    field_simp [hq2_ne, hy3_ne]
    linear_combination -hq3y2_eq
  have ht3_cube : t3 ^ 3 = (d.q3 : ZMod p) * (d.q2 : ZMod p)⁻¹ := by
    have ht3_sq : t3 ^ 2 = (d.y3 : ZMod p) * (d.y2 : ZMod p)⁻¹ := by
      rw [hy3_eq]
      field_simp [hy2_ne]
    rw [pow_succ, ht3_sq]
    dsimp only [t3]
    field_simp [hq2_ne, hy2_ne, hy3_ne]
  have hq3_eq : (d.q3 : ZMod p) = (d.q2 : ZMod p) * t3 ^ 3 := by
    rw [ht3_cube]
    field_simp [hq2_ne]
  have hv1_eq : (d.v1 : ZMod p) = (d.q2 : ZMod p) * t3 * t4 := by
    dsimp only [t4]
    field_simp [hq2_ne, ht3_ne]
  have hy4_eq : (d.y4 : ZMod p) = (d.y2 : ZMod p) * t4 ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hq2_ne) hy3_ne)
    calc
      (d.q2 : ZMod p) ^ 2 * (d.y3 : ZMod p) * (d.y4 : ZMod p)
          = (d.v1 : ZMod p) ^ 2 * (d.y2 : ZMod p) ^ 2 := hA
      _ = ((d.q2 : ZMod p) * t3 * t4) ^ 2 * (d.y2 : ZMod p) ^ 2 := by rw [hv1_eq]
      _ = (d.q2 : ZMod p) ^ 2 * ((d.y2 : ZMod p) * t3 ^ 2) * ((d.y2 : ZMod p) * t4 ^ 2) := by ring
      _ = (d.q2 : ZMod p) ^ 2 * (d.y3 : ZMod p) * ((d.y2 : ZMod p) * t4 ^ 2) := by rw [← hy3_eq]
  have hq4_eq : (d.q4 : ZMod p) = (d.q2 : ZMod p) * t4 ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero hq2_ne hq3_ne)
    calc
      (d.q2 : ZMod p) * (d.q3 : ZMod p) * (d.q4 : ZMod p)
          = (d.v1 : ZMod p) ^ 3 := hq_prod
      _ = ((d.q2 : ZMod p) * t3 * t4) ^ 3 := by rw [hv1_eq]
      _ = (d.q2 : ZMod p) * ((d.q2 : ZMod p) * t3 ^ 3) * ((d.q2 : ZMod p) * t4 ^ 3) := by ring
      _ = (d.q2 : ZMod p) * (d.q3 : ZMod p) * ((d.q2 : ZMod p) * t4 ^ 3) := by rw [← hq3_eq]
  -- Reduce the quadratic equations (L3_2_quad.2) after dividing by p^2.
  have hquad_mod : ∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      (d.qF j : ZMod p) * U k * U l - (d.v1 : ZMod p) * U j ^ 2 =
        (d.yF j : ZMod p) * (M1' : ZMod p) := by
    intro j k l hjk hjl hkl
    have h2 := (datum_norm_and_quad_eq d j k l hjk hjl hkl).2
    rw [hnF_eq j, hnF_eq k, hnF_eq l, hM1_eq] at h2
    have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    have h2' : d.qF j * U_int k * U_int l - d.v1 * U_int j ^ 2 = (d.yF j : ℤ) * M1' := by
      apply mul_left_cancel₀ hp2_ne
      linear_combination h2
    have h2z := congrArg (Int.cast (R := ZMod p)) h2'
    simpa [U] using h2z
  -- Rescale U to A = (U 0, t3⁻¹ * U 1, t4⁻¹ * U 2).
  let A0 : ZMod p := U 0
  let A1 : ZMod p := t3⁻¹ * U 1
  let A2 : ZMod p := t4⁻¹ * U 2
  have hU0 : U 0 = A0 := rfl
  have hU1 : U 1 = t3 * A1 := by
    dsimp only [A1]
    rw [mul_inv_cancel_left₀ ht3_ne]
  have hU2 : U 2 = t4 * A2 := by
    dsimp only [A2]
    rw [mul_inv_cancel_left₀ ht4_ne]
  have hQ2 : (d.q2 : ZMod p) * t3 * t4 * (A1 * A2 - A0 ^ 2) =
      (d.y2 : ZMod p) * (M1' : ZMod p) := by
    have h := hquad_mod 0 1 2 (by decide) (by decide) (by decide)
    dsimp only [Rank2Datum.qF_zero, Rank2Datum.yF_zero] at h
    rw [hU0, hU1, hU2, hv1_eq] at h
    linear_combination h
  have hQ3 : (d.q2 : ZMod p) * t3 * t4 * (A0 * A2 - A1 ^ 2) =
      (d.y2 : ZMod p) * (M1' : ZMod p) := by
    have h := hquad_mod 1 0 2 (by decide) (by decide) (by decide)
    dsimp only [Rank2Datum.qF_one, Rank2Datum.yF_one] at h
    rw [hU0, hU1, hU2, hq3_eq, hv1_eq, hy3_eq] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 ht3_ne)
    linear_combination h
  have hQ4 : (d.q2 : ZMod p) * t3 * t4 * (A0 * A1 - A2 ^ 2) =
      (d.y2 : ZMod p) * (M1' : ZMod p) := by
    have h := hquad_mod 2 0 1 (by decide) (by decide) (by decide)
    dsimp only [Rank2Datum.qF_two, Rank2Datum.yF_two] at h
    rw [hU0, hU1, hU2, hq4_eq, hv1_eq, hy4_eq] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 ht4_ne)
    linear_combination h
  have hqt_ne : (d.q2 : ZMod p) * t3 * t4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq2_ne ht3_ne) ht4_ne
  have hA12 : A1 * A2 - A0 ^ 2 = A0 * A2 - A1 ^ 2 :=
    mul_left_cancel₀ hqt_ne (hQ2.trans hQ3.symm)
  have hA13 : A1 * A2 - A0 ^ 2 = A0 * A1 - A2 ^ 2 :=
    mul_left_cancel₀ hqt_ne (hQ2.trans hQ4.symm)
  -- Deduce A0 + A1 + A2 = 0 from nonvanishing of y2 * M1'.
  have hsum : A0 + A1 + A2 = 0 := by
    by_contra hne
    have h10 : (A1 - A0) * (A0 + A1 + A2) = 0 := by linear_combination hA12
    have h20 : (A2 - A0) * (A0 + A1 + A2) = 0 := by linear_combination hA13
    have heq1 : A1 = A0 := sub_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right hne)
    have heq2 : A2 = A0 := sub_eq_zero.mp ((mul_eq_zero.mp h20).resolve_right hne)
    have h0 : (d.y2 : ZMod p) * (M1' : ZMod p) = 0 := by
      rw [← hQ2, heq1, heq2]
      ring
    exact mul_ne_zero hy2_ne hM1'_ne h0
  -- Establish eq. (5.4) and nonvanishing of S0.
  let s0 : ZMod p := t3 ^ 2 * U 0 ^ 2 + t3 * U 0 * U 1 + U 1 ^ 2
  have hkey : (d.y2 : ZMod p) * (M1' : ZMod p) * t3 = -(d.q2 : ZMod p) * t4 * s0 := by
    dsimp only [s0]
    rw [← hQ2, hU0, hU1]
    have hA2 : A2 = -(A0 + A1) := by linear_combination hsum
    rw [hA2]
    ring
  have hs0_ne : s0 ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hkey
    exact mul_ne_zero (mul_ne_zero hy2_ne hM1'_ne) ht3_ne hkey
  let θ3 : (ZMod p)ˣ := Units.mk0 t3 ht3_ne
  let θ4 : (ZMod p)ˣ := Units.mk0 t4 ht4_ne
  let S0 : (ZMod p)ˣ := Units.mk0 s0 hs0_ne
  let c : Fin 3 → ZMod p := ![1, (θ3 : ZMod p)⁻¹, (θ4 : ZMod p)⁻¹]
  refine ⟨hndvd_y, hFF_p, M1', θ3, θ4, S0, c, U, hM1_eq, hM1'_ndvd, ?_, ?_, rfl, hU_eq, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact ht3_cube
  · rfl
  · rfl
  · rw [Fin.sum_univ_three]
    simpa [c, θ3, θ4, A0, A1, A2] using hsum
  · change (d.y2 : ZMod p) = (-(d.q2 : ZMod p) * t4 * s0) / ((M1' : ZMod p) * t3)
    rw [eq_div_iff (mul_ne_zero hM1'_ne ht3_ne), ← mul_assoc]
    exact hkey
  · change (d.y3 : ZMod p) = (-(d.q2 : ZMod p) * t3 * t4 * s0) / (M1' : ZMod p)
    rw [eq_div_iff hM1'_ne, hy3_eq]
    linear_combination t3 * hkey
  · change (d.y4 : ZMod p) = (-(d.q2 : ZMod p) * t4 ^ 3 * s0) / ((M1' : ZMod p) * t3)
    rw [eq_div_iff (mul_ne_zero hM1'_ne ht3_ne), hy4_eq]
    linear_combination t4 ^ 2 * hkey

end Cl3SecondMoment
end
