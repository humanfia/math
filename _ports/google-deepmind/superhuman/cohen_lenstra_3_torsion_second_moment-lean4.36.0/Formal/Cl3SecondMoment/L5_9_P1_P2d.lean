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
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L3_5
import Formal.Cl3SecondMoment.L5_5a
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

private lemma int_not_dvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := by
  intro hab
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, hp.dvd_mul] at hab
  rcases hab with h | h
  · exact ha (by rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast])
  · exact hb (by rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast])

private lemma int_dvd_of_dvd_mul_left {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hab : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ b := by
  by_contra hb
  exact int_not_dvd_mul hp ha hb hab

private lemma mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime) (hdvd : p ∣ ∏ q ∈ s, q) : p ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs, hp.dvd_mul] at hdvd
    rcases hdvd with hpq | hps
    · have hq : q.Prime := hs q (Finset.mem_insert_self q s)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      exact heq ▸ Finset.mem_insert_self q s
    · exact Finset.mem_insert_of_mem (ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hps)

private lemma localTypeAt_bF {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) (i : Fin 3) :
    (d.localTypeAt p).bF i = truncValNat p (d.M1.natAbs.factorization p) (d.qF i) := by
  fin_cases i <;> rfl

private lemma localTypeAt_fF {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) (i : Fin 3) :
    (d.localTypeAt p).fF i = truncValNat p (d.M1.natAbs.factorization p) (d.nF i) := by
  fin_cases i <;> rfl

private lemma pow_dvd_of_le_truncValNat {p e k : ℕ} (hp : p.Prime) {x : ℤ}
    (h : k ≤ truncValNat p e x) : (p : ℤ) ^ k ∣ x := by
  by_cases hx : x = 0
  · subst hx
    exact dvd_zero _
  · rw [truncValNat_of_ne_zero hx, le_min_iff] at h
    have hnat : p ^ k ∣ x.natAbs :=
      (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mpr h.2
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]

private lemma not_pow_succ_dvd_of_truncValNat_eq {p e k : ℕ} (hp : p.Prime) {x : ℤ}
    (h : truncValNat p e x = k) (hke : k < e) : ¬ (p : ℤ) ^ (k + 1) ∣ x := by
  have hx : x ≠ 0 := by
    intro h0
    subst h0
    rw [truncValNat_zero] at h
    omega
  rw [truncValNat_of_ne_zero hx] at h
  have hfac : x.natAbs.factorization p = k := by omega
  intro hdvd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
  have hle : k + 1 ≤ x.natAbs.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)).mp hdvd
  omega

private lemma FF_eq_pow_mul {S : BadPrimeSpec} {g0 p : ℕ} (hp : p ∈ S.primes) (i : Fin 3) :
    S.FF g0 i = p ^ ((S.tau p).fF i + (S.tau p).extra) * (g0 * S.FFPrimeTo p i) := by
  have h1 := S.FF_one_eq_mul_FFPrimeTo hp i
  rw [S.FF_eq, ← mul_assoc, mul_comm (p ^ _) g0, mul_assoc]
  congr 1
  simpa [S.FF_eq] using h1

private lemma not_dvd_g0_mul_FFPrimeTo {pair : Rank2Pair} (d : Rank2Datum pair)
    (hcop : Nat.Coprime d.g0 d.M1.natAbs) {p : ℕ} (hp : p.Prime)
    (hp_mem : p ∈ d.badPrimeSpec.primes) (i : Fin 3) :
    ¬ p ∣ d.g0 * d.badPrimeSpec.FFPrimeTo p i := by
  rw [d.badPrimeSpec_primes] at hp_mem
  have hp_M1 : p ∣ d.M1.natAbs := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp_mem).1).2.1
  have hp_g0 : ¬ p ∣ d.g0 := fun hg0 => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg0 hp_M1)
  have hp_F : ¬ p ∣ d.badPrimeSpec.FFPrimeTo p i := d.badPrimeSpec.not_dvd_FFPrimeTo hp i
  intro h
  exact (hp.dvd_mul.mp h).elim hp_g0 hp_F

private lemma intCast_zmod_ne_zero {p : ℕ} {x : ℤ} (h : ¬ (p : ℤ) ∣ x) : (x : ZMod p) ≠ 0 := by
  intro h0
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)

private lemma natCast_zmod_ne_zero {p n : ℕ} (h : ¬ p ∣ n) : (n : ZMod p) ≠ 0 := by
  intro h0
  apply h
  have h0' : ((n : ℤ) : ZMod p) = 0 := by simpa using h0
  exact Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp h0')

private lemma card_unit_cube_roots_prime {p : ℕ} (hp : p.Prime) (U : (ZMod p)ˣ) :
    Nat.card {x : (ZMod p)ˣ // x ^ 3 = U} ≤ 3 := by
  have aux : ∀ (q : ℕ), q = p ^ 1 → ∀ (V : (ZMod q)ˣ),
      Nat.card {x : (ZMod q)ˣ // x ^ 3 = V} ≤ 3 := by
    rintro _ rfl V
    exact (card_unit_cube_roots_prime_pow hp le_rfl V).1
  exact aux p (pow_one p).symm U

private lemma card_unit_shifted_cube_roots_prime {p : ℕ} (hp : p.Prime)
    (a b : (ZMod p)ˣ) :
    Nat.card {μ : (ZMod p)ˣ // ((a : ZMod p) * (μ : ZMod p)) ^ 3 = (b : ZMod p)} ≤ 3 := by
  let e : {μ : (ZMod p)ˣ // ((a : ZMod p) * (μ : ZMod p)) ^ 3 = (b : ZMod p)} ≃
      {x : (ZMod p)ˣ // x ^ 3 = b} :=
    { toFun := fun μ =>
        ⟨a * μ.1, Units.ext (by simpa [Units.val_pow_eq_pow_val, Units.val_mul] using μ.2)⟩
      invFun := fun x =>
        ⟨a⁻¹ * x.1, by
          have hx := congrArg Units.val x.2
          simp only [Units.val_pow_eq_pow_val] at hx
          simpa [← Units.val_mul, ← mul_assoc] using hx⟩
      left_inv := fun μ => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  rw [Nat.card_congr e]
  exact card_unit_cube_roots_prime hp b

private lemma perm_q_prod {pair : Rank2Pair} (d : Rank2Datum pair) {j k l : Fin 3}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    d.q2 * d.q3 * d.q4 = d.qF j * d.qF k * d.qF l := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try contradiction) <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Rank2Datum.qF_zero, Rank2Datum.qF_one, Rank2Datum.qF_two, Rank2Datum.qF] <;>
    ring

private lemma perm_n_prod {pair : Rank2Pair} (d : Rank2Datum pair) {j k l : Fin 3}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    d.n2 * d.n3 * d.n4 = d.nF j * d.nF k * d.nF l := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try contradiction) <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two, Rank2Datum.nF] <;>
    ring

private lemma perm_n_cube_q_sum {pair : Rank2Pair} (d : Rank2Datum pair) {j k l : Fin 3}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    d.n2 ^ 3 * d.q3 * d.q4 + d.n3 ^ 3 * d.q2 * d.q4 + d.n4 ^ 3 * d.q2 * d.q3 =
      d.nF j ^ 3 * d.qF k * d.qF l + d.nF k ^ 3 * d.qF j * d.qF l +
        d.nF l ^ 3 * d.qF j * d.qF k := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try contradiction) <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Rank2Datum.qF_zero, Rank2Datum.qF_one, Rank2Datum.qF_two, Rank2Datum.qF,
      Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two, Rank2Datum.nF] <;>
    ring

theorem extra_linear_cong_P1_P2D {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    (∀ p : ℕ, p.Prime → Odd p → p ∈ d.badPrimeSpec.primes → p ∣ d.badPrimeSpec.P1 →
      ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d.badPrimeSpec.tau p).bF j = 1 → (d.badPrimeSpec.tau p).fF j = 1 →
        (d.badPrimeSpec.tau p).bF k = 0 → (d.badPrimeSpec.tau p).bF l = 0 →
        (d.badPrimeSpec.tau p).fF k = 0 → (d.badPrimeSpec.tau p).fF l = 0 →
        ¬ ((p : ℤ) ∣ d.qF k * d.qF l * (d.badPrimeSpec.FF d.g0 k : ℤ) *
            (d.badPrimeSpec.FF d.g0 l : ℤ)) ∧
        Nat.card {μ : (ZMod p)ˣ //
          ((d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 k : ZMod p)⁻¹ *
            (μ : ZMod p)) ^ 3 = (d.qF l : ZMod p) * (d.qF k : ZMod p)⁻¹} ≤ 3 ∧
        ∃ μ : (ZMod p)ˣ,
          ((d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 k : ZMod p)⁻¹ *
            (μ : ZMod p)) ^ 3 = (d.qF l : ZMod p) * (d.qF k : ZMod p)⁻¹ ∧
          (d.uF l : ZMod p) = (μ : ZMod p) * (d.uF k : ZMod p)) ∧
    (∀ p : ℕ, p.Prime → Odd p → p ∈ d.badPrimeSpec.primes → p ∣ d.badPrimeSpec.P2D →
      ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d.badPrimeSpec.tau p).fF j = 1 →
        (d.badPrimeSpec.tau p).fF k = 1 →
        (d.badPrimeSpec.tau p).fF l = 2 →
        p ∣ d.badPrimeSpec.FF d.g0 j ∧
        p ∣ d.badPrimeSpec.FF d.g0 k ∧
        ¬ ((p : ℤ) ∣ d.qF j * d.qF k * ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ℤ) *
            ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ℤ)) ∧
        Nat.card {ν : (ZMod p)ˣ //
          (-((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
            ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ *
            (ν : ZMod p)) ^ 3 = (d.qF k : ZMod p) * (d.qF j : ZMod p)⁻¹} ≤ 3 ∧
        ∃ ν : (ZMod p)ˣ,
          (-((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
            ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ *
            (ν : ZMod p)) ^ 3 = (d.qF k : ZMod p) * (d.qF j : ZMod p)⁻¹ ∧
          (d.uF k : ZMod p) = (ν : ZMod p) * (d.uF j : ZMod p)) := by
  rcases bad_data_valid_and_local_factor d hd with
    ⟨_, _, _, hcop_g0, _, _, _, _, _, _, hFF_dvd, _⟩
  rcases datum_rational_formulas d hd with ⟨hu1_eq, hwF_eq, _⟩
  have hM1_ne : d.M1 ≠ 0 := hd.2.1
  have huF_mul : ∀ i : Fin 3, (d.badPrimeSpec.FF d.g0 i : ℤ) * d.uF i = d.nF i := fun i =>
    Int.mul_ediv_cancel' (hFF_dvd i)
  constructor
  · -- Part (1): Type P1 primes
    intro p hp _hodd hp_mem hp_P1 j k l hjk hjl hkl hbj hfj hbk hbl hfk hfl
    have : Fact p.Prime := ⟨hp⟩
    have hp_mem_P1 : p ∈ d.badPrimeSpec.primesP1 :=
      mem_of_prime_dvd_prod hp
        (fun q hq => d.badPrimeSpec.prime_of_mem_primes (Finset.mem_filter.mp hq).1) hp_P1
    have htype : IsTypeP1 p (d.badPrimeSpec.tau p) :=
      (d.badPrimeSpec.mem_primesP1_iff p).mp hp_mem_P1 |>.2
    rcases htype with ⟨_, he, ha, hextra, _⟩
    have htau : d.badPrimeSpec.tau p = d.localTypeAt p :=
      d.badPrimeSpec_tau (d.badPrimeSpec_primes ▸ hp_mem)
    have hM1_fac : d.M1.natAbs.factorization p = 1 := by
      simpa [htau, Rank2Datum.localTypeAt] using he
    have hM1_dvd : (p : ℤ) ∣ d.M1 := by
      have hnat : p ^ 1 ∣ d.M1.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1_ne)).mpr (by omega)
      simpa [← Int.natAbs_dvd_natAbs] using hnat
    have hM1_ndvd2 : ¬ (p : ℤ) ^ 2 ∣ d.M1 := by
      intro h2
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at h2
      have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1_ne)).mp h2
      omega
    have hv1_dvd : (p : ℤ) ∣ d.v1 := by
      have ht : truncValNat p 1 d.v1 = 1 := by
        simpa [htau, Rank2Datum.localTypeAt, hM1_fac] using ha
      simpa using pow_dvd_of_le_truncValNat hp (le_of_eq ht.symm)
    have hqj_dvd : (p : ℤ) ∣ d.qF j := by
      have ht : truncValNat p 1 (d.qF j) = 1 := by
        rw [htau, localTypeAt_bF, hM1_fac] at hbj; exact hbj
      simpa using pow_dvd_of_le_truncValNat hp (le_of_eq ht.symm)
    have hnj_dvd : (p : ℤ) ∣ d.nF j := by
      have ht : truncValNat p 1 (d.nF j) = 1 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfj; exact hfj
      simpa using pow_dvd_of_le_truncValNat hp (le_of_eq ht.symm)
    have hqk_ndvd : ¬ (p : ℤ) ∣ d.qF k := by
      have ht : truncValNat p 1 (d.qF k) = 0 := by
        rw [htau, localTypeAt_bF, hM1_fac] at hbk; exact hbk
      simpa using not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hql_ndvd : ¬ (p : ℤ) ∣ d.qF l := by
      have ht : truncValNat p 1 (d.qF l) = 0 := by
        rw [htau, localTypeAt_bF, hM1_fac] at hbl; exact hbl
      simpa using not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hnk_ndvd : ¬ (p : ℤ) ∣ d.nF k := by
      have ht : truncValNat p 1 (d.nF k) = 0 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfk; exact hfk
      simpa using not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hnl_ndvd : ¬ (p : ℤ) ∣ d.nF l := by
      have ht : truncValNat p 1 (d.nF l) = 0 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfl; exact hfl
      simpa using not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hFk_ndvd_nat : ¬ p ∣ d.badPrimeSpec.FF d.g0 k := by
      rw [FF_eq_pow_mul hp_mem k, hfk, hextra, add_zero, pow_zero, one_mul]
      exact not_dvd_g0_mul_FFPrimeTo d hcop_g0 hp hp_mem k
    have hFl_ndvd_nat : ¬ p ∣ d.badPrimeSpec.FF d.g0 l := by
      rw [FF_eq_pow_mul hp_mem l, hfl, hextra, add_zero, pow_zero, one_mul]
      exact not_dvd_g0_mul_FFPrimeTo d hcop_g0 hp hp_mem l
    have hFk_ndvd : ¬ (p : ℤ) ∣ (d.badPrimeSpec.FF d.g0 k : ℤ) :=
      fun h => hFk_ndvd_nat (Int.ofNat_dvd.mp h)
    have hFl_ndvd : ¬ (p : ℤ) ∣ (d.badPrimeSpec.FF d.g0 l : ℤ) :=
      fun h => hFl_ndvd_nat (Int.ofNat_dvd.mp h)
    have hqk_ne : (d.qF k : ZMod p) ≠ 0 := intCast_zmod_ne_zero hqk_ndvd
    have hql_ne : (d.qF l : ZMod p) ≠ 0 := intCast_zmod_ne_zero hql_ndvd
    have hnk_ne : (d.nF k : ZMod p) ≠ 0 := intCast_zmod_ne_zero hnk_ndvd
    have hnl_ne : (d.nF l : ZMod p) ≠ 0 := intCast_zmod_ne_zero hnl_ndvd
    have hFk_ne : (d.badPrimeSpec.FF d.g0 k : ZMod p) ≠ 0 := natCast_zmod_ne_zero hFk_ndvd_nat
    have hFl_ne : (d.badPrimeSpec.FF d.g0 l : ZMod p) ≠ 0 := natCast_zmod_ne_zero hFl_ndvd_nat
    refine ⟨?_, ?_, ?_⟩
    · exact int_not_dvd_mul hp
        (int_not_dvd_mul hp (int_not_dvd_mul hp hqk_ndvd hql_ndvd) hFk_ndvd) hFl_ndvd
    · let a : (ZMod p)ˣ := Units.mk0 _ hFl_ne * (Units.mk0 _ hFk_ne)⁻¹
      let b : (ZMod p)ˣ := Units.mk0 _ hql_ne * (Units.mk0 _ hqk_ne)⁻¹
      have ha_val : (a : ZMod p) =
          (d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 k : ZMod p)⁻¹ := by
        simp [a, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      have hb_val : (b : ZMod p) = (d.qF l : ZMod p) * (d.qF k : ZMod p)⁻¹ := by
        simp [b, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      simpa only [ha_val, hb_val] using card_unit_shifted_cube_roots_prime hp a b
    · rcases hM1_dvd with ⟨M1', hM1_eq⟩
      rcases hv1_dvd with ⟨V1, hv1_eq⟩
      rcases hqj_dvd with ⟨Qj, hqj_eq⟩
      rcases hnj_dvd with ⟨Xj, hnj_eq⟩
      have hq_prod := perm_q_prod d hjk hjl hkl
      have hn_prod := perm_n_prod d hjk hjl hkl
      have hn_prod3 : 3 * d.n2 * d.n3 * d.n4 = 3 * (d.nF j * d.nF k * d.nF l) := by
        linear_combination 3 * hn_prod
      have hQj_ndvd : ¬ (p : ℤ) ∣ Qj := by
        rintro ⟨Qj', rfl⟩
        apply hM1_ndvd2
        refine ⟨Qj' * d.qF k * d.qF l - (p : ℤ) * V1 ^ 3, ?_⟩
        have hM1_def : d.M1 = d.qF j * d.qF k * d.qF l - d.v1 ^ 3 := by
          rw [Rank2Datum.M1, hq_prod]
        rw [hM1_def, hqj_eq, hv1_eq]
        ring
      have hwk := hwF_eq k j l hjk.symm hkl hjl
      rw [hq_prod, hn_prod3, hM1_eq, hv1_eq, hqj_eq, hnj_eq] at hwk
      have hp2_dvd : (p : ℤ) ^ 2 ∣
          (p : ℤ) * (Qj * d.qF k * (d.qF k * d.nF l ^ 3 - d.qF l * d.nF k ^ 3)) := by
        refine ⟨M1' ^ 2 * d.wF k -
          (2 * (p : ℤ) * d.nF k ^ 3 * V1 ^ 3 -
            3 * (p : ℤ) * Xj * d.nF k * d.nF l * d.qF k * V1 ^ 2 +
            (p : ℤ) * d.qF k ^ 2 * Xj ^ 3 * d.qF l), ?_⟩
        linear_combination -hwk
      have hp_dvd_prod : (p : ℤ) ∣ Qj * d.qF k * (d.qF k * d.nF l ^ 3 - d.qF l * d.nF k ^ 3) := by
        have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [sq] at hp2_dvd
        exact (mul_dvd_mul_iff_left hp_ne).mp hp2_dvd
      have hp_dvd_diff : (p : ℤ) ∣ d.qF k * d.nF l ^ 3 - d.qF l * d.nF k ^ 3 :=
        int_dvd_of_dvd_mul_left hp (int_not_dvd_mul hp hQj_ndvd hqk_ndvd) hp_dvd_prod
      have hcong :
          (d.qF k : ZMod p) * (d.nF l : ZMod p) ^ 3 = (d.qF l : ZMod p) * (d.nF k : ZMod p) ^ 3 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_diff
        push_cast at h0
        exact sub_eq_zero.mp h0
      let μ : (ZMod p)ˣ :=
        Units.mk0 _ hFk_ne * (Units.mk0 _ hFl_ne)⁻¹ *
          Units.mk0 _ hnl_ne * (Units.mk0 _ hnk_ne)⁻¹
      have hμ_val : (μ : ZMod p) =
          (d.badPrimeSpec.FF d.g0 k : ZMod p) * (d.badPrimeSpec.FF d.g0 l : ZMod p)⁻¹ *
            (d.nF l : ZMod p) * (d.nF k : ZMod p)⁻¹ := by
        simp [μ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      refine ⟨μ, ?_, ?_⟩
      · have hcancel :
            (d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 k : ZMod p)⁻¹ *
              (μ : ZMod p) = (d.nF l : ZMod p) * (d.nF k : ZMod p)⁻¹ := by
          rw [hμ_val]
          calc (d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 k : ZMod p)⁻¹ *
                ((d.badPrimeSpec.FF d.g0 k : ZMod p) * (d.badPrimeSpec.FF d.g0 l : ZMod p)⁻¹ *
                  (d.nF l : ZMod p) * (d.nF k : ZMod p)⁻¹)
              = ((d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 l : ZMod p)⁻¹) *
                  ((d.badPrimeSpec.FF d.g0 k : ZMod p)⁻¹ * (d.badPrimeSpec.FF d.g0 k : ZMod p)) *
                  (d.nF l : ZMod p) * (d.nF k : ZMod p)⁻¹ := by ring
            _ = (d.nF l : ZMod p) * (d.nF k : ZMod p)⁻¹ := by
                rw [mul_inv_cancel₀ hFl_ne, inv_mul_cancel₀ hFk_ne]
                ring
        rw [hcancel, mul_pow, inv_pow]
        have hnk3_ne : (d.nF k : ZMod p) ^ 3 ≠ 0 := pow_ne_zero 3 hnk_ne
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hnk3_ne hqk_ne]
        linear_combination hcong
      · rw [hμ_val]
        have hul : (d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.uF l : ZMod p) = (d.nF l : ZMod p) := by
          simpa only [Int.cast_mul, Int.cast_natCast] using
            congrArg (Int.cast : ℤ → ZMod p) (huF_mul l)
        have huk : (d.badPrimeSpec.FF d.g0 k : ZMod p) * (d.uF k : ZMod p) = (d.nF k : ZMod p) := by
          simpa only [Int.cast_mul, Int.cast_natCast] using
            congrArg (Int.cast : ℤ → ZMod p) (huF_mul k)
        apply mul_left_cancel₀ hFl_ne
        rw [hul]
        calc (d.nF l : ZMod p)
            = ((d.badPrimeSpec.FF d.g0 l : ZMod p) * (d.badPrimeSpec.FF d.g0 l : ZMod p)⁻¹) *
                (d.nF l : ZMod p) *
                ((d.nF k : ZMod p)⁻¹ *
                  ((d.badPrimeSpec.FF d.g0 k : ZMod p) * (d.uF k : ZMod p))) := by
                rw [mul_inv_cancel₀ hFl_ne, one_mul, huk, inv_mul_cancel₀ hnk_ne, mul_one]
          _ = (d.badPrimeSpec.FF d.g0 l : ZMod p) *
                ((d.badPrimeSpec.FF d.g0 k : ZMod p) * (d.badPrimeSpec.FF d.g0 l : ZMod p)⁻¹ *
                  (d.nF l : ZMod p) * (d.nF k : ZMod p)⁻¹ * (d.uF k : ZMod p)) := by ring
  · -- Part (2): Type P2D primes
    intro p hp _hodd hp_mem hp_P2D j k l hjk hjl hkl hfj hfk hfl
    have : Fact p.Prime := ⟨hp⟩
    have hp_mem_P2D : p ∈ d.badPrimeSpec.primesP2D :=
      mem_of_prime_dvd_prod hp
        (fun q hq => d.badPrimeSpec.prime_of_mem_primes (Finset.mem_filter.mp hq).1) hp_P2D
    have htype : IsTypeP2D p (d.badPrimeSpec.tau p) :=
      (d.badPrimeSpec.mem_primesP2D_iff p).mp hp_mem_P2D |>.2
    rcases htype with ⟨_, he, ha, hextra, hb2, hb3, hb4, _⟩
    have hb_all : ∀ i : Fin 3, (d.badPrimeSpec.tau p).bF i = 0 := by
      intro i
      fin_cases i
      · exact hb2
      · exact hb3
      · exact hb4
    have htau : d.badPrimeSpec.tau p = d.localTypeAt p :=
      d.badPrimeSpec_tau (d.badPrimeSpec_primes ▸ hp_mem)
    have hM1_fac : d.M1.natAbs.factorization p = 2 := by
      simpa [htau, Rank2Datum.localTypeAt] using he
    have hM1_dvd2 : (p : ℤ) ^ 2 ∣ d.M1 := by
      have hnat : p ^ 2 ∣ d.M1.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1_ne)).mpr (by omega)
      rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    have hv1_ndvd : ¬ (p : ℤ) ∣ d.v1 := by
      have ht : truncValNat p 2 d.v1 = 0 := by
        simpa [htau, Rank2Datum.localTypeAt, hM1_fac] using ha
      simpa using not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hq_ndvd : ∀ i : Fin 3, ¬ (p : ℤ) ∣ d.qF i := by
      intro i
      have ht : truncValNat p 2 (d.qF i) = 0 := by
        have hbi := hb_all i
        rw [htau, localTypeAt_bF, hM1_fac] at hbi
        exact hbi
      simpa using not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hqj_ndvd : ¬ (p : ℤ) ∣ d.qF j := hq_ndvd j
    have hqk_ndvd : ¬ (p : ℤ) ∣ d.qF k := hq_ndvd k
    have hql_ndvd : ¬ (p : ℤ) ∣ d.qF l := hq_ndvd l
    have hnj_dvd : (p : ℤ) ∣ d.nF j := by
      have ht : truncValNat p 2 (d.nF j) = 1 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfj; exact hfj
      simpa using pow_dvd_of_le_truncValNat hp (le_of_eq ht.symm)
    have hnj_ndvd2 : ¬ (p : ℤ) ^ 2 ∣ d.nF j := by
      have ht : truncValNat p 2 (d.nF j) = 1 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfj; exact hfj
      exact not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hnk_dvd : (p : ℤ) ∣ d.nF k := by
      have ht : truncValNat p 2 (d.nF k) = 1 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfk; exact hfk
      simpa using pow_dvd_of_le_truncValNat hp (le_of_eq ht.symm)
    have hnk_ndvd2 : ¬ (p : ℤ) ^ 2 ∣ d.nF k := by
      have ht : truncValNat p 2 (d.nF k) = 1 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfk; exact hfk
      exact not_pow_succ_dvd_of_truncValNat_eq hp ht (by omega)
    have hnl_dvd2 : (p : ℤ) ^ 2 ∣ d.nF l := by
      have ht : truncValNat p 2 (d.nF l) = 2 := by
        rw [htau, localTypeAt_fF, hM1_fac] at hfl; exact hfl
      exact pow_dvd_of_le_truncValNat hp (le_of_eq ht.symm)
    have hFj_prod : d.badPrimeSpec.FF d.g0 j = p * (d.g0 * d.badPrimeSpec.FFPrimeTo p j) := by
      rw [FF_eq_pow_mul hp_mem j, hfj, hextra, add_zero, pow_one]
    have hFk_prod : d.badPrimeSpec.FF d.g0 k = p * (d.g0 * d.badPrimeSpec.FFPrimeTo p k) := by
      rw [FF_eq_pow_mul hp_mem k, hfk, hextra, add_zero, pow_one]
    have hFj_dvd : p ∣ d.badPrimeSpec.FF d.g0 j := ⟨_, hFj_prod⟩
    have hFk_dvd : p ∣ d.badPrimeSpec.FF d.g0 k := ⟨_, hFk_prod⟩
    have hFj_div : d.badPrimeSpec.FF d.g0 j / p = d.g0 * d.badPrimeSpec.FFPrimeTo p j := by
      rw [hFj_prod, Nat.mul_div_cancel_left _ hp.pos]
    have hFk_div : d.badPrimeSpec.FF d.g0 k / p = d.g0 * d.badPrimeSpec.FFPrimeTo p k := by
      rw [hFk_prod, Nat.mul_div_cancel_left _ hp.pos]
    have hFj'_ndvd_nat : ¬ p ∣ d.badPrimeSpec.FF d.g0 j / p := by
      rw [hFj_div]
      exact not_dvd_g0_mul_FFPrimeTo d hcop_g0 hp hp_mem j
    have hFk'_ndvd_nat : ¬ p ∣ d.badPrimeSpec.FF d.g0 k / p := by
      rw [hFk_div]
      exact not_dvd_g0_mul_FFPrimeTo d hcop_g0 hp hp_mem k
    have hFj'_ndvd : ¬ (p : ℤ) ∣ ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ℤ) :=
      fun h => hFj'_ndvd_nat (Int.ofNat_dvd.mp h)
    have hFk'_ndvd : ¬ (p : ℤ) ∣ ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ℤ) :=
      fun h => hFk'_ndvd_nat (Int.ofNat_dvd.mp h)
    have hqj_ne : (d.qF j : ZMod p) ≠ 0 := intCast_zmod_ne_zero hqj_ndvd
    have hqk_ne : (d.qF k : ZMod p) ≠ 0 := intCast_zmod_ne_zero hqk_ndvd
    have hFj'_ne : ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p) ≠ 0 :=
      natCast_zmod_ne_zero hFj'_ndvd_nat
    have hFk'_ne : ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) ≠ 0 :=
      natCast_zmod_ne_zero hFk'_ndvd_nat
    refine ⟨hFj_dvd, hFk_dvd, ?_, ?_, ?_⟩
    · exact int_not_dvd_mul hp
        (int_not_dvd_mul hp (int_not_dvd_mul hp hqj_ndvd hqk_ndvd) hFj'_ndvd) hFk'_ndvd
    · have ha_ne :
          -((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
            ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hFk'_ne) (inv_ne_zero hFj'_ne)
      let a : (ZMod p)ˣ := Units.mk0 _ ha_ne
      let b : (ZMod p)ˣ := Units.mk0 _ hqk_ne * (Units.mk0 _ hqj_ne)⁻¹
      have ha_val : (a : ZMod p) =
          -((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
            ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ := Units.val_mk0 _
      have hb_val : (b : ZMod p) = (d.qF k : ZMod p) * (d.qF j : ZMod p)⁻¹ := by
        simp [b, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      simpa only [ha_val, hb_val] using card_unit_shifted_cube_roots_prime hp a b
    · rcases hM1_dvd2 with ⟨M1', hM1_eq⟩
      rcases hnj_dvd with ⟨Xj, hnj_eq⟩
      rcases hnk_dvd with ⟨Xk, hnk_eq⟩
      rcases hnl_dvd2 with ⟨Xl, hnl_eq⟩
      have hXj_ndvd : ¬ (p : ℤ) ∣ Xj := by
        rintro ⟨Xj', rfl⟩
        apply hnj_ndvd2
        refine ⟨Xj', ?_⟩
        rw [hnj_eq]
        ring
      have hXk_ndvd : ¬ (p : ℤ) ∣ Xk := by
        rintro ⟨Xk', rfl⟩
        apply hnk_ndvd2
        refine ⟨Xk', ?_⟩
        rw [hnk_eq]
        ring
      have hXj_ne : (Xj : ZMod p) ≠ 0 := intCast_zmod_ne_zero hXj_ndvd
      have hXk_ne : (Xk : ZMod p) ≠ 0 := intCast_zmod_ne_zero hXk_ndvd
      have hu1 := hu1_eq
      rw [perm_n_cube_q_sum d hjk hjl hkl, perm_n_prod d hjk hjl hkl,
        hM1_eq, hnj_eq, hnk_eq, hnl_eq] at hu1
      have hp4_dvd : (p : ℤ) ^ 4 ∣
          (p : ℤ) ^ 3 * (d.v1 * d.qF l * (d.qF k * Xj ^ 3 + d.qF j * Xk ^ 3)) := by
        refine ⟨M1' ^ 2 * d.u1 -
          ((p : ℤ) ^ 2 * d.v1 * Xl ^ 3 * d.qF j * d.qF k -
            Xj * Xk * Xl * (2 * d.q2 * d.q3 * d.q4 + d.v1 ^ 3)), ?_⟩
        linear_combination -hu1
      have hp_dvd_prod : (p : ℤ) ∣ d.v1 * d.qF l * (d.qF k * Xj ^ 3 + d.qF j * Xk ^ 3) := by
        have hp3_ne : (p : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hp4_eq : (p : ℤ) ^ 4 = (p : ℤ) ^ 3 * (p : ℤ) := by ring
        rw [hp4_eq] at hp4_dvd
        exact (mul_dvd_mul_iff_left hp3_ne).mp hp4_dvd
      have hp_dvd_sum : (p : ℤ) ∣ d.qF k * Xj ^ 3 + d.qF j * Xk ^ 3 :=
        int_dvd_of_dvd_mul_left hp (int_not_dvd_mul hp hv1_ndvd hql_ndvd) hp_dvd_prod
      have hcong :
          (d.qF k : ZMod p) * (Xj : ZMod p) ^ 3 + (d.qF j : ZMod p) * (Xk : ZMod p) ^ 3 = 0 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_sum
        push_cast at h0
        exact h0
      let ν : (ZMod p)ˣ :=
        Units.mk0 _ hFj'_ne * (Units.mk0 _ hFk'_ne)⁻¹ *
          Units.mk0 _ hXk_ne * (Units.mk0 _ hXj_ne)⁻¹
      have hν_val : (ν : ZMod p) =
          ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p) *
            ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p)⁻¹ *
            (Xk : ZMod p) * (Xj : ZMod p)⁻¹ := by
        simp [ν, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      refine ⟨ν, ?_, ?_⟩
      · have hcancel :
            -((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
              ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ * (ν : ZMod p) =
              -(Xk : ZMod p) * (Xj : ZMod p)⁻¹ := by
          rw [hν_val]
          calc -((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
                ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ *
                (((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p) *
                  ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p)⁻¹ *
                  (Xk : ZMod p) * (Xj : ZMod p)⁻¹)
              = -(((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
                  ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p)⁻¹) *
                  (((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)⁻¹ *
                  ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p)) *
                  (Xk : ZMod p) * (Xj : ZMod p)⁻¹ := by ring
            _ = -(Xk : ZMod p) * (Xj : ZMod p)⁻¹ := by
                rw [mul_inv_cancel₀ hFk'_ne, inv_mul_cancel₀ hFj'_ne]
                ring
        rw [hcancel, mul_pow, inv_pow]
        have hXj3_ne : (Xj : ZMod p) ^ 3 ≠ 0 := pow_ne_zero 3 hXj_ne
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hXj3_ne hqj_ne]
        linear_combination -hcong
      · rw [hν_val]
        have huj : ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p) * (d.uF j : ZMod p) =
            (Xj : ZMod p) := by
          have hz : ((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ℤ) * d.uF j = Xj := by
            apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
            calc (p : ℤ) * (((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ℤ) * d.uF j)
                = ((p * (d.badPrimeSpec.FF d.g0 j / p) : ℕ) : ℤ) * d.uF j := by
                    push_cast; ring
              _ = (d.badPrimeSpec.FF d.g0 j : ℤ) * d.uF j := by
                    rw [Nat.mul_div_cancel' hFj_dvd]
              _ = d.nF j := huF_mul j
              _ = (p : ℤ) * Xj := hnj_eq
          simpa only [Int.cast_mul, Int.cast_natCast] using
            congrArg (Int.cast : ℤ → ZMod p) hz
        have huk : ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) * (d.uF k : ZMod p) =
            (Xk : ZMod p) := by
          have hz : ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ℤ) * d.uF k = Xk := by
            apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
            calc (p : ℤ) * (((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ℤ) * d.uF k)
                = ((p * (d.badPrimeSpec.FF d.g0 k / p) : ℕ) : ℤ) * d.uF k := by
                    push_cast; ring
              _ = (d.badPrimeSpec.FF d.g0 k : ℤ) * d.uF k := by
                    rw [Nat.mul_div_cancel' hFk_dvd]
              _ = d.nF k := huF_mul k
              _ = (p : ℤ) * Xk := hnk_eq
          simpa only [Int.cast_mul, Int.cast_natCast] using
            congrArg (Int.cast : ℤ → ZMod p) hz
        apply mul_left_cancel₀ hFk'_ne
        rw [huk]
        calc (Xk : ZMod p)
            = (((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
                ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p)⁻¹) *
                (Xk : ZMod p) *
                ((Xj : ZMod p)⁻¹ *
                  (((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p) * (d.uF j : ZMod p))) := by
                rw [mul_inv_cancel₀ hFk'_ne, one_mul, huj, inv_mul_cancel₀ hXj_ne, mul_one]
          _ = ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p) *
                (((d.badPrimeSpec.FF d.g0 j / p : ℕ) : ZMod p) *
                  ((d.badPrimeSpec.FF d.g0 k / p : ℕ) : ZMod p)⁻¹ *
                  (Xk : ZMod p) * (Xj : ZMod p)⁻¹ * (d.uF j : ZMod p)) := by ring

end Cl3SecondMoment
end
