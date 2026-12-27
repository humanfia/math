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
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.L3_7
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma int_pow_dvd_iff_le_factorization {p k : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    (p : ℤ) ^ k ∣ x ↔ k ≤ x.natAbs.factorization p := by
  rw [← Nat.cast_pow, Int.natCast_dvd,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]

private lemma int_ultrametric {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxyz : x - y = z) :
    min (x.natAbs.factorization p) (y.natAbs.factorization p) ≤ z.natAbs.factorization p ∧
    (min (x.natAbs.factorization p) (y.natAbs.factorization p) < z.natAbs.factorization p →
      x.natAbs.factorization p = y.natAbs.factorization p) := by
  have h1 : min (x.natAbs.factorization p) (y.natAbs.factorization p) ≤
      z.natAbs.factorization p := by
    rw [← int_pow_dvd_iff_le_factorization hp hz, ← hxyz]
    exact dvd_sub
      ((int_pow_dvd_iff_le_factorization hp hx).mpr (min_le_left _ _))
      ((int_pow_dvd_iff_le_factorization hp hy).mpr (min_le_right _ _))
  have h2 : min (x.natAbs.factorization p) (z.natAbs.factorization p) ≤
      y.natAbs.factorization p := by
    have hxz : x - z = y := by omega
    rw [← int_pow_dvd_iff_le_factorization hp hy, ← hxz]
    exact dvd_sub
      ((int_pow_dvd_iff_le_factorization hp hx).mpr (min_le_left _ _))
      ((int_pow_dvd_iff_le_factorization hp hz).mpr (min_le_right _ _))
  have h3 : min (y.natAbs.factorization p) (z.natAbs.factorization p) ≤
      x.natAbs.factorization p := by
    have hyz : y + z = x := by omega
    rw [← int_pow_dvd_iff_le_factorization hp hx, ← hyz]
    exact dvd_add
      ((int_pow_dvd_iff_le_factorization hp hy).mpr (min_le_left _ _))
      ((int_pow_dvd_iff_le_factorization hp hz).mpr (min_le_right _ _))
  exact ⟨h1, fun hlt => by omega⟩

private lemma factorization_gcd_apply {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  have hgcd : Nat.gcd a b ≠ 0 := fun h => ha (Nat.gcd_eq_zero_iff.mp h).1
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [← hp.pow_dvd_iff_le_factorization ha]
      exact ((hp.pow_dvd_iff_le_factorization hgcd).mpr le_rfl).trans (Nat.gcd_dvd_left a b)
    · rw [← hp.pow_dvd_iff_le_factorization hb]
      exact ((hp.pow_dvd_iff_le_factorization hgcd).mpr le_rfl).trans (Nat.gcd_dvd_right a b)
  · rw [← hp.pow_dvd_iff_le_factorization hgcd]
    exact Nat.dvd_gcd
      ((hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left _ _))
      ((hp.pow_dvd_iff_le_factorization hb).mpr (min_le_right _ _))

private lemma factorization_lcm_apply {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
  have hgcd : Nat.gcd a b ≠ 0 := fun h => ha (Nat.gcd_eq_zero_iff.mp h).1
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hmul := congrArg (fun n => n.factorization p) (Nat.gcd_mul_lcm a b)
  rw [Nat.factorization_mul hgcd hlcm, Nat.factorization_mul ha hb,
    Finsupp.add_apply, Finsupp.add_apply, factorization_gcd_apply hp ha hb] at hmul
  omega

private lemma factorization_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := by
  have hne : ∀ q ∈ S, q ^ f q ≠ 0 := fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  calc ∑ q ∈ S, (q ^ f q).factorization p
      = ∑ q ∈ S, if q = p then f q else 0 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hS q hq).factorization, Finsupp.single_apply]
        split_ifs <;> simp
    _ = if p ∈ S then f p else 0 := by
        simp

private lemma nat_eq_of_factorization_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → a.factorization p = b.factorization p) : a = b := by
  have hf : a.factorization = b.factorization := by
    ext p
    by_cases hp : p.Prime
    · exact h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime a hp,
          Nat.factorization_eq_zero_of_not_prime b hp]
  rw [← Nat.prod_factorization_pow_eq_self ha, ← Nat.prod_factorization_pow_eq_self hb, hf]

private lemma coprime_of_not_prime_dvd {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b) : Nat.Coprime a b := by
  by_contra hnc
  have hgcd : Nat.gcd a b ≠ 1 := hnc
  have hp : (Nat.gcd a b).minFac.Prime := Nat.minFac_prime hgcd
  have hpdvd : (Nat.gcd a b).minFac ∣ Nat.gcd a b := Nat.minFac_dvd _
  exact h _ hp (hpdvd.trans (Nat.gcd_dvd_left a b)) (hpdvd.trans (Nat.gcd_dvd_right a b))

private lemma valid_cond1_arith {e va vb2 vb3 vb4 : ℕ}
    (hle : min (vb2 + vb3 + vb4) (3 * va) ≤ e)
    (heq : min (vb2 + vb3 + vb4) (3 * va) < e → vb2 + vb3 + vb4 = 3 * va) :
    min (3 * min e va) (min e vb2 + min e vb3 + min e vb4) ≤ e ∧
    (min (3 * min e va) (min e vb2 + min e vb3 + min e vb4) < e →
      3 * min e va = min e vb2 + min e vb3 + min e vb4) := by
  omega

private lemma valid_cond2_arith {e va vbj vfj vfk vfl vy : ℕ}
    (heq : min (vbj + vfk + vfl) (va + 2 * vfj) < vy + e →
      vbj + vfk + vfl = va + 2 * vfj)
    (hlt : min (min e vbj + min e vfk + min e vfl) (min e va + 2 * min e vfj) < e) :
    min e vbj + min e vfk + min e vfl = min e va + 2 * min e vfj := by
  omega

private lemma valid_extra_arith {e vn2 vn3 vn4 : ℕ}
    (hpos : 0 < min vn2 (min vn3 vn4) - e) :
    min e vn2 = e ∧ min e vn3 = e ∧ min e vn4 = e := by
  omega

private lemma valid_odd_arith {va vb2 vb3 vb4 : ℕ}
    (ha : min 1 va = 0) (hb : min 1 vb2 + min 1 vb3 + min 1 vb4 = 0) :
    va = 0 ∧ vb2 = 0 ∧ vb3 = 0 ∧ vb4 = 0 := by
  omega

private lemma datum_nF_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    (i : Fin 3) : d.nF i ≠ 0 := by
  have hn := hd.2.2
  have hn2 : d.n2 ≠ 0 := fun h => hn (by simp [h])
  have hn3 : d.n3 ≠ 0 := fun h => hn (by simp [h])
  have hn4 : d.n4 ≠ 0 := fun h => hn (by simp [h])
  fin_cases i
  · exact hn2
  · exact hn3
  · exact hn4

private lemma datum_yF_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (i : Fin 3) :
    d.yF i ≠ 0 := by
  fin_cases i
  · exact Nat.ne_of_gt (lt_trans zero_lt_one d.hy2_gt)
  · exact Nat.ne_of_gt (lt_trans zero_lt_one d.hy3_gt)
  · exact Nat.ne_of_gt (lt_trans zero_lt_one d.hy4_gt)

private lemma datum_g_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.g ≠ 0 := by
  have hn2 : d.n2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (datum_nF_ne_zero d hd 0)
  unfold Rank2Datum.g
  intro h
  exact hn2 (Nat.gcd_eq_zero_iff.mp h).1

private lemma datum_g_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} (hp : p.Prime) :
    d.g.factorization p =
      min (d.n2.natAbs.factorization p)
        (min (d.n3.natAbs.factorization p) (d.n4.natAbs.factorization p)) := by
  have hn2 : d.n2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (datum_nF_ne_zero d hd 0)
  have hn3 : d.n3.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (datum_nF_ne_zero d hd 1)
  have hn4 : d.n4.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (datum_nF_ne_zero d hd 2)
  have h34 : Nat.gcd d.n3.natAbs d.n4.natAbs ≠ 0 :=
    fun h => hn3 (Nat.gcd_eq_zero_iff.mp h).1
  unfold Rank2Datum.g
  rw [factorization_gcd_apply hp hn2 h34, factorization_gcd_apply hp hn3 hn4]

private lemma datum_Mgood_eq_prod {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.Mgood = ∏ p ∈ d.good1Primes, p := by
  have hM1 : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd.2.1
  have hfac_prod :
      ∏ p ∈ d.M1.natAbs.primeFactors, p ^ (d.M1.natAbs.factorization p) = d.M1.natAbs := by
    have h := Nat.prod_factorization_pow_eq_self hM1
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    d.M1.natAbs.primeFactors (fun p : ℕ => d.IsGood1Prime p)
    (fun p : ℕ => p ^ (d.M1.natAbs.factorization p))
  rw [hfac_prod] at hsplit
  have hgood_eq :
      ∏ p ∈ d.good1Primes, p ^ (d.M1.natAbs.factorization p) = ∏ p ∈ d.good1Primes, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hgp : d.IsGood1Prime p := (d.mem_good1Primes_iff p).mp hp
    have h1 : d.M1.natAbs.factorization p = 1 := ((d.isGood1Prime_iff p).mp hgp).2.2.2.1
    rw [h1, pow_one]
  have hbad_eq :
      ∏ p ∈ d.badPrimes, p ^ (d.M1.natAbs.factorization p) = d.Mbad := by
    unfold Rank2Datum.Mbad BadPrimeSpec.Mbad
    rw [d.badPrimeSpec_primes]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [d.badPrimeSpec_tau hp]
    rfl
  change (∏ p ∈ d.good1Primes, p ^ (d.M1.natAbs.factorization p)) *
      (∏ p ∈ d.badPrimes, p ^ (d.M1.natAbs.factorization p)) = d.M1.natAbs at hsplit
  rw [hgood_eq, hbad_eq] at hsplit
  unfold Rank2Datum.Mgood BadPrimeSpec.Mgood
  rw [← hsplit]
  exact Nat.mul_div_cancel _ d.badPrimeSpec.Mbad_pos

private lemma datum_Mgood_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.Mgood ≠ 0 := by
  rw [datum_Mgood_eq_prod d hd, Finset.prod_ne_zero_iff]
  intro p hp
  exact ((d.isGood1Prime_iff p).mp ((d.mem_good1Primes_iff p).mp hp)).1.ne_zero

private lemma datum_Mgood_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    (p : ℕ) :
    d.Mgood.factorization p = if p ∈ d.good1Primes then 1 else 0 := by
  rw [datum_Mgood_eq_prod d hd]
  have hpow : (∏ q ∈ d.good1Primes, q) = ∏ q ∈ d.good1Primes, q ^ (1 : ℕ) := by
    simp
  rw [hpow]
  exact factorization_prod_prime_pow d.good1Primes (fun _ => 1)
    (fun q hq => ((d.isGood1Prime_iff q).mp ((d.mem_good1Primes_iff q).mp hq)).1) p

private lemma datum_prime_dvd_Mgood_iff {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} (hp : p.Prime) :
    p ∣ d.Mgood ↔ p ∈ d.good1Primes := by
  have hne := datum_Mgood_ne_zero d hd
  have h1 := hp.pow_dvd_iff_le_factorization (k := 1) hne
  rw [pow_one, datum_Mgood_factorization d hd p] at h1
  rw [h1]
  split_ifs with h <;> simp [h]

private lemma datum_g0_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} (hp : p.Prime) :
    d.g0.factorization p = if (p : ℤ) ∣ d.M1 then 0 else d.g.factorization p := by
  unfold Rank2Datum.g0
  rw [factorization_prod_prime_pow _ _
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1) p]
  by_cases hM : (p : ℤ) ∣ d.M1
  · have hnot : p ∉ d.g.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ d.M1)) := by
      simp [hM]
    rw [if_neg hnot, if_pos hM]
  · rw [if_neg hM]
    by_cases hgp : p ∣ d.g
    · have hmem : p ∈ d.g.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ d.M1)) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hgp, datum_g_ne_zero d hd⟩, hM⟩
      rw [if_pos hmem]
    · have hnot : p ∉ d.g.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ d.M1)) := by
        intro h
        exact hgp (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1
      rw [if_neg hnot, Nat.factorization_eq_zero_of_not_dvd hgp]

private lemma datum_FF_factorization {pair : Rank2Pair} (d : Rank2Datum pair)
    (i : Fin 3) (p : ℕ) :
    (d.FF i).factorization p =
      d.g0.factorization p +
        if p ∈ d.badPrimes then (d.localTypeAt p).fF i + (d.localTypeAt p).extra else 0 := by
  have hEq : d.FF i =
      d.g0 * ∏ q ∈ d.badPrimes, q ^ ((d.localTypeAt q).fF i + (d.localTypeAt q).extra) := by
    change d.badPrimeSpec.FF d.g0 i = _
    rw [d.badPrimeSpec.FF_eq d.g0 i, d.badPrimeSpec_primes]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [d.badPrimeSpec_tau hq]
  have hg0 : d.g0 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one d.g0_pos)
  have hbad_prime : ∀ q ∈ d.badPrimes, q.Prime := fun q hq =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  have hprod_ne : (∏ q ∈ d.badPrimes,
      q ^ ((d.localTypeAt q).fF i + (d.localTypeAt q).extra)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun q hq => pow_ne_zero _ (hbad_prime q hq).ne_zero
  rw [hEq, Nat.factorization_mul hg0 hprod_ne, Finsupp.add_apply,
    factorization_prod_prime_pow d.badPrimes _ hbad_prime p]

private lemma datum_Mmid_ne_zero {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg) :
    d.Mmid ≠ 0 := by
  unfold Rank2Datum.Mmid BadPrimeSpec.Mmid
  refine mul_ne_zero (datum_Mgood_ne_zero d hd) ?_
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (d.badPrimeSpec.prime_of_mem_primes hp).ne_zero

private lemma datum_Mmid_factorization {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    (p : ℕ) :
    d.Mmid.factorization p =
      d.Mgood.factorization p +
        if p ∈ d.badPrimes then (d.localTypeAt p).eMid else 0 := by
  have hEq : d.Mmid = d.Mgood * ∏ q ∈ d.badPrimes, q ^ (d.localTypeAt q).eMid := by
    unfold Rank2Datum.Mmid BadPrimeSpec.Mmid
    rw [d.badPrimeSpec_primes]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [d.badPrimeSpec_tau hq]
  have hbad_prime : ∀ q ∈ d.badPrimes, q.Prime := fun q hq =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  have hprod_ne : (∏ q ∈ d.badPrimes, q ^ (d.localTypeAt q).eMid) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun q hq => pow_ne_zero _ (hbad_prime q hq).ne_zero
  rw [hEq, Nat.factorization_mul (datum_Mgood_ne_zero d hd) hprod_ne, Finsupp.add_apply,
    factorization_prod_prime_pow d.badPrimes _ hbad_prime p]

private lemma datum_badPrimeSpec_isValid {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.IsNondeg) : d.badPrimeSpec.IsValid := by
  intro p hp_mem
  rw [d.badPrimeSpec_primes] at hp_mem
  rw [d.badPrimeSpec_tau hp_mem]
  have hv1 : d.v1 ≠ 0 := by have := hd.1; omega
  have hM1 : d.M1 ≠ 0 := hd.2.1
  have hq2 : d.q2 ≠ 0 := (datum_q_ne_zero_and_gcd d 0).1
  have hq3 : d.q3 ≠ 0 := (datum_q_ne_zero_and_gcd d 1).1
  have hq4 : d.q4 ≠ 0 := (datum_q_ne_zero_and_gcd d 2).1
  have hn2 : d.n2 ≠ 0 := datum_nF_ne_zero d hd 0
  have hn3 : d.n3 ≠ 0 := datum_nF_ne_zero d hd 1
  have hn4 : d.n4 ≠ 0 := datum_nF_ne_zero d hd 2
  have hbp : d.IsBadPrime p := (d.mem_badPrimes_iff hM1 p).mp hp_mem
  rcases hbp with ⟨hp, hpM1, hng⟩
  have he_pos : 1 ≤ d.M1.natAbs.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM1), pow_one]
    exact Int.natCast_dvd.mp hpM1
  have hM1_ultra :
      min (d.q2.natAbs.factorization p + d.q3.natAbs.factorization p + d.q4.natAbs.factorization p)
        (3 * d.v1.natAbs.factorization p) ≤ d.M1.natAbs.factorization p ∧
      (min (d.q2.natAbs.factorization p + d.q3.natAbs.factorization p + d.q4.natAbs.factorization p)
        (3 * d.v1.natAbs.factorization p) < d.M1.natAbs.factorization p →
        d.q2.natAbs.factorization p + d.q3.natAbs.factorization p + d.q4.natAbs.factorization p =
          3 * d.v1.natAbs.factorization p) := by
    have hX : d.q2 * d.q3 * d.q4 ≠ 0 := mul_ne_zero (mul_ne_zero hq2 hq3) hq4
    have hY : d.v1 ^ 3 ≠ 0 := pow_ne_zero 3 hv1
    have hu := int_ultrametric hp hX hY hM1 (rfl : d.q2 * d.q3 * d.q4 - d.v1 ^ 3 = d.M1)
    have hXf : (d.q2 * d.q3 * d.q4).natAbs.factorization p =
        d.q2.natAbs.factorization p + d.q3.natAbs.factorization p +
          d.q4.natAbs.factorization p := by
      have hq2a : d.q2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq2
      have hq3a : d.q3.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq3
      have hq4a : d.q4.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq4
      rw [Int.natAbs_mul, Int.natAbs_mul, Nat.factorization_mul (mul_ne_zero hq2a hq3a) hq4a,
        Nat.factorization_mul hq2a hq3a, Finsupp.add_apply, Finsupp.add_apply]
    have hYf : (d.v1 ^ 3).natAbs.factorization p = 3 * d.v1.natAbs.factorization p := by
      rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [hXf, hYf] at hu
    exact hu
  have hcond2 : ∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
      min ((d.localTypeAt p).bF j + (d.localTypeAt p).fF k + (d.localTypeAt p).fF l)
          ((d.localTypeAt p).a + 2 * (d.localTypeAt p).fF j) < (d.localTypeAt p).e →
        (d.localTypeAt p).bF j + (d.localTypeAt p).fF k + (d.localTypeAt p).fF l =
          (d.localTypeAt p).a + 2 * (d.localTypeAt p).fF j := by
    intro j k l hjk hjl hkl hlt
    have hqj : d.qF j ≠ 0 := (datum_q_ne_zero_and_gcd d j).1
    have hnj : d.nF j ≠ 0 := datum_nF_ne_zero d hd j
    have hnk : d.nF k ≠ 0 := datum_nF_ne_zero d hd k
    have hnl : d.nF l ≠ 0 := datum_nF_ne_zero d hd l
    have hyj : d.yF j ≠ 0 := datum_yF_ne_zero d j
    have hquad := (datum_norm_and_quad_eq d j k l hjk hjl hkl).2
    have hX : d.qF j * d.nF k * d.nF l ≠ 0 := mul_ne_zero (mul_ne_zero hqj hnk) hnl
    have hY : d.v1 * d.nF j ^ 2 ≠ 0 := mul_ne_zero hv1 (pow_ne_zero 2 hnj)
    have hZ : (d.yF j : ℤ) * d.M1 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hyj) hM1
    have hu := int_ultrametric hp hX hY hZ hquad
    have hXf : (d.qF j * d.nF k * d.nF l).natAbs.factorization p =
        (d.qF j).natAbs.factorization p + (d.nF k).natAbs.factorization p +
          (d.nF l).natAbs.factorization p := by
      have hqja : (d.qF j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hqj
      have hnka : (d.nF k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnk
      have hnla : (d.nF l).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnl
      rw [Int.natAbs_mul, Int.natAbs_mul, Nat.factorization_mul (mul_ne_zero hqja hnka) hnla,
        Nat.factorization_mul hqja hnka, Finsupp.add_apply, Finsupp.add_apply]
    have hYf : (d.v1 * d.nF j ^ 2).natAbs.factorization p =
        d.v1.natAbs.factorization p + 2 * (d.nF j).natAbs.factorization p := by
      have hv1a : d.v1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv1
      have hnja : (d.nF j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnj
      rw [Int.natAbs_mul, Int.natAbs_pow, Nat.factorization_mul hv1a (pow_ne_zero 2 hnja),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hZf : ((d.yF j : ℤ) * d.M1).natAbs.factorization p =
        (d.yF j).factorization p + d.M1.natAbs.factorization p := by
      have hM1a : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM1
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hyj hM1a, Finsupp.add_apply]
    rw [hXf, hYf, hZf] at hu
    have hbf : ∀ i : Fin 3, (d.localTypeAt p).bF i =
        min (d.M1.natAbs.factorization p) ((d.qF i).natAbs.factorization p) := by
      intro i
      fin_cases i
      · exact truncValNat_of_ne_zero hq2
      · exact truncValNat_of_ne_zero hq3
      · exact truncValNat_of_ne_zero hq4
    have hff : ∀ i : Fin 3, (d.localTypeAt p).fF i =
        min (d.M1.natAbs.factorization p) ((d.nF i).natAbs.factorization p) := by
      intro i
      fin_cases i
      · exact truncValNat_of_ne_zero hn2
      · exact truncValNat_of_ne_zero hn3
      · exact truncValNat_of_ne_zero hn4
    have ha_eq : (d.localTypeAt p).a =
        min (d.M1.natAbs.factorization p) (d.v1.natAbs.factorization p) :=
      truncValNat_of_ne_zero hv1
    have he_eq : (d.localTypeAt p).e = d.M1.natAbs.factorization p := rfl
    rw [hbf j, hff k, hff l, hff j, ha_eq, he_eq] at hlt
    rw [hbf j, hff k, hff l, hff j, ha_eq]
    exact valid_cond2_arith hu.2 hlt
  exact
    { prime := hp
      e_pos := he_pos
      a_le := truncValNat_le _ _ _
      b2_le := truncValNat_le _ _ _
      b3_le := truncValNat_le _ _ _
      b4_le := truncValNat_le _ _ _
      f2_le := truncValNat_le _ _ _
      f3_le := truncValNat_le _ _ _
      f4_le := truncValNat_le _ _ _
      extra_imp := by
        dsimp only [Rank2Datum.localTypeAt]
        rw [truncValNat_of_ne_zero hn2, truncValNat_of_ne_zero hn3, truncValNat_of_ne_zero hn4,
          datum_g_factorization d hd hp]
        exact valid_extra_arith
      m_le := by
        dsimp only [LocalType.m, LocalType.bs, Rank2Datum.localTypeAt]
        rw [truncValNat_of_ne_zero hv1, truncValNat_of_ne_zero hq2,
          truncValNat_of_ne_zero hq3, truncValNat_of_ne_zero hq4]
        exact (valid_cond1_arith hM1_ultra.1 hM1_ultra.2).1
      eq_of_m_lt := by
        dsimp only [LocalType.m, LocalType.bs, Rank2Datum.localTypeAt]
        rw [truncValNat_of_ne_zero hv1, truncValNat_of_ne_zero hq2,
          truncValNat_of_ne_zero hq3, truncValNat_of_ne_zero hq4]
        exact (valid_cond1_arith hM1_ultra.1 hM1_ultra.2).2
      cond2_2 := hcond2 0 1 2 (by decide) (by decide) (by decide)
      cond2_3 := hcond2 1 0 2 (by decide) (by decide) (by decide)
      cond2_4 := hcond2 2 0 1 (by decide) (by decide) (by decide)
      odd_prime := by
        intro hp2 heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨he1, ha0, hbs0⟩
        change d.M1.natAbs.factorization p = 1 at he1
        dsimp only [Rank2Datum.localTypeAt, LocalType.bs] at ha0 hbs0
        rw [he1, truncValNat_of_ne_zero hv1] at ha0
        rw [he1, truncValNat_of_ne_zero hq2, truncValNat_of_ne_zero hq3,
          truncValNat_of_ne_zero hq4] at hbs0
        rcases valid_odd_arith ha0 hbs0 with ⟨hv1_0, hq2_0, hq3_0, hq4_0⟩
        have hndvd : ∀ {x : ℤ}, x ≠ 0 → x.natAbs.factorization p = 0 → ¬ (p : ℤ) ∣ x := by
          intro x hx h0 hdvd
          have h1 : 1 ≤ x.natAbs.factorization p := by
            rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx), pow_one]
            exact Int.natCast_dvd.mp hdvd
          rw [h0] at h1
          exact Nat.not_succ_le_zero 0 h1
        exact hng ((d.isGood1Prime_iff p).mpr
          ⟨hp, hp2, hM1, he1,
            hndvd hv1 hv1_0, hndvd hq2 hq2_0, hndvd hq3 hq3_0, hndvd hq4 hq4_0⟩) }

theorem bad_data_valid_and_local_factor {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.IsNondeg) :
    d.badPrimeSpec.IsValid ∧
    (∀ p ∈ d.badPrimeSpec.primes,
      d.g.factorization p =
        min (d.badPrimeSpec.tau p).f2
          (min (d.badPrimeSpec.tau p).f3 (d.badPrimeSpec.tau p).f4) +
          (d.badPrimeSpec.tau p).extra) ∧
    (∀ p : ℕ, p.Prime → p ∣ d.Mgood → d.g.factorization p = 0) ∧
    Nat.Coprime d.g0 d.M1.natAbs ∧
    Nat.Coprime d.Mgood d.Mbad ∧
    Odd d.Mgood ∧
    Squarefree d.Mgood ∧
    Nat.Coprime d.Mgood
      (d.v1.natAbs * d.q2.natAbs * d.q3.natAbs * d.q4.natAbs * d.F2 * d.F3 * d.F4) ∧
    d.g * d.Flcm * d.g0 * d.Mgood *
        (∏ p ∈ d.badPrimeSpec.primes,
          p ^ ((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
            (d.badPrimeSpec.tau p).eMid)) =
      d.F2 * d.F3 * d.F4 * d.Mmid ∧
    ((d.g : ℝ) * (d.Flcm : ℝ)) /
        ((d.F2 : ℝ) * (d.F3 : ℝ) * (d.F4 : ℝ) * (d.Mmid : ℝ)) =
      ((1 : ℝ) / ((d.g0 : ℝ) * (d.Mgood : ℝ))) *
        (∏ p ∈ d.badPrimeSpec.primes,
          (p : ℝ) ^ (-(((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
            (d.badPrimeSpec.tau p).eMid : ℕ) : ℤ))) ∧
    (∀ i : Fin 3, (d.FF i : ℤ) ∣ d.nF i) ∧
    IsPrimVec d.uF := by
  have hM1 : d.M1 ≠ 0 := hd.2.1
  have hn2 : d.n2 ≠ 0 := datum_nF_ne_zero d hd 0
  have hn3 : d.n3 ≠ 0 := datum_nF_ne_zero d hd 1
  have hn4 : d.n4 ≠ 0 := datum_nF_ne_zero d hd 2
  have hg_ne : d.g ≠ 0 := datum_g_ne_zero d hd
  have hg0_ne : d.g0 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one d.g0_pos)
  have hMbad_ne : d.Mbad ≠ 0 := d.badPrimeSpec.Mbad_ne_zero
  have hMgood_ne : d.Mgood ≠ 0 := datum_Mgood_ne_zero d hd
  have hMmid_ne : d.Mmid ≠ 0 := datum_Mmid_ne_zero d hd
  have hFF_ne : ∀ i : Fin 3, d.FF i ≠ 0 := fun i =>
    Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (d.badPrimeSpec.FF_pos d.g0_pos i))
  have hF2_ne : d.F2 ≠ 0 := hFF_ne 0
  have hF3_ne : d.F3 ≠ 0 := hFF_ne 1
  have hF4_ne : d.F4 ≠ 0 := hFF_ne 2
  have hFlcm_ne : d.Flcm ≠ 0 := by
    unfold Rank2Datum.Flcm BadPrimeSpec.Flcm
    exact Nat.lcm_ne_zero hF2_ne (Nat.lcm_ne_zero hF3_ne hF4_ne)
  have hbad_prime : ∀ q ∈ d.badPrimes, q.Prime := fun q hq =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  have h1 : d.badPrimeSpec.IsValid := datum_badPrimeSpec_isValid d hd
  have h2 : ∀ p ∈ d.badPrimeSpec.primes,
      d.g.factorization p =
        min (d.badPrimeSpec.tau p).f2
          (min (d.badPrimeSpec.tau p).f3 (d.badPrimeSpec.tau p).f4) +
          (d.badPrimeSpec.tau p).extra := by
    intro p hp_mem
    rw [d.badPrimeSpec_primes] at hp_mem
    rw [d.badPrimeSpec_tau hp_mem]
    have hp : p.Prime := hbad_prime p hp_mem
    change d.g.factorization p =
      min (truncValNat p (d.M1.natAbs.factorization p) d.n2)
        (min (truncValNat p (d.M1.natAbs.factorization p) d.n3)
          (truncValNat p (d.M1.natAbs.factorization p) d.n4)) +
        (d.g.factorization p - d.M1.natAbs.factorization p)
    rw [truncValNat_of_ne_zero hn2, truncValNat_of_ne_zero hn3, truncValNat_of_ne_zero hn4,
      datum_g_factorization d hd hp]
    omega
  have h3 : ∀ p : ℕ, p.Prime → p ∣ d.Mgood → d.g.factorization p = 0 := by
    intro p hp hdvd
    have hgood : d.IsGood1Prime p :=
      (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdvd)
    rcases (d.isGood1Prime_iff p).mp hgood with
      ⟨_, hp2, _, hM1_fac, hv1_nd, hq2_nd, hq3_nd, hq4_nd⟩
    have hfac (n : ℕ) : n.factorization p = padicValNat p n := by
      rw [Nat.factorization_def n hp, Nat.padicValNat_def]
    have hM1_val : padicValNat p d.M1.natAbs = 1 := by
      rw [← hfac]
      exact hM1_fac
    have hval0 : ∀ {x : ℤ}, ¬ (p : ℤ) ∣ x → padicValNat p x.natAbs = 0 := by
      intro x hnd
      rw [← hfac]
      exact Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (Int.natCast_dvd.mpr h))
    have hmin0 := (datum_padic_gcd_bound d hd hp).2.1 hp2 (Or.inr hM1_val)
      (hval0 hv1_nd) (hval0 hq2_nd) (hval0 hq3_nd) (hval0 hq4_nd)
    simp only [← hfac] at hmin0
    rw [datum_g_factorization d hd hp]
    exact hmin0
  have h4 : Nat.Coprime d.g0 d.M1.natAbs := by
    apply coprime_of_not_prime_dvd
    intro p hp hdg0 hdM1
    have h1_le : 1 ≤ d.g0.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hg0_ne, pow_one]
      exact hdg0
    rw [datum_g0_factorization d hd hp, if_pos (Int.natCast_dvd.mpr hdM1)] at h1_le
    omega
  have h5 : Nat.Coprime d.Mgood d.Mbad := by
    apply coprime_of_not_prime_dvd
    intro p hp hdgood hdbad
    have hgood : d.IsGood1Prime p :=
      (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdgood)
    have h1_le : 1 ≤ d.Mbad.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hMbad_ne, pow_one]
      exact hdbad
    have hMbad_eq : d.Mbad = ∏ q ∈ d.badPrimes, q ^ (d.M1.natAbs.factorization q) := by
      unfold Rank2Datum.Mbad BadPrimeSpec.Mbad
      rw [d.badPrimeSpec_primes]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [d.badPrimeSpec_tau hq]
      rfl
    rw [hMbad_eq, factorization_prod_prime_pow d.badPrimes _ hbad_prime p] at h1_le
    by_cases hbp : p ∈ d.badPrimes
    · exact (Finset.mem_filter.mp hbp).2 hgood
    · simp [hbp] at h1_le
  have h6 : Odd d.Mgood := by
    have hnd2 : ¬ 2 ∣ d.Mgood := by
      intro h2d
      have hgood2 : d.IsGood1Prime 2 :=
        (d.mem_good1Primes_iff 2).mp ((datum_prime_dvd_Mgood_iff d hd Nat.prime_two).mp h2d)
      have hlt2 := ((d.isGood1Prime_iff 2).mp hgood2).2.1
      omega
    exact ⟨d.Mgood / 2, by omega⟩
  have h7 : Squarefree d.Mgood := by
    intro x hx
    by_contra hnu
    have hx1 : x ≠ 1 := fun h => hnu (by subst h; exact isUnit_one)
    have hp : x.minFac.Prime := Nat.minFac_prime hx1
    have hpx : x.minFac ∣ x := Nat.minFac_dvd x
    have hp2 : x.minFac ^ 2 ∣ d.Mgood := by
      rw [sq]
      exact (mul_dvd_mul hpx hpx).trans hx
    have h2_le : 2 ≤ d.Mgood.factorization x.minFac :=
      (hp.pow_dvd_iff_le_factorization hMgood_ne).mp hp2
    rw [datum_Mgood_factorization d hd x.minFac] at h2_le
    split_ifs at h2_le <;> omega
  have h8 : Nat.Coprime d.Mgood
      (d.v1.natAbs * d.q2.natAbs * d.q3.natAbs * d.q4.natAbs * d.F2 * d.F3 * d.F4) := by
    have hcop_v1 : Nat.Coprime d.Mgood d.v1.natAbs := by
      apply coprime_of_not_prime_dvd
      intro p hp hdgood hdv
      have hgood := (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdgood)
      exact ((d.isGood1Prime_iff p).mp hgood).2.2.2.2.1 (Int.natCast_dvd.mpr hdv)
    have hcop_q2 : Nat.Coprime d.Mgood d.q2.natAbs := by
      apply coprime_of_not_prime_dvd
      intro p hp hdgood hdq
      have hgood := (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdgood)
      exact ((d.isGood1Prime_iff p).mp hgood).2.2.2.2.2.1 (Int.natCast_dvd.mpr hdq)
    have hcop_q3 : Nat.Coprime d.Mgood d.q3.natAbs := by
      apply coprime_of_not_prime_dvd
      intro p hp hdgood hdq
      have hgood := (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdgood)
      exact ((d.isGood1Prime_iff p).mp hgood).2.2.2.2.2.2.1 (Int.natCast_dvd.mpr hdq)
    have hcop_q4 : Nat.Coprime d.Mgood d.q4.natAbs := by
      apply coprime_of_not_prime_dvd
      intro p hp hdgood hdq
      have hgood := (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdgood)
      exact ((d.isGood1Prime_iff p).mp hgood).2.2.2.2.2.2.2 (Int.natCast_dvd.mpr hdq)
    have hcop_FF : ∀ i : Fin 3, Nat.Coprime d.Mgood (d.FF i) := by
      intro i
      apply coprime_of_not_prime_dvd
      intro p hp hdgood hdF
      have hgood := (d.mem_good1Primes_iff p).mp ((datum_prime_dvd_Mgood_iff d hd hp).mp hdgood)
      have h1_le : 1 ≤ (d.FF i).factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization (hFF_ne i), pow_one]
        exact hdF
      have hbp_not : p ∉ d.badPrimes := fun hbp => (Finset.mem_filter.mp hbp).2 hgood
      rw [datum_FF_factorization d i p, datum_g0_factorization d hd hp,
        if_pos hgood.2.1, if_neg hbp_not] at h1_le
      omega
    exact (((((hcop_v1.mul_right hcop_q2).mul_right hcop_q3).mul_right hcop_q4).mul_right
      (hcop_FF 0)).mul_right (hcop_FF 1)).mul_right (hcop_FF 2)
  set P := ∏ p ∈ d.badPrimeSpec.primes,
      p ^ ((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
        (d.badPrimeSpec.tau p).eMid)
  have hP_ne : P ≠ 0 := by
    change (∏ p ∈ d.badPrimeSpec.primes, _) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (d.badPrimeSpec.prime_of_mem_primes hp).ne_zero
  have hP_fac : ∀ p : ℕ,
      P.factorization p =
        if p ∈ d.badPrimes then
          (d.localTypeAt p).fMid + (d.localTypeAt p).extra + (d.localTypeAt p).eMid
        else 0 := by
    intro p
    have hP_eq : P = ∏ q ∈ d.badPrimes,
        q ^ ((d.localTypeAt q).fMid + (d.localTypeAt q).extra + (d.localTypeAt q).eMid) := by
      change (∏ q ∈ d.badPrimeSpec.primes, _) = _
      rw [d.badPrimeSpec_primes]
      exact Finset.prod_congr rfl fun q hq => by rw [d.badPrimeSpec_tau hq]
    rw [hP_eq]
    exact factorization_prod_prime_pow d.badPrimes _ hbad_prime p
  have h9 :
      d.g * d.Flcm * d.g0 * d.Mgood * P = d.F2 * d.F3 * d.F4 * d.Mmid := by
    apply nat_eq_of_factorization_eq
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg_ne hFlcm_ne) hg0_ne) hMgood_ne) hP_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hF2_ne hF3_ne) hF4_ne) hMmid_ne)
    intro p hp
    have hFlcm_fac : d.Flcm.factorization p =
        max (d.F2.factorization p) (max (d.F3.factorization p) (d.F4.factorization p)) := by
      change (Nat.lcm d.F2 (Nat.lcm d.F3 d.F4)).factorization p = _
      rw [factorization_lcm_apply hp hF2_ne (Nat.lcm_ne_zero hF3_ne hF4_ne),
        factorization_lcm_apply hp hF3_ne hF4_ne]
    rw [Nat.factorization_mul
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hg_ne hFlcm_ne) hg0_ne) hMgood_ne) hP_ne,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero hg_ne hFlcm_ne) hg0_ne) hMgood_ne,
      Nat.factorization_mul (mul_ne_zero hg_ne hFlcm_ne) hg0_ne,
      Nat.factorization_mul hg_ne hFlcm_ne,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero hF2_ne hF3_ne) hF4_ne) hMmid_ne,
      Nat.factorization_mul (mul_ne_zero hF2_ne hF3_ne) hF4_ne,
      Nat.factorization_mul hF2_ne hF3_ne]
    simp only [Finsupp.add_apply]
    have hF2_f : d.F2.factorization p =
        d.g0.factorization p +
          if p ∈ d.badPrimes then (d.localTypeAt p).f2 + (d.localTypeAt p).extra else 0 :=
      datum_FF_factorization d 0 p
    have hF3_f : d.F3.factorization p =
        d.g0.factorization p +
          if p ∈ d.badPrimes then (d.localTypeAt p).f3 + (d.localTypeAt p).extra else 0 :=
      datum_FF_factorization d 1 p
    have hF4_f : d.F4.factorization p =
        d.g0.factorization p +
          if p ∈ d.badPrimes then (d.localTypeAt p).f4 + (d.localTypeAt p).extra else 0 :=
      datum_FF_factorization d 2 p
    rw [hFlcm_fac, hF2_f, hF3_f, hF4_f, datum_g0_factorization d hd hp,
      datum_Mmid_factorization d hd p, datum_Mgood_factorization d hd p, hP_fac p]
    by_cases hM1p : (p : ℤ) ∣ d.M1
    · by_cases hgp : d.IsGood1Prime p
      · have hmem_good : p ∈ d.good1Primes := (d.mem_good1Primes_iff p).mpr hgp
        have hnot_bad : p ∉ d.badPrimes := fun hbp => (Finset.mem_filter.mp hbp).2 hgp
        have hg0p : d.g.factorization p = 0 :=
          h3 p hp ((datum_prime_dvd_Mgood_iff d hd hp).mpr hmem_good)
        simp [hM1p, hmem_good, hnot_bad, hg0p]
      · have hnot_good : p ∉ d.good1Primes := fun h => hgp ((d.mem_good1Primes_iff p).mp h)
        have hmem_bad : p ∈ d.badPrimes := (d.mem_badPrimes_iff hM1 p).mpr ⟨hp, hM1p, hgp⟩
        have hg_bad := h2 p (by rwa [d.badPrimeSpec_primes])
        rw [d.badPrimeSpec_tau hmem_bad] at hg_bad
        simp only [hM1p, hnot_good, hmem_bad, ↓reduceIte, zero_add]
        rw [hg_bad]
        unfold LocalType.fMid median3
        omega
    · have hnot_good : p ∉ d.good1Primes := fun h =>
        hM1p ((d.mem_good1Primes_iff p).mp h).2.1
      have hnot_bad : p ∉ d.badPrimes := fun h =>
        hM1p ((d.mem_badPrimes_iff hM1 p).mp h).2.1
      simp only [hM1p, hnot_good, hnot_bad, ↓reduceIte, add_zero]
      omega
  have h10 :
      ((d.g : ℝ) * (d.Flcm : ℝ)) /
          ((d.F2 : ℝ) * (d.F3 : ℝ) * (d.F4 : ℝ) * (d.Mmid : ℝ)) =
        ((1 : ℝ) / ((d.g0 : ℝ) * (d.Mgood : ℝ))) *
          (∏ p ∈ d.badPrimeSpec.primes,
            (p : ℝ) ^ (-(((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
              (d.badPrimeSpec.tau p).eMid : ℕ) : ℤ))) := by
    have hP_real :
        (∏ p ∈ d.badPrimeSpec.primes,
          (p : ℝ) ^ (-(((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
            (d.badPrimeSpec.tau p).eMid : ℕ) : ℤ))) = ((P : ℝ))⁻¹ := by
      calc (∏ p ∈ d.badPrimeSpec.primes,
              (p : ℝ) ^ (-(((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
                (d.badPrimeSpec.tau p).eMid : ℕ) : ℤ)))
          = ∏ p ∈ d.badPrimeSpec.primes,
              ((p : ℝ) ^ ((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
                (d.badPrimeSpec.tau p).eMid))⁻¹ := by
              refine Finset.prod_congr rfl fun p _ => ?_
              rw [zpow_neg, zpow_natCast]
        _ = (∏ p ∈ d.badPrimeSpec.primes,
              (p : ℝ) ^ ((d.badPrimeSpec.tau p).fMid + (d.badPrimeSpec.tau p).extra +
                (d.badPrimeSpec.tau p).eMid))⁻¹ := Finset.prod_inv_distrib _
        _ = (P : ℝ)⁻¹ := by
            congr 1
            change (∏ p ∈ d.badPrimeSpec.primes, _) = ((∏ p ∈ d.badPrimeSpec.primes, _ : ℕ) : ℝ)
            simp [Nat.cast_prod, Nat.cast_pow]
    have h9R :
        (d.g : ℝ) * (d.Flcm : ℝ) * (d.g0 : ℝ) * (d.Mgood : ℝ) * (P : ℝ) =
          (d.F2 : ℝ) * (d.F3 : ℝ) * (d.F4 : ℝ) * (d.Mmid : ℝ) := by
      exact_mod_cast h9
    have hF2R : (d.F2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF2_ne
    have hF3R : (d.F3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF3_ne
    have hF4R : (d.F4 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF4_ne
    have hMmidR : (d.Mmid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMmid_ne
    have hg0R : (d.g0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_ne
    have hMgoodR : (d.Mgood : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMgood_ne
    have hPR : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_ne
    rw [hP_real]
    field_simp
    linarith
  have h11 : ∀ i : Fin 3, (d.FF i : ℤ) ∣ d.nF i := by
    intro i
    rw [Int.natCast_dvd, ← Nat.factorization_le_iff_dvd (hFF_ne i)
      (Int.natAbs_ne_zero.mpr (datum_nF_ne_zero d hd i))]
    intro p
    by_cases hp : p.Prime
    · rw [datum_FF_factorization d i p, datum_g0_factorization d hd hp]
      by_cases hM1p : (p : ℤ) ∣ d.M1
      · simp only [hM1p, ↓reduceIte, zero_add]
        by_cases hbp : p ∈ d.badPrimes
        · simp only [hbp, ↓reduceIte]
          have hg_f := datum_g_factorization d hd hp
          fin_cases i
          · change truncValNat p (d.M1.natAbs.factorization p) d.n2 +
              (d.g.factorization p - d.M1.natAbs.factorization p) ≤ d.n2.natAbs.factorization p
            rw [truncValNat_of_ne_zero hn2, hg_f]
            omega
          · change truncValNat p (d.M1.natAbs.factorization p) d.n3 +
              (d.g.factorization p - d.M1.natAbs.factorization p) ≤ d.n3.natAbs.factorization p
            rw [truncValNat_of_ne_zero hn3, hg_f]
            omega
          · change truncValNat p (d.M1.natAbs.factorization p) d.n4 +
              (d.g.factorization p - d.M1.natAbs.factorization p) ≤ d.n4.natAbs.factorization p
            rw [truncValNat_of_ne_zero hn4, hg_f]
            omega
        · simp [hbp]
      · have hnot_bad : p ∉ d.badPrimes := fun h =>
          hM1p ((d.mem_badPrimes_iff hM1 p).mp h).2.1
        simp only [hM1p, hnot_bad, ↓reduceIte, add_zero]
        have hg_f := datum_g_factorization d hd hp
        fin_cases i
        · change d.g.factorization p ≤ d.n2.natAbs.factorization p; omega
        · change d.g.factorization p ≤ d.n3.natAbs.factorization p; omega
        · change d.g.factorization p ≤ d.n4.natAbs.factorization p; omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have h12 : IsPrimVec d.uF := by
    unfold IsPrimVec
    set G := Finset.gcd Finset.univ (fun i : Fin 3 => (d.uF i).natAbs)
    by_contra hG1
    have hp : G.minFac.Prime := Nat.minFac_prime hG1
    set p := G.minFac
    have hpG : p ∣ G := Nat.minFac_dvd G
    have hu_rel : ∀ i : Fin 3,
        (d.FF i).factorization p + (d.uF i).natAbs.factorization p =
          (d.nF i).natAbs.factorization p ∧
        1 ≤ (d.uF i).natAbs.factorization p := by
      intro i
      have hmul_z : (d.FF i : ℤ) * d.uF i = d.nF i := Int.mul_ediv_cancel' (h11 i)
      have hmul_n : d.FF i * (d.uF i).natAbs = (d.nF i).natAbs := by
        have h := congrArg Int.natAbs hmul_z
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hu_ne : (d.uF i).natAbs ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul_n
        exact Int.natAbs_ne_zero.mpr (datum_nF_ne_zero d hd i) hmul_n.symm
      have hfac : (d.FF i).factorization p + (d.uF i).natAbs.factorization p =
          (d.nF i).natAbs.factorization p := by
        have h := congrArg (fun m => m.factorization p) hmul_n
        rwa [Nat.factorization_mul (hFF_ne i) hu_ne, Finsupp.add_apply] at h
      have hle : 1 ≤ (d.uF i).natAbs.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hu_ne, pow_one]
        exact hpG.trans (Finset.gcd_dvd (Finset.mem_univ i))
      exact ⟨hfac, hle⟩
    have ⟨hf0, hl0⟩ := hu_rel 0
    have ⟨hf1, hl1⟩ := hu_rel 1
    have ⟨hf2, hl2⟩ := hu_rel 2
    simp only [Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two] at hf0 hf1 hf2
    have hF2_f := datum_FF_factorization d 0 p
    have hF3_f := datum_FF_factorization d 1 p
    have hF4_f := datum_FF_factorization d 2 p
    have hg0_f := datum_g0_factorization d hd hp
    have hg_f := datum_g_factorization d hd hp
    rw [hF2_f, hg0_f] at hf0
    rw [hF3_f, hg0_f] at hf1
    rw [hF4_f, hg0_f] at hf2
    by_cases hM1p : (p : ℤ) ∣ d.M1
    · by_cases hgp : d.IsGood1Prime p
      · have hmem_good : p ∈ d.good1Primes := (d.mem_good1Primes_iff p).mpr hgp
        have hnot_bad : p ∉ d.badPrimes := fun hbp => (Finset.mem_filter.mp hbp).2 hgp
        have hg0p : d.g.factorization p = 0 :=
          h3 p hp ((datum_prime_dvd_Mgood_iff d hd hp).mpr hmem_good)
        simp only [hM1p, hnot_bad, ↓reduceIte, add_zero, zero_add] at hf0 hf1 hf2
        omega
      · have hmem_bad : p ∈ d.badPrimes := (d.mem_badPrimes_iff hM1 p).mpr ⟨hp, hM1p, hgp⟩
        simp only [hM1p, hmem_bad, ↓reduceIte, zero_add] at hf0 hf1 hf2
        change (truncValNat p (d.M1.natAbs.factorization p) d.n2 +
            (d.g.factorization p - d.M1.natAbs.factorization p)) +
            (d.uF 0).natAbs.factorization p = d.n2.natAbs.factorization p at hf0
        change (truncValNat p (d.M1.natAbs.factorization p) d.n3 +
            (d.g.factorization p - d.M1.natAbs.factorization p)) +
            (d.uF 1).natAbs.factorization p = d.n3.natAbs.factorization p at hf1
        change (truncValNat p (d.M1.natAbs.factorization p) d.n4 +
            (d.g.factorization p - d.M1.natAbs.factorization p)) +
            (d.uF 2).natAbs.factorization p = d.n4.natAbs.factorization p at hf2
        rw [truncValNat_of_ne_zero hn2, hg_f] at hf0
        rw [truncValNat_of_ne_zero hn3, hg_f] at hf1
        rw [truncValNat_of_ne_zero hn4, hg_f] at hf2
        omega
    · have hnot_bad : p ∉ d.badPrimes := fun h =>
        hM1p ((d.mem_badPrimes_iff hM1 p).mp h).2.1
      simp only [hM1p, hnot_bad, ↓reduceIte, add_zero] at hf0 hf1 hf2
      omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end Cl3SecondMoment
end
