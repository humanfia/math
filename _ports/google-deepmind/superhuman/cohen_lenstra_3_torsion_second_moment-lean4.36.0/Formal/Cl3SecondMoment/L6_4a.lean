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
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_6
import Formal.Cl3SecondMoment.L5_7b
import Formal.Cl3SecondMoment.L5_7c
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

private lemma prod_prime_pow_dvd {s : Finset ℕ} {k : ℕ → ℕ} {n : ℕ}
    (hp : ∀ q ∈ s, q.Prime) (hdvd : ∀ q ∈ s, q ^ k q ∣ n) :
    (∏ q ∈ s, q ^ k q) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ k a) (∏ q ∈ s, q ^ k q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hpq : q.Prime := hp q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact ((Nat.coprime_primes hpa hpq).mpr hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma datum_FF_dvd_nF {pair : Rank2Pair} {d : Rank2Datum pair} (hd : d.IsNondeg)
    (i : Fin 3) : (d.FF i : ℤ) ∣ d.nF i := by
  have hn_ne : d.nF i ≠ 0 := by
    rcases hd with ⟨_, _, hn⟩
    fin_cases i
    · intro h; exact hn (by simp [show d.n2 = 0 from h])
    · intro h; exact hn (by simp [show d.n3 = 0 from h])
    · intro h; exact hn (by simp [show d.n4 = 0 from h])
  have hn_abs_ne : (d.nF i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn_ne
  have hg_dvd : d.g ∣ (d.nF i).natAbs := by
    unfold Rank2Datum.g
    fin_cases i
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hg_ne : d.g ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hg_dvd
    exact hn_abs_ne hg_dvd
  have hFF_nat : d.FF i ∣ (d.nF i).natAbs := by
    change d.badPrimeSpec.FF d.g0 i ∣ (d.nF i).natAbs
    rw [d.badPrimeSpec.FF_eq, d.badPrimeSpec_primes]
    have h1 : d.g0 ∣ (d.nF i).natAbs := by
      refine dvd_trans ?_ hg_dvd
      unfold Rank2Datum.g0
      exact prod_prime_pow_dvd
        (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1)
        (fun q _ => Nat.ordProj_dvd d.g q)
    have h2 : (∏ q ∈ d.badPrimes,
        q ^ ((d.badPrimeSpec.tau q).fF i + (d.badPrimeSpec.tau q).extra)) ∣
        (d.nF i).natAbs := by
      refine prod_prime_pow_dvd
        (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1)
        fun q hq => ?_
      rw [d.badPrimeSpec_tau hq]
      have hgv : d.g.factorization q ≤ (d.nF i).natAbs.factorization q :=
        (Nat.factorization_le_iff_dvd hg_ne hn_abs_ne).mpr hg_dvd q
      have hf_eq : (d.localTypeAt q).fF i =
          min (d.M1.natAbs.factorization q) ((d.nF i).natAbs.factorization q) := by
        fin_cases i
        · exact truncValNat_of_ne_zero hn_ne
        · exact truncValNat_of_ne_zero hn_ne
        · exact truncValNat_of_ne_zero hn_ne
      have hexp_le : (d.localTypeAt q).fF i + (d.localTypeAt q).extra ≤
          (d.nF i).natAbs.factorization q := by
        rw [hf_eq]
        change min (d.M1.natAbs.factorization q) ((d.nF i).natAbs.factorization q) +
          (d.g.factorization q - d.M1.natAbs.factorization q) ≤
          (d.nF i).natAbs.factorization q
        omega
      exact (Nat.pow_dvd_pow q hexp_le).trans (Nat.ordProj_dvd (d.nF i).natAbs q)
    have hcop : Nat.Coprime d.g0
        (∏ q ∈ d.badPrimes,
          q ^ ((d.badPrimeSpec.tau q).fF i + (d.badPrimeSpec.tau q).extra)) := by
      unfold Rank2Datum.g0
      refine Nat.Coprime.prod_left fun q₁ hq₁ => Nat.Coprime.prod_right fun q₂ hq₂ => ?_
      have hp₁ : q₁.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₁).1).1
      have hndvd₁ : ¬ (q₁ : ℤ) ∣ d.M1 := (Finset.mem_filter.mp hq₁).2
      have hp₂ : q₂.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₂).1).1
      have hdvd₂_nat : q₂ ∣ d.M1.natAbs :=
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq₂).1).2.1
      have hdvd₂ : (q₂ : ℤ) ∣ d.M1 := by simpa [← Int.natAbs_dvd_natAbs] using hdvd₂_nat
      have hne : q₁ ≠ q₂ := fun h => hndvd₁ (h ▸ hdvd₂)
      exact ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  simpa [← Int.natAbs_dvd_natAbs] using hFF_nat

theorem family2_theta3_unique {pair : Rank2Pair} {d : Rank2Datum pair} (hd : d.IsNondeg)
    {p : ℕ} (hp : p ∈ d.badPrimeSpec.primesP2) :
    (∃! θ3 : (ZMod p)ˣ,
      (θ3 : ZMod p) ^ 3 = (d.q3 : ZMod p) * (d.q2 : ZMod p)⁻¹ ∧
      ((d.n2 / (p : ℤ) : ℤ) : ZMod p) +
        (θ3 : ZMod p)⁻¹ * ((d.n3 / (p : ℤ) : ℤ) : ZMod p) +
        ((d.v1 : ZMod p) * ((d.q2 : ZMod p) * (θ3 : ZMod p))⁻¹)⁻¹ *
          ((d.n4 / (p : ℤ) : ℤ) : ZMod p) = 0) ∧
    (∀ L : RefinedLattice d.badPrimeSpec d.v1 d.q2 d.q3 d.q4,
      d.uF ∈ L.lattice →
        ((fun (w : Fin 3 → ℤ) (i : Fin 3) => (w i : ZMod p)) ''
          (fourthIdealImage d : Set (Fin 3 → ℤ))) =
        (Submodule.span (ZMod p)
          ({fun i : Fin 3 => (L.cP2 p hp i : ZMod p)} : Set (Fin 3 → ZMod p)) :
          Set (Fin 3 → ZMod p))) := by
  have hp_mem : p ∈ d.badPrimeSpec.primes ∧ IsTypeP2 p (d.badPrimeSpec.tau p) :=
    (d.badPrimeSpec.mem_primesP2_iff p).mp hp
  have hp_bad_spec : p ∈ d.badPrimeSpec.primes := hp_mem.1
  have hp_bad : p ∈ d.badPrimes := by
    simpa only [Rank2Datum.badPrimeSpec_primes] using hp_bad_spec
  have hp_prime : p.Prime := d.badPrimeSpec.prime_of_mem_primes hp_bad_spec
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_mod : p % 2 = 1 := hp_mem.2.1
  have hp_odd : Odd p := Nat.odd_iff.mpr hp_mod
  have hp_gt2 : 2 < p := by
    have := hp_prime.two_le
    omega
  have htau_spec : d.badPrimeSpec.tau p = LocalType.mk 2 0 0 0 0 1 1 1 0 := hp_mem.2.2
  have htau : d.localTypeAt p = LocalType.mk 2 0 0 0 0 1 1 1 0 := by
    simpa only [d.badPrimeSpec_tau hp_bad] using htau_spec
  have hFF_eq : ∀ i : Fin 3, d.FF i = p * (d.g0 * d.badPrimeSpec.FFPrimeTo p i) := by
    intro i
    change d.badPrimeSpec.FF d.g0 i = _
    have h1 : d.badPrimeSpec.FF d.g0 i = d.g0 * d.badPrimeSpec.FF 1 i := by
      rw [d.badPrimeSpec.FF_eq d.g0 i, d.badPrimeSpec.FF_eq 1 i, _root_.one_mul]
    rw [h1, d.badPrimeSpec.FF_one_eq_p_mul_FFPrimeTo_of_mem_primesP2 hp i]
    ring
  have hFF_div : ∀ i : Fin 3, d.FF i / p = d.g0 * d.badPrimeSpec.FFPrimeTo p i := by
    intro i
    rw [hFF_eq i, Nat.mul_div_cancel_left _ hp_prime.pos]
  have hn_eq : ∀ i : Fin 3, d.nF i = (p : ℤ) * (((d.FF i / p : ℕ) : ℤ) * d.uF i) := by
    intro i
    have hdvd : (d.FF i : ℤ) ∣ d.nF i := datum_FF_dvd_nF hd i
    have hmul : (d.FF i : ℤ) * d.uF i = d.nF i := Int.mul_ediv_cancel' hdvd
    have hFFp : (d.FF i : ℤ) = (p : ℤ) * ((d.FF i / p : ℕ) : ℤ) := by
      rw [hFF_div i, hFF_eq i]
      push_cast
      ring
    rw [← hmul, hFFp, _root_.mul_assoc]
  have hn_div_eq : ∀ i : Fin 3, d.nF i / (p : ℤ) = ((d.FF i / p : ℕ) : ℤ) * d.uF i := by
    intro i
    have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    conv_lhs => rw [hn_eq i]
    exact Int.mul_ediv_cancel_left _ hpz
  have hn_mul_div : ∀ i : Fin 3, (p : ℤ) * (d.nF i / (p : ℤ)) = d.nF i := by
    intro i
    rw [hn_div_eq i, ← hn_eq i]
  constructor
  · obtain ⟨hy_ndvd, _, M1', θ3, θ4, _, c, U,
      hM1_eq, hM1'_ndvd, hθ3_cube, hθ4_eq, hc, hU, _, hsum, _, _, _⟩ :=
      family2_linear_cong d hd hp_bad hp_odd htau
    have hU_eq : ∀ i : Fin 3, U i = ((d.nF i / (p : ℤ) : ℤ) : ZMod p) := by
      intro i
      rw [hU i, hn_div_eq i, Int.cast_mul, Int.cast_natCast]
    have hθ3_lin :
        ((d.n2 / (p : ℤ) : ℤ) : ZMod p) +
          (θ3 : ZMod p)⁻¹ * ((d.n3 / (p : ℤ) : ℤ) : ZMod p) +
          ((d.v1 : ZMod p) * ((d.q2 : ZMod p) * (θ3 : ZMod p))⁻¹)⁻¹ *
            ((d.n4 / (p : ℤ) : ℤ) : ZMod p) = 0 := by
      have hc0 : c 0 = 1 := by
        rw [hc]
        rfl
      have hc1 : c 1 = (θ3 : ZMod p)⁻¹ := by
        rw [hc]
        rfl
      have hc2 : c 2 = ((d.v1 : ZMod p) * ((d.q2 : ZMod p) * (θ3 : ZMod p))⁻¹)⁻¹ := by
        rw [hc, ← hθ4_eq]
        rfl
      rw [Fin.sum_univ_three, hc0, hc1, hc2, hU_eq 0, hU_eq 1, hU_eq 2, _root_.one_mul] at hsum
      exact hsum
    refine ⟨θ3, ⟨hθ3_cube, hθ3_lin⟩, ?_⟩
    rintro θ3' ⟨hθ3'_cube, hθ3'_lin⟩
    by_contra hne
    set t : ZMod p := (θ3 : ZMod p)
    set t' : ZMod p := (θ3' : ZMod p)
    have ht_ne : t ≠ 0 := θ3.ne_zero
    have htt'_ne : t' ≠ t := fun h => hne (Units.ext h)
    have hq2_ne : (d.q2 : ZMod p) ≠ 0 := by
      intro h0
      have h0' : t ^ 3 = 0 := by
        change (θ3 : ZMod p) ^ 3 = 0
        rw [hθ3_cube, h0, inv_zero]
        ring
      exact _root_.pow_ne_zero 3 ht_ne h0'
    set ω : ZMod p := t' * t⁻¹
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      apply htt'_ne
      calc t' = t' * (t⁻¹ * t) := by rw [inv_mul_cancel₀ ht_ne, _root_.mul_one]
        _ = ω * t := by simp only [ω, _root_.mul_assoc]
        _ = t := by rw [h1, _root_.one_mul]
    have ht'_eq : t' = ω * t := by
      dsimp only [ω]
      rw [_root_.mul_assoc, inv_mul_cancel₀ ht_ne, _root_.mul_one]
    have hω_cube : ω ^ 3 = 1 := by
      have hcube_eq : t' ^ 3 = t ^ 3 := hθ3'_cube.trans hθ3_cube.symm
      rw [ht'_eq, _root_.mul_pow] at hcube_eq
      exact mul_right_cancel₀ (_root_.pow_ne_zero 3 ht_ne) (by rwa [_root_.one_mul])
    have hω_sq : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
        linear_combination hω_cube
      exact (_root_.mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne_one)
    have hω_inv : ω⁻¹ = ω ^ 2 := by
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination hω_cube
    have ht'_inv : t'⁻¹ = ω ^ 2 * t⁻¹ := by
      rw [ht'_eq, mul_inv, hω_inv]
    set s4 : ZMod p := (d.v1 : ZMod p) * ((d.q2 : ZMod p) * t)⁻¹
    set s4' : ZMod p := (d.v1 : ZMod p) * ((d.q2 : ZMod p) * t')⁻¹
    have hs4_ne : s4 ≠ 0 := by
      have : s4 = (θ4 : ZMod p) := hθ4_eq.symm
      rw [this]
      exact θ4.ne_zero
    have hq2_t_s4 : (d.q2 : ZMod p) * t * s4 = (d.v1 : ZMod p) := by
      have hqt_ne : (d.q2 : ZMod p) * t ≠ 0 := _root_.mul_ne_zero hq2_ne ht_ne
      dsimp only [s4]
      rw [_root_.mul_left_comm, mul_inv_cancel₀ hqt_ne, _root_.mul_one]
    have hs4'_inv : s4'⁻¹ = ω * s4⁻¹ := by
      have hs4'_eq : s4' = ω⁻¹ * s4 := by
        dsimp only [s4', s4]
        rw [ht'_eq]
        have : (d.q2 : ZMod p) * (ω * t) = ω * ((d.q2 : ZMod p) * t) := by ring
        rw [this, mul_inv]
        ring
      rw [hs4'_eq, mul_inv, inv_inv]
    set U2 : ZMod p := ((d.n2 / (p : ℤ) : ℤ) : ZMod p)
    set U3 : ZMod p := ((d.n3 / (p : ℤ) : ℤ) : ZMod p)
    set U4 : ZMod p := ((d.n4 / (p : ℤ) : ℤ) : ZMod p)
    set A2 : ZMod p := U2
    set A3 : ZMod p := t⁻¹ * U3
    set A4 : ZMod p := s4⁻¹ * U4
    have hA1 : A2 + A3 + A4 = 0 := hθ3_lin
    have hA2 : A2 + ω ^ 2 * A3 + ω * A4 = 0 := by
      have h : U2 + t'⁻¹ * U3 + s4'⁻¹ * U4 = 0 := hθ3'_lin
      rw [ht'_inv, hs4'_inv] at h
      dsimp only [A2, A3, A4]
      linear_combination h
    have hA34 : (1 + ω) * A3 + A4 = 0 := by
      have hsub : (1 - ω) * ((1 + ω) * A3 + A4) = 0 := by
        linear_combination hA1 - hA2
      exact (_root_.mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne_one.symm)
    have hA3 : A3 = ω * A4 := by
      linear_combination -ω * hA34 + A3 * hω_sq
    have hA2_eq : A2 = ω ^ 2 * A4 := by
      linear_combination hA1 - hA3 - A4 * hω_sq
    have hU2_eq : U2 = ω ^ 2 * A4 := hA2_eq
    have hU3_eq : U3 = t * (ω * A4) := by
      rw [← hA3]
      dsimp only [A3]
      rw [← _root_.mul_assoc, mul_inv_cancel₀ ht_ne, _root_.one_mul]
    have hU4_eq : U4 = s4 * A4 := by
      dsimp only [A4]
      rw [← _root_.mul_assoc, mul_inv_cancel₀ hs4_ne, _root_.one_mul]
    have hquad_zero : (d.q2 : ZMod p) * U3 * U4 - (d.v1 : ZMod p) * U2 ^ 2 = 0 := by
      rw [hU2_eq, hU3_eq, hU4_eq]
      linear_combination ω * A4 ^ 2 * hq2_t_s4 - (d.v1 : ZMod p) * ω * A4 ^ 2 * hω_cube
    have hquad_int :
        d.q2 * d.n3 * d.n4 - d.v1 * d.n2 ^ 2 = (d.y2 : ℤ) * d.M1 :=
      (datum_norm_and_quad_eq d 0 1 2 (by decide) (by decide) (by decide)).2
    have hquad_div :
        d.q2 * (d.n3 / (p : ℤ)) * (d.n4 / (p : ℤ)) - d.v1 * (d.n2 / (p : ℤ)) ^ 2 =
          (d.y2 : ℤ) * M1' := by
      have hp2_ne : (p : ℤ) ^ 2 ≠ 0 :=
        _root_.pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
      refine mul_left_cancel₀ hp2_ne ?_
      have h2 : (p : ℤ) * (d.n2 / (p : ℤ)) = d.n2 := hn_mul_div 0
      have h3 : (p : ℤ) * (d.n3 / (p : ℤ)) = d.n3 := hn_mul_div 1
      have h4 : (p : ℤ) * (d.n4 / (p : ℤ)) = d.n4 := hn_mul_div 2
      rw [hM1_eq] at hquad_int
      calc (p : ℤ) ^ 2 *
              (d.q2 * (d.n3 / (p : ℤ)) * (d.n4 / (p : ℤ)) - d.v1 * (d.n2 / (p : ℤ)) ^ 2)
          = d.q2 * ((p : ℤ) * (d.n3 / (p : ℤ))) * ((p : ℤ) * (d.n4 / (p : ℤ))) -
              d.v1 * ((p : ℤ) * (d.n2 / (p : ℤ))) ^ 2 := by ring
        _ = d.q2 * d.n3 * d.n4 - d.v1 * d.n2 ^ 2 := by rw [h2, h3, h4]
        _ = (d.y2 : ℤ) * ((p : ℤ) ^ 2 * M1') := hquad_int
        _ = (p : ℤ) ^ 2 * ((d.y2 : ℤ) * M1') := by ring
    have hprod_zero : ((d.y2 : ℤ) : ZMod p) * (M1' : ZMod p) = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod p) hquad_div
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow] at hcast
      rw [← hcast]
      exact hquad_zero
    rcases _root_.mul_eq_zero.mp hprod_zero with hy2_zero | hM1'_zero
    · have hp_dvd_y2z : (p : ℤ) ∣ (d.y2 : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (d.y2 : ℤ) p).mp hy2_zero
      have hp_dvd_y2 : p ∣ d.y2 := Int.ofNat_dvd.mp hp_dvd_y2z
      exact hy_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_y2 d.y3) d.y4)
    · exact hM1'_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd M1' p).mp hM1'_zero)
  · intro L huL
    have hsum_L :
        ∑ i : Fin 3,
          ((L.cP2 p hp i : ZMod p) * (d.badPrimeSpec.FFPrimeTo p i : ZMod p) *
            (d.uF i : ZMod p)) = 0 :=
      ((L.mem_lattice_iff d.uF).mp huL).2.2.1 p hp
    have hc_L :
        (fun i : Fin 3 => (L.cP2 p hp i : ZMod p)) =
          ![1, (L.theta3 p hp : ZMod p)⁻¹, (L.theta4 p hp : ZMod p)⁻¹] := by
      ext i
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact Units.val_one
      · exact Units.val_inv_eq_inv_val (L.theta3 p hp)
      · exact Units.val_inv_eq_inv_val (L.theta4 p hp)
      · omega
    have hlin_L :
        ∑ i : Fin 3,
          (L.cP2 p hp i : ZMod p) * ((d.FF i / p : ℕ) : ZMod p) * (d.uF i : ZMod p) = 0 := by
      have hrewrite :
          (∑ i : Fin 3,
            (L.cP2 p hp i : ZMod p) * ((d.FF i / p : ℕ) : ZMod p) * (d.uF i : ZMod p)) =
          (d.g0 : ZMod p) *
            ∑ i : Fin 3,
              ((L.cP2 p hp i : ZMod p) * (d.badPrimeSpec.FFPrimeTo p i : ZMod p) *
                (d.uF i : ZMod p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hFF_div i, Nat.cast_mul]
        ring
      rw [hrewrite, hsum_L]
      ring
    exact family2_fourth_ideal_align d hd p hp_gt2 hp_bad_spec htau_spec
      (L.theta3 p hp : ZMod p) (L.theta3 p hp).ne_zero
      (L.theta3_cube p hp)
      (L.theta4_eq p hp)
      hc_L
      hlin_L

end Cl3SecondMoment
end
