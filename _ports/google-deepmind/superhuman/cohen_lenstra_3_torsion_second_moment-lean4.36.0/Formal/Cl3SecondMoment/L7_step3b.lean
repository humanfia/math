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
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_euler_prod_sum
import Formal.Cl3SecondMoment.L6_5a
import Formal.Cl3SecondMoment.L6_5b
import Formal.Cl3SecondMoment.L7_box_count
import Formal.Cl3SecondMoment.L7_div_mult
import Formal.Cl3SecondMoment.L7_master_fiber
import Formal.Cl3SecondMoment.L7_step2_euler
import Formal.Cl3SecondMoment.L7_step3b_avg
import Formal.Cl3SecondMoment.L7_step3b_euler
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.D_shiu_split

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma two_le_thresholdB1 : (2 : ℝ) ≤ thresholdB1 := by
  unfold thresholdB1
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2 : (2 : ℝ) ^ (100 : ℕ) + 1 ≤ Real.exp ((2 : ℝ) ^ (100 : ℕ)) :=
    Real.add_one_le_exp _
  linarith

private lemma ncard_biUnion_finset_le {ι α : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Set α) (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).Finite ∧ (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).Finite := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hfin_s, hcard_s⟩ := ih hfs
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ (⋃ i ∈ s, f i) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, hi, hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hi, hx⟩
    rw [hunion, Finset.sum_insert ha]
    exact ⟨hfa.union hfin_s, (Set.ncard_union_le (f a) _).trans (Nat.add_le_add_left hcard_s _)⟩

private lemma prod_prime_pow_primeFactors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {k : ℕ → ℕ} (hk : ∀ p ∈ s, 1 ≤ k p) :
    (∏ p ∈ s, p ^ k p).primeFactors = s := by
  have hne : (∏ p ∈ s, p ^ k p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs p hp).ne_zero
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hprime : Prime p := Nat.prime_iff.mp hp
    rcases (hprime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq, hdvd_q⟩
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hdvd_q
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq
    exact heq ▸ hq
  · intro hp
    have hpr : p.Prime := hs p hp
    have hdvd1 : p ∣ p ^ k p := dvd_pow_self p (by have := hk p hp; omega)
    have hdvd2 : p ^ k p ∣ ∏ q ∈ s, q ^ k q := Finset.dvd_prod_of_mem _ hp
    exact ⟨hpr, hdvd1.trans hdvd2, hne⟩

private lemma coprime_prime_pow_prod {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    {p : ℕ} (hp : p.Prime) (hps : p ∉ s) (k : ℕ → ℕ) :
    Nat.Coprime (p ^ k p) (∏ q ∈ s, q ^ k q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun h => hps (h ▸ hq)
  exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow _ _

private lemma prod_prime_pow_div_totient {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {k : ℕ → ℕ} (hk : ∀ p ∈ s, 1 ≤ k p) :
    ((∏ p ∈ s, p ^ k p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ s, p ^ k p) : ℝ) =
      ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hk' : ∀ q ∈ s, 1 ≤ k q := fun q hq => hk q (Finset.mem_insert_of_mem hq)
    have hkp : 1 ≤ k p := hk p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime (p ^ k p) (∏ q ∈ s, q ^ k q) :=
      coprime_prime_pow_prod hs' hp hps k
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hs' hk']
    congr 1
    rw [Nat.totient_prime_pow hp (by omega : 0 < k p)]
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
      linarith
    have hpow_eq : (p ^ k p : ℕ) = p ^ (k p - 1) * p := by
      conv_lhs => rw [show k p = (k p - 1) + 1 by omega, pow_succ]
    rw [hpow_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hpow_ne : ((p ^ (k p - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

private lemma tauK4_prod_prime_pow {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (k : ℕ → ℕ) :
    tauK 4 (∏ p ∈ s, p ^ k p) = ∏ p ∈ s, tauK 4 (p ^ k p) := by
  classical
  have hmult := pow_omega_le_tau_pow.2.2.1 4 (by omega)
  induction s using Finset.induction_on with
  | empty =>
    simpa using hmult.1
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ k p) (∏ q ∈ s, q ^ k q) :=
      coprime_prime_pow_prod hs' hp hps k
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hmult.2 _ _ hcop, ih hs']

private lemma spec_Mbad_primeFactors (S : BadPrimeSpec) :
    S.Mbad.primeFactors = S.primes :=
  prod_prime_pow_primeFactors (fun _ hp => S.prime_of_mem_primes hp)
    (fun _ hp => (S.isCandidate_tau hp).e_pos)

private lemma spec_smallOmega_Mbad (S : BadPrimeSpec) :
    smallOmega S.Mbad = S.primes.card := by
  unfold smallOmega
  rw [spec_Mbad_primeFactors]

private lemma spec_Q3Star_primeFactors (S : BadPrimeSpec) :
    S.Q3Star.primeFactors = S.primesQ3Star := by
  have hq : S.Q3Star = ∏ p ∈ S.primesQ3Star, p ^ 1 := by
    unfold BadPrimeSpec.Q3Star
    simp
  rw [hq]
  exact prod_prime_pow_primeFactors
    (fun _ hp => S.prime_of_mem_primes (Finset.mem_filter.mp hp).1)
    (fun _ _ => le_rfl)

private lemma spec_smallOmega_Q3Star_le (S : BadPrimeSpec) :
    smallOmega S.Q3Star ≤ smallOmega S.Mbad := by
  unfold smallOmega
  rw [spec_Q3Star_primeFactors, spec_Mbad_primeFactors]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma spec_Mbad_div_totient (S : BadPrimeSpec) :
    (S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ) =
      ∏ p ∈ S.primes, ((p : ℝ) / ((p : ℝ) - 1)) :=
  prod_prime_pow_div_totient (fun _ hp => S.prime_of_mem_primes hp)
    (fun _ hp => (S.isCandidate_tau hp).e_pos)

private lemma spec_coprime_gExt {g0 : ℕ} {S : BadPrimeSpec} (hcop : Nat.Coprime g0 S.Mbad) :
    Nat.Coprime g0 S.gExt := by
  unfold BadPrimeSpec.gExt
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp).1
  have hdvd : p ∣ S.Mbad := by
    have he : 1 ≤ (S.tau p).e := (S.isCandidate_tau hp_mem).e_pos
    exact (dvd_pow_self p (by omega)).trans
      (Finset.dvd_prod_of_mem (fun q => q ^ (S.tau q).e) hp_mem)
  exact (hcop.coprime_dvd_right hdvd).pow_right _

private lemma spec_tauK4_gExt_div (S : BadPrimeSpec) :
    (tauK 4 S.gExt : ℝ) / (S.gExt : ℝ) =
      ∏ p ∈ S.primes,
        (((tauK 4 (p ^ (S.tau p).extra) : ℝ) / ((p : ℝ) ^ (S.tau p).extra)) ^
          (if (S.tau p).e < (S.tau p).extra then (1 : ℕ) else 0)) := by
  have h1 : (tauK 4 S.gExt : ℝ) / (S.gExt : ℝ) =
      ∏ p ∈ S.primes.filter (fun p => (S.tau p).e < (S.tau p).extra),
        ((tauK 4 (p ^ (S.tau p).extra) : ℝ) / ((p : ℝ) ^ (S.tau p).extra)) := by
    unfold BadPrimeSpec.gExt
    rw [tauK4_prod_prime_pow
      (fun _ hp => S.prime_of_mem_primes (Finset.mem_filter.mp hp).1),
      Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  rw [h1]
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not S.primes (fun p => (S.tau p).e < (S.tau p).extra)]
  have hnot :
      ∏ p ∈ S.primes.filter (fun p => ¬ (S.tau p).e < (S.tau p).extra),
        (((tauK 4 (p ^ (S.tau p).extra) : ℝ) / ((p : ℝ) ^ (S.tau p).extra)) ^
          (if (S.tau p).e < (S.tau p).extra then (1 : ℕ) else 0)) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [if_neg (Finset.mem_filter.mp hp).2, pow_zero]
  rw [hnot, mul_one]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [if_pos (Finset.mem_filter.mp hp).2, pow_one]

private lemma spec_Q3Star_sq_eq (S : BadPrimeSpec) :
    (S.Q3Star : ℝ) ^ 2 =
      ∏ p ∈ S.primes, (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then (2 : ℤ) else 0) := by
  unfold BadPrimeSpec.Q3Star BadPrimeSpec.primesQ3Star
  rw [Nat.cast_prod, ← Finset.prod_pow]
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not S.primes (fun p => IsTypeQ3Star p (S.tau p))]
  have hnot :
      ∏ p ∈ S.primes.filter (fun p => ¬ IsTypeQ3Star p (S.tau p)),
        (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then (2 : ℤ) else 0) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [if_neg (Finset.mem_filter.mp hp).2, zpow_zero]
  rw [hnot, mul_one]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [if_pos (Finset.mem_filter.mp hp).2]
  norm_cast

private lemma spec_Q3Star_rpow_neg_quarter (S : BadPrimeSpec) :
    (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) =
      ∏ p ∈ S.primes,
        (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) := by
  unfold BadPrimeSpec.Q3Star BadPrimeSpec.primesQ3Star
  rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not S.primes (fun p => IsTypeQ3Star p (S.tau p))]
  have hnot :
      ∏ p ∈ S.primes.filter (fun p => ¬ IsTypeQ3Star p (S.tau p)),
        (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [if_neg (Finset.mem_filter.mp hp).2, Real.rpow_zero]
  rw [hnot, mul_one]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [if_pos (Finset.mem_filter.mp hp).2]

private def fg0 (g0 : ℕ) : ℝ :=
  (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) * (Nat.totient g0 : ℝ))

private def localW0 (p : ℕ) (τ : LocalType) : ℝ :=
  3 * ((p : ℝ) / ((p : ℝ) - 1)) *
    ((p : ℝ) ^ ((if IsTypeQ3Star p τ then (2 : ℤ) else 0) - (τ.e : ℤ) - (τ.a : ℤ))) *
    (((tauK 4 (p ^ τ.extra) : ℝ) / ((p : ℝ) ^ τ.extra)) ^
      (if τ.e < τ.extra then (1 : ℕ) else 0))

private def localW2 (p : ℕ) (τ : LocalType) : ℝ :=
  21 * ((p : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s2Star p τ)

private def localW3 (p : ℕ) (τ : LocalType) : ℝ :=
  21 * ((p : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s3Star p τ)

private lemma localW0_nonneg {p : ℕ} (hp : p.Prime) (τ : LocalType) : 0 ≤ localW0 p τ := by
  unfold localW0
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hz_pos : 0 < (p : ℝ) ^ ((if IsTypeQ3Star p τ then (2 : ℤ) else 0) - (τ.e : ℤ) - (τ.a : ℤ)) :=
    zpow_pos hp_pos _
  positivity

private lemma localW2_nonneg {p : ℕ} (hp : p.Prime) (τ : LocalType) : 0 ≤ localW2 p τ := by
  unfold localW2
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  positivity

private lemma localW3_nonneg {p : ℕ} (hp : p.Prime) (τ : LocalType) : 0 ≤ localW3 p τ := by
  unfold localW3
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  positivity

private lemma spec_0d_weight_eq (S : BadPrimeSpec) :
    ((3 : ℝ) ^ (smallOmega S.Mbad) * (S.Q3Star : ℝ) ^ 2 *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
      ((tauK 4 S.gExt : ℝ) / (S.gExt : ℝ)) =
      ∏ p ∈ S.primes, localW0 p (S.tau p) := by
  rw [spec_smallOmega_Mbad, spec_Q3Star_sq_eq, spec_Mbad_div_totient, spec_tauK4_gExt_div]
  have h3 : (3 : ℝ) ^ S.primes.card = ∏ _p ∈ S.primes, (3 : ℝ) := by simp
  have hAM : (S.A0 : ℝ) * (S.Mbad : ℝ) =
      ∏ p ∈ S.primes, ((p : ℝ) ^ (S.tau p).a * (p : ℝ) ^ (S.tau p).e) := by
    unfold BadPrimeSpec.A0 BadPrimeSpec.Mbad
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Nat.cast_pow]
  rw [h3, hAM, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  unfold localW0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (S.prime_of_mem_primes hp).pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  set c : ℤ := if IsTypeQ3Star p (S.tau p) then 2 else 0
  have hzpow :
      (p : ℝ) ^ c / ((p : ℝ) ^ (S.tau p).a * (p : ℝ) ^ (S.tau p).e) =
        (p : ℝ) ^ (c - ((S.tau p).e : ℤ) - ((S.tau p).a : ℤ)) := by
    rw [← zpow_natCast (p : ℝ) (S.tau p).a, ← zpow_natCast (p : ℝ) (S.tau p).e,
      ← zpow_add₀ hp_ne, ← zpow_sub₀ hp_ne]
    congr 1
    ring
  calc (3 * (p : ℝ) ^ c * ((p : ℝ) / ((p : ℝ) - 1)) /
          ((p : ℝ) ^ (S.tau p).a * (p : ℝ) ^ (S.tau p).e)) *
        (((tauK 4 (p ^ (S.tau p).extra) : ℝ) / ((p : ℝ) ^ (S.tau p).extra)) ^
          (if (S.tau p).e < (S.tau p).extra then (1 : ℕ) else 0))
      = (3 * ((p : ℝ) / ((p : ℝ) - 1)) *
          ((p : ℝ) ^ c / ((p : ℝ) ^ (S.tau p).a * (p : ℝ) ^ (S.tau p).e))) *
        (((tauK 4 (p ^ (S.tau p).extra) : ℝ) / ((p : ℝ) ^ (S.tau p).extra)) ^
          (if (S.tau p).e < (S.tau p).extra then (1 : ℕ) else 0)) := by ring
    _ = (3 * ((p : ℝ) / ((p : ℝ) - 1)) *
          ((p : ℝ) ^ (c - ((S.tau p).e : ℤ) - ((S.tau p).a : ℤ)))) *
        (((tauK 4 (p ^ (S.tau p).extra) : ℝ) / ((p : ℝ) ^ (S.tau p).extra)) ^
          (if (S.tau p).e < (S.tau p).extra then (1 : ℕ) else 0)) := by rw [hzpow]

private lemma spec_2d_weight_le (S : BadPrimeSpec) :
    ((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
      ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) /
      (∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) ≤
      ∏ p ∈ S.primes, localW2 p (S.tau p) := by
  have h37 : (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) ≤
      (21 : ℝ) ^ (smallOmega S.Mbad) := by
    have h7 : (7 : ℝ) ^ (smallOmega S.Q3Star) ≤ (7 : ℝ) ^ (smallOmega S.Mbad) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (spec_smallOmega_Q3Star_le S)
    calc (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star)
        ≤ (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Mbad) := by gcongr
      _ = (3 * 7 : ℝ) ^ (smallOmega S.Mbad) := (mul_pow 3 7 _).symm
      _ = (21 : ℝ) ^ (smallOmega S.Mbad) := by norm_num
  have hden_pos : (0 : ℝ) <
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (S.prime_of_mem_primes hp).pos) _
  have hrest_nn : (0 : ℝ) ≤
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
      ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) := by positivity
  have hstep1 :
      ((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
        (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) /
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) ≤
      ((21 : ℝ) ^ (smallOmega S.Mbad) *
        (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) /
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) := by
    have hmul :
        (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) ≤
        (21 : ℝ) ^ (smallOmega S.Mbad) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) :=
      mul_le_mul_of_nonneg_right h37 hrest_nn
    have hnum :
        (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
          (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) ≤
        (21 : ℝ) ^ (smallOmega S.Mbad) *
          (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) := by
      linarith
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  refine hstep1.trans_eq ?_
  have hMbad_ne : (S.Mbad : ℝ) ≠ 0 := by exact_mod_cast S.Mbad_ne_zero
  have hcancel : (S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)) = 1 / (S.A0 : ℝ) := by
    field_simp
  rw [hcancel, spec_smallOmega_Mbad, spec_Q3Star_rpow_neg_quarter, spec_Mbad_div_totient]
  have h21 : (21 : ℝ) ^ S.primes.card = ∏ _p ∈ S.primes, (21 : ℝ) := by simp
  have hA0 : (S.A0 : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a := by
    unfold BadPrimeSpec.A0
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  rw [h21, hA0]
  have hrearr :
      ((∏ _p ∈ S.primes, (21 : ℝ)) *
        (∏ p ∈ S.primes, (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0)) *
        (∏ p ∈ S.primes, ((p : ℝ) / ((p : ℝ) - 1))) *
        (1 / (∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a))) /
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) =
      ((∏ _p ∈ S.primes, (21 : ℝ)) *
        (∏ p ∈ S.primes, ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ S.primes, (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0))) /
        ((∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a) *
         (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) := by
    ring
  rw [hrearr, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  unfold localW2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (S.prime_of_mem_primes hp).pos
  have hplin : p ∣ S.Plin ↔ IsTypePlin p (S.tau p) := by
    rw [S.dvd_Plin_iff (S.prime_of_mem_primes hp)]
    exact and_iff_right hp
  have ha_le : (S.tau p).a ≤ (S.tau p).s2 := by
    unfold LocalType.s2
    omega
  have hrpow :
      (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) /
        ((p : ℝ) ^ (S.tau p).a *
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) =
        (p : ℝ) ^ (-s2Star p (S.tau p)) := by
    rw [← Real.rpow_natCast (p : ℝ) (S.tau p).a,
      ← Real.rpow_natCast (p : ℝ) ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)),
      ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
    congr 1
    unfold s2Star
    rw [Nat.cast_add, Nat.cast_sub ha_le]
    by_cases h1 : IsTypePlin p (S.tau p)
    · by_cases h2 : IsTypeQ3Star p (S.tau p)
      · exact absurd h2 (not_isTypeQ3Star_of_isTypePlin h1)
      · rw [if_pos (hplin.mpr h1), if_pos h1, if_neg h2, if_neg h2]
        push_cast
        ring
    · by_cases h2 : IsTypeQ3Star p (S.tau p)
      · rw [if_neg (fun h => h1 (hplin.mp h)), if_neg h1, if_pos h2, if_pos h2]
        push_cast
        ring
      · rw [if_neg (fun h => h1 (hplin.mp h)), if_neg h1, if_neg h2, if_neg h2]
        push_cast
        ring
  calc 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
        (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) /
        ((p : ℝ) ^ (S.tau p).a *
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))
      = 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
        ((p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) /
          ((p : ℝ) ^ (S.tau p).a *
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) := by ring
    _ = 21 * ((p : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s2Star p (S.tau p)) := by rw [hrpow]

private lemma spec_3d_weight_le (S : BadPrimeSpec) :
    ((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
      ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) /
      (∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) ≤
      ∏ p ∈ S.primes, localW3 p (S.tau p) := by
  have h37 : (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) ≤
      (21 : ℝ) ^ (smallOmega S.Mbad) := by
    have h7 : (7 : ℝ) ^ (smallOmega S.Q3Star) ≤ (7 : ℝ) ^ (smallOmega S.Mbad) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (spec_smallOmega_Q3Star_le S)
    calc (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star)
        ≤ (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Mbad) := by gcongr
      _ = (3 * 7 : ℝ) ^ (smallOmega S.Mbad) := (mul_pow 3 7 _).symm
      _ = (21 : ℝ) ^ (smallOmega S.Mbad) := by norm_num
  have hden_pos : (0 : ℝ) <
      ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) :=
    Finset.prod_pos fun p hp => zpow_pos (by exact_mod_cast (S.prime_of_mem_primes hp).pos) _
  have hrest_nn : (0 : ℝ) ≤
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
      ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) := by positivity
  have hstep1 :
      ((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
        (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) /
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) ≤
      ((21 : ℝ) ^ (smallOmega S.Mbad) *
        (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) /
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) := by
    have hmul :
        (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) ≤
        (21 : ℝ) ^ (smallOmega S.Mbad) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) :=
      mul_le_mul_of_nonneg_right h37 hrest_nn
    have hnum :
        (3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
          (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) ≤
        (21 : ℝ) ^ (smallOmega S.Mbad) *
          (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) := by
      linarith
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  refine hstep1.trans_eq ?_
  have hMbad_ne : (S.Mbad : ℝ) ≠ 0 := by exact_mod_cast S.Mbad_ne_zero
  have hcancel : (S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)) = 1 / (S.A0 : ℝ) := by
    field_simp
  rw [hcancel, spec_smallOmega_Mbad, spec_Q3Star_rpow_neg_quarter, spec_Mbad_div_totient]
  have h21 : (21 : ℝ) ^ S.primes.card = ∏ _p ∈ S.primes, (21 : ℝ) := by simp
  have hA0 : (S.A0 : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a := by
    unfold BadPrimeSpec.A0
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  rw [h21, hA0]
  have hrearr :
      ((∏ _p ∈ S.primes, (21 : ℝ)) *
        (∏ p ∈ S.primes, (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0)) *
        (∏ p ∈ S.primes, ((p : ℝ) / ((p : ℝ) - 1))) *
        (1 / (∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a))) /
        (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) =
      ((∏ _p ∈ S.primes, (21 : ℝ)) *
        (∏ p ∈ S.primes, ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ S.primes, (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0))) /
        ((∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a) *
         (∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) := by
    ring
  rw [hrearr, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  unfold localW3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (S.prime_of_mem_primes hp).pos
  have hplin : p ∣ S.Plin ↔ IsTypePlin p (S.tau p) := by
    rw [S.dvd_Plin_iff (S.prime_of_mem_primes hp)]
    exact and_iff_right hp
  have hrpow :
      (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) /
        ((p : ℝ) ^ (S.tau p).a *
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) =
        (p : ℝ) ^ (-s3Star p (S.tau p)) := by
    rw [← Real.rpow_natCast (p : ℝ) (S.tau p).a,
      ← Real.rpow_intCast (p : ℝ)
        ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)),
      ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
    congr 1
    unfold s3Star
    push_cast
    by_cases h1 : IsTypePlin p (S.tau p)
    · by_cases h2 : IsTypeQ3Star p (S.tau p)
      · exact absurd h2 (not_isTypeQ3Star_of_isTypePlin h1)
      · rw [if_pos (hplin.mpr h1), if_pos h1, if_neg h2, if_neg h2]
        ring
    · by_cases h2 : IsTypeQ3Star p (S.tau p)
      · rw [if_neg (fun h => h1 (hplin.mp h)), if_neg h1, if_pos h2, if_pos h2]
        ring
      · rw [if_neg (fun h => h1 (hplin.mp h)), if_neg h1, if_neg h2, if_neg h2]
        ring
  calc 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
        (p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) /
        ((p : ℝ) ^ (S.tau p).a *
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))
      = 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
        ((p : ℝ) ^ (if IsTypeQ3Star p (S.tau p) then -(1 / 4 : ℝ) else 0) /
          ((p : ℝ) ^ (S.tau p).a *
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) := by ring
    _ = 21 * ((p : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s3Star p (S.tau p)) := by rw [hrpow]

private def localTypesBounded (E : ℕ) : Finset LocalType :=
  let I : Finset ℕ := Finset.Icc 0 E
  ((((((((I ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I) ×ˢ I).image fun x =>
    ⟨x.1.1.1.1.1.1.1.1, x.1.1.1.1.1.1.1.2, x.1.1.1.1.1.1.2, x.1.1.1.1.1.2,
     x.1.1.1.1.2, x.1.1.1.2, x.1.1.2, x.1.2, x.2⟩

private lemma mem_localTypesBounded {E : ℕ} {τ : LocalType}
    (he : τ.e ≤ E) (ha : τ.a ≤ E) (hb2 : τ.b2 ≤ E) (hb3 : τ.b3 ≤ E) (hb4 : τ.b4 ≤ E)
    (hf2 : τ.f2 ≤ E) (hf3 : τ.f3 ≤ E) (hf4 : τ.f4 ≤ E) (hex : τ.extra ≤ E) :
    τ ∈ localTypesBounded E := by
  unfold localTypesBounded
  refine Finset.mem_image.mpr
    ⟨((((((((τ.e, τ.a), τ.b2), τ.b3), τ.b4), τ.f2), τ.f3), τ.f4), τ.extra), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

private def admTypes (E p : ℕ) : Finset LocalType :=
  open scoped Classical in
  (localTypesBounded E).filter (fun τ => IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E)

private lemma mem_admTypes_iff (E p : ℕ) (τ : LocalType) :
    τ ∈ admTypes E p ↔ IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E := by
  classical
  unfold admTypes
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hc := h.1.isValid.isCandidate
  exact mem_localTypesBounded h.2.1 (hc.a_le.trans h.2.1) (hc.b2_le.trans h.2.1)
    (hc.b3_le.trans h.2.1) (hc.b4_le.trans h.2.1) (hc.f2_le.trans h.2.1)
    (hc.f3_le.trans h.2.1) (hc.f4_le.trans h.2.1) h.2.2

private lemma sum_admTypes_eq_tsum (E p : ℕ) (f : LocalType → ℝ) :
    ∑ τ ∈ admTypes E p, f τ =
      ∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}, f τ.1 := by
  let e : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E} ≃
      {τ : LocalType // τ ∈ admTypes E p} :=
    Equiv.subtypeEquivRight (fun τ => (mem_admTypes_iff E p τ).symm)
  symm
  calc ∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}, f τ.1
      = ∑' y : {τ : LocalType // τ ∈ admTypes E p}, f y.1 :=
        Equiv.tsum_eq e (fun y => f y.1)
    _ = ∑ y : {τ : LocalType // τ ∈ admTypes E p}, f y.1 := by
        rw [tsum_fintype]
    _ = ∑ τ ∈ admTypes E p, f τ :=
        Finset.sum_coe_sort (admTypes E p) f

private abbrev SpecIdx (P : Finset ℕ) (E : ℕ) :
    Finset (Σ Q : Finset ℕ, ∀ p ∈ Q, LocalType) :=
  P.powerset.sigma (fun Q => Q.pi (fun p => admTypes E p))

private def specOfIdx (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (x : Σ Q : Finset ℕ, ∀ p ∈ Q, LocalType) (hx : x ∈ SpecIdx P E) : BadPrimeSpec :=
  BadPrimeSpec.ofPrimes x.1
    (fun p => if hp : p ∈ x.1 then x.2 p hp else ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (fun p hp => hP p (Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).1 hp))
    (fun p hp => by
      rw [dif_pos hp]
      exact ((mem_admTypes_iff E p _).mp
        (Finset.mem_pi.mp (Finset.mem_sigma.mp hx).2 p hp)).1.isValid.isCandidate)

private lemma specOfIdx_primes (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (x : Σ Q : Finset ℕ, ∀ p ∈ Q, LocalType) (hx : x ∈ SpecIdx P E) :
    (specOfIdx P hP E x hx).primes = x.1 :=
  BadPrimeSpec.ofPrimes_primes _ _ _ _

private lemma specOfIdx_tau (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (x : Σ Q : Finset ℕ, ∀ p ∈ Q, LocalType) (hx : x ∈ SpecIdx P E)
    {p : ℕ} (hp : p ∈ x.1) :
    (specOfIdx P hP E x hx).tau p = x.2 p hp := by
  unfold specOfIdx
  rw [BadPrimeSpec.ofPrimes_tau _ _ _ _ hp, dif_pos hp]

private lemma specOfIdx_inj (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (x y : {z // z ∈ SpecIdx P E})
    (h : specOfIdx P hP E x.1 x.2 = specOfIdx P hP E y.1 y.2) : x = y := by
  rcases x with ⟨⟨Q1, f1⟩, hx⟩
  rcases y with ⟨⟨Q2, f2⟩, hy⟩
  have hQ : Q1 = Q2 := by
    have hp := congrArg BadPrimeSpec.primes h
    rwa [specOfIdx_primes, specOfIdx_primes] at hp
  subst hQ
  apply Subtype.ext
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext p hp
  have ht := congrArg (fun S => S.tau p) h
  rwa [specOfIdx_tau P hP E ⟨Q1, f1⟩ hx hp, specOfIdx_tau P hP E ⟨Q1, f2⟩ hy hp] at ht

private def admSpecs (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ) : Finset BadPrimeSpec :=
  (SpecIdx P E).attach.image (fun x => specOfIdx P hP E x.1 x.2)

private lemma mem_admSpecs_iff (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (S : BadPrimeSpec) :
    S ∈ admSpecs P hP E ↔
      S.primes ⊆ P ∧ ∀ p ∈ S.primes,
        IsAdmissibleLocalType p (S.tau p) ∧ (S.tau p).e ≤ E ∧ (S.tau p).extra ≤ E := by
  unfold admSpecs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx⟩, _, rfl⟩
    rw [specOfIdx_primes]
    refine ⟨Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).1, fun p hp => ?_⟩
    rw [specOfIdx_tau P hP E x hx hp]
    exact (mem_admTypes_iff E p _).mp (Finset.mem_pi.mp (Finset.mem_sigma.mp hx).2 p hp)
  · rintro ⟨hsub, htau⟩
    let x : Σ Q : Finset ℕ, ∀ p ∈ Q, LocalType := ⟨S.primes, fun p _ => S.tau p⟩
    have hx : x ∈ SpecIdx P E := by
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.mem_pi.mpr fun p hp => ?_⟩
      exact (mem_admTypes_iff E p _).mpr (htau p hp)
    refine ⟨⟨x, hx⟩, Finset.mem_attach _ _, ?_⟩
    refine BadPrimeSpec.ext_primes (specOfIdx_primes P hP E x hx) fun p hp => ?_
    have hp' : p ∈ x.1 := by rwa [specOfIdx_primes] at hp
    exact specOfIdx_tau P hP E x hx hp'

private lemma sum_admSpecs_prod_eq_euler
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (w : ℕ → LocalType → ℝ)
    (hw : ∀ p ∈ P, ∀ τ ∈ admTypes E p, 0 ≤ w p τ) :
    ∑ S ∈ admSpecs P hP E, (∏ p ∈ S.primes, w p (S.tau p)) =
      ∏ p ∈ P, (1 + ∑ τ ∈ admTypes E p, w p τ) := by
  unfold admSpecs
  rw [Finset.sum_image (fun x _ y _ h => specOfIdx_inj P hP E x y h)]
  have hcongr :
      ∑ x ∈ (SpecIdx P E).attach,
        ∏ p ∈ (specOfIdx P hP E x.1 x.2).primes, w p ((specOfIdx P hP E x.1 x.2).tau p) =
      ∑ x ∈ (SpecIdx P E).attach,
        ∏ p ∈ x.1.1.attach, w p.1 (x.1.2 p.1 p.2) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [specOfIdx_primes, ← Finset.prod_attach x.1.1 (fun p => w p ((specOfIdx P hP E x.1 x.2).tau p))]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [specOfIdx_tau P hP E x.1 x.2 p.2]
  rw [hcongr, Finset.sum_attach (SpecIdx P E) (fun x => ∏ p ∈ x.1.attach, w p.1 (x.2 p.1 p.2))]
  exact (spec_sum_eq_euler_prod P hP (admTypes E) w hw).1

private lemma sum_admSpecs_localW0_eq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ) :
    ∑ S ∈ admSpecs P hP E, (∏ p ∈ S.primes, localW0 p (S.tau p)) =
      ∏ p ∈ P,
        (1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
            ((p : ℝ) ^ ((if IsTypeQ3Star p τ.1 then (2 : ℤ) else 0) - (τ.1.e : ℤ) - (τ.1.a : ℤ))) *
            (((tauK 4 (p ^ τ.1.extra) : ℝ) / ((p : ℝ) ^ τ.1.extra)) ^
              (if τ.1.e < τ.1.extra then (1 : ℕ) else 0)))) := by
  rw [sum_admSpecs_prod_eq_euler P hP E localW0 (fun p hp τ _ => localW0_nonneg (hP p hp) τ)]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  have hpull : ∑ τ ∈ admTypes E p, localW0 p τ =
      3 * ((p : ℝ) / ((p : ℝ) - 1)) *
        ∑ τ ∈ admTypes E p,
          ((p : ℝ) ^ ((if IsTypeQ3Star p τ then (2 : ℤ) else 0) - (τ.e : ℤ) - (τ.a : ℤ))) *
          (((tauK 4 (p ^ τ.extra) : ℝ) / ((p : ℝ) ^ τ.extra)) ^
            (if τ.e < τ.extra then (1 : ℕ) else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold localW0
    ring
  rw [hpull, sum_admTypes_eq_tsum]

private lemma sum_admSpecs_localW2_eq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ) :
    ∑ S ∈ admSpecs P hP E, (∏ p ∈ S.primes, localW2 p (S.tau p)) =
      ∏ p ∈ P,
        (1 + 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
            (p : ℝ) ^ (-s2Star p τ.1))) := by
  rw [sum_admSpecs_prod_eq_euler P hP E localW2 (fun p hp τ _ => localW2_nonneg (hP p hp) τ)]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  have hpull : ∑ τ ∈ admTypes E p, localW2 p τ =
      21 * ((p : ℝ) / ((p : ℝ) - 1)) * ∑ τ ∈ admTypes E p, (p : ℝ) ^ (-s2Star p τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold localW2
    ring
  rw [hpull, sum_admTypes_eq_tsum]

private lemma sum_admSpecs_localW3_eq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ) :
    ∑ S ∈ admSpecs P hP E, (∏ p ∈ S.primes, localW3 p (S.tau p)) =
      ∏ p ∈ P,
        (1 + 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E}),
            (p : ℝ) ^ (-s3Star p τ.1))) := by
  rw [sum_admSpecs_prod_eq_euler P hP E localW3 (fun p hp τ _ => localW3_nonneg (hP p hp) τ)]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  have hpull : ∑ τ ∈ admTypes E p, localW3 p τ =
      21 * ((p : ℝ) / ((p : ℝ) - 1)) * ∑ τ ∈ admTypes E p, (p : ℝ) ^ (-s3Star p τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold localW3
    ring
  rw [hpull, sum_admTypes_eq_tsum]

private lemma dyad_bounds_of_ne_zero {n m : ℕ} (hn : n ≠ 0) (hm : dyadExp n = m) :
    2 ^ m ≤ n ∧ n < 2 * 2 ^ m := by
  unfold dyadExp at hm
  subst hm
  refine ⟨Nat.pow_log_le_self 2 hn, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [pow_succ'] at h
  exact h

private lemma datum_boxR1_coord_bounds {B : ℝ} (hB2 : 2 ≤ B) {b1 : BoxR1}
    {p : Rank2Pair} {d : Rank2Datum p} (hD_lo : B ^ 4 ≤ (p.D : ℝ))
    (hD_hi : (p.D : ℝ) < 2 * B ^ 4) (hd_nondeg : d.IsNondeg) (hbox : d.toBoxR1 = b1) :
    (b1.V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (b1.V : ℤ) ∧
    b1.Q2' ≤ d.q2.natAbs ∧ d.q2.natAbs < 2 * b1.Q2' ∧
    b1.Q3' ≤ d.q3.natAbs ∧ d.q3.natAbs < 2 * b1.Q3' ∧
    b1.Q4' ≤ d.q4.natAbs ∧ d.q4.natAbs < 2 * b1.Q4' ∧
    b1.M ≤ (d.q2 * d.q3 * d.q4 - d.v1 ^ 3).natAbs ∧
    (d.q2 * d.q3 * d.q4 - d.v1 ^ 3).natAbs < 2 * b1.M := by
  have hdiv := datum_divisibilities_and_mult.1 B hB2 d hD_lo hD_hi hd_nondeg
  rcases hdiv.2.2.2.2.2.2.2.2.2 with ⟨v1', q2', q3', q4', _, hq2_eq, hq3_eq, hq4_eq, _,
    hq2'_ne, hq3'_ne, hq4'_ne, _⟩
  have hq2_ne : d.q2 ≠ 0 := by
    rw [hq2_eq]
    exact mul_ne_zero (by exact_mod_cast d.badPrimeSpec.B2_pos.ne') hq2'_ne
  have hq3_ne : d.q3 ≠ 0 := by
    rw [hq3_eq]
    exact mul_ne_zero (by exact_mod_cast d.badPrimeSpec.B3_pos.ne') hq3'_ne
  have hq4_ne : d.q4 ≠ 0 := by
    rw [hq4_eq]
    exact mul_ne_zero (by exact_mod_cast d.badPrimeSpec.B4_pos.ne') hq4'_ne
  have hbox' := (d.toBoxR1_eq_iff b1).mp hbox
  have hv_nat := dyad_bounds_of_ne_zero (by have := hd_nondeg.1; omega) hbox'.2.2.2.2.1
  have hq2_nat := dyad_bounds_of_ne_zero (Int.natAbs_ne_zero.mpr hq2_ne) hbox'.2.2.2.2.2.1
  have hq3_nat := dyad_bounds_of_ne_zero (Int.natAbs_ne_zero.mpr hq3_ne) hbox'.2.2.2.2.2.2.1
  have hq4_nat := dyad_bounds_of_ne_zero (Int.natAbs_ne_zero.mpr hq4_ne) hbox'.2.2.2.2.2.2.2.1
  have hM_nat := dyad_bounds_of_ne_zero (Int.natAbs_ne_zero.mpr hd_nondeg.2.1)
    hbox'.2.2.2.2.2.2.2.2.1
  have hv_eq : (d.v1.natAbs : ℤ) = d.v1 := Int.natAbs_of_nonneg (by have := hd_nondeg.1; omega)
  refine ⟨?_, ?_, hq2_nat.1, hq2_nat.2, hq3_nat.1, hq3_nat.2, hq4_nat.1, hq4_nat.2,
    hM_nat.1, hM_nat.2⟩
  · change ((2 ^ b1.mV : ℕ) : ℤ) ≤ d.v1
    rw [← hv_eq]
    exact_mod_cast hv_nat.1
  · change d.v1 < 2 * ((2 ^ b1.mV : ℕ) : ℤ)
    rw [← hv_eq]
    exact_mod_cast hv_nat.2

private def boxFourTupleFinset (b1 : BoxR1) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let sV : Finset ℤ := Finset.Ico (b1.V : ℤ) (2 * (b1.V : ℤ))
  let sQ2 : Finset ℤ := Finset.Icc (-(2 * (b1.Q2' : ℤ))) (2 * (b1.Q2' : ℤ))
  let sQ3 : Finset ℤ := Finset.Icc (-(2 * (b1.Q3' : ℤ))) (2 * (b1.Q3' : ℤ))
  let sQ4 : Finset ℤ := Finset.Icc (-(2 * (b1.Q4' : ℤ))) (2 * (b1.Q4' : ℤ))
  sV ×ˢ (sQ2 ×ˢ (sQ3 ×ˢ sQ4))

private lemma mem_boxFourTupleFinset {b1 : BoxR1} {v1 q2 q3 q4 : ℤ}
    (hv1_lo : (b1.V : ℤ) ≤ v1) (hv1_hi : v1 < 2 * (b1.V : ℤ))
    (hq2_hi : q2.natAbs < 2 * b1.Q2')
    (hq3_hi : q3.natAbs < 2 * b1.Q3')
    (hq4_hi : q4.natAbs < 2 * b1.Q4') :
    (v1, q2, q3, q4) ∈ boxFourTupleFinset b1 := by
  unfold boxFourTupleFinset
  simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
  refine ⟨⟨hv1_lo, hv1_hi⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

private lemma datum_mem_admSpecs_and_g0 {B : ℝ} (hB2 : 2 ≤ B)
    {pair : Rank2Pair} (d : Rank2Datum pair)
    (hD_lo : B ^ 4 ≤ (pair.D : ℝ)) (hD_hi : (pair.D : ℝ) < 2 * B ^ 4)
    (hd_nondeg : d.IsNondeg)
    (hAM : (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)))
    (hD0 : (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100)) :
    let E : ℕ := Nat.floor B
    let P : Finset ℕ := (Finset.Icc 2 E).filter Nat.Prime
    let hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
    d.g0 ∈ Finset.Icc 1 E ∧
      d.badPrimeSpec ∈ admSpecs P hP E ∧
      Nat.Coprime d.g0 d.badPrimeSpec.Mbad := by
  intro E P hP
  have hdiv := datum_divisibilities_and_mult.1 B hB2 d hD_lo hD_hi hd_nondeg
  have hadm : IsAdmissibleSpec d.badPrimeSpec := hdiv.1
  have hcop : Nat.Coprime d.g0 d.badPrimeSpec.Mbad := hdiv.2.2.2.2.1
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB_pow100 : B ^ ((1 : ℝ) / 100) ≤ B := by
    calc B ^ ((1 : ℝ) / 100) ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      _ = B := Real.rpow_one B
  have hB_pow6 : B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ≤ B := by
    calc B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      _ = B := Real.rpow_one B
  have hD0_le_E : d.D0 ≤ E := by
    refine Nat.le_floor ?_
    exact hD0.trans hB_pow100
  have hMbad_le_E : d.Mbad ≤ E := by
    refine Nat.le_floor ?_
    have hA0_ge1 : (1 : ℝ) ≤ (d.A0 : ℝ) := by exact_mod_cast d.badPrimeSpec.A0_pos
    have hMbad_le_AM : (d.Mbad : ℝ) ≤ (d.A0 : ℝ) * (d.Mbad : ℝ) :=
      le_mul_of_one_le_left (by positivity) hA0_ge1
    exact hMbad_le_AM.trans (hAM.trans hB_pow6)
  have hg0_le_D0 : d.g0 ≤ d.D0 := by
    change d.g0 ≤ d.g0 * d.Eext
    exact Nat.le_mul_of_pos_right d.g0 d.badPrimeSpec.Eext_pos
  have hEext_le_D0 : d.Eext ≤ d.D0 := by
    change d.Eext ≤ d.g0 * d.Eext
    exact Nat.le_mul_of_pos_left d.Eext (by have := d.g0_pos; omega)
  refine ⟨Finset.mem_Icc.mpr ⟨d.g0_pos, hg0_le_D0.trans hD0_le_E⟩, ?_, hcop⟩
  rw [mem_admSpecs_iff]
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hpr : p.Prime := d.badPrimeSpec.prime_of_mem_primes hp
    have he_pos : 1 ≤ (d.badPrimeSpec.tau p).e := (d.badPrimeSpec.isCandidate_tau hp).e_pos
    have hp_dvd : p ∣ d.Mbad :=
      (dvd_pow_self p (by omega)).trans
        (Finset.dvd_prod_of_mem (fun q => q ^ (d.badPrimeSpec.tau q).e) hp)
    have hp_le : p ≤ d.Mbad := Nat.le_of_dvd d.badPrimeSpec.Mbad_pos hp_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp_le.trans hMbad_le_E⟩, hpr⟩
  · have hpr : p.Prime := d.badPrimeSpec.prime_of_mem_primes hp
    have he_le_pow : (d.badPrimeSpec.tau p).e ≤ p ^ (d.badPrimeSpec.tau p).e :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hpr.two_le _)
    have he_le_Mbad : p ^ (d.badPrimeSpec.tau p).e ≤ d.Mbad :=
      Nat.le_of_dvd d.badPrimeSpec.Mbad_pos
        (Finset.dvd_prod_of_mem (fun q => q ^ (d.badPrimeSpec.tau q).e) hp)
    have hex_le_pow : (d.badPrimeSpec.tau p).extra ≤ p ^ (d.badPrimeSpec.tau p).extra :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hpr.two_le _)
    have hex_le_Eext : p ^ (d.badPrimeSpec.tau p).extra ≤ d.Eext :=
      Nat.le_of_dvd d.badPrimeSpec.Eext_pos
        (Finset.dvd_prod_of_mem (fun q => q ^ (d.badPrimeSpec.tau q).extra) hp)
    exact ⟨hadm p hp, (he_le_pow.trans he_le_Mbad).trans hMbad_le_E,
      (hex_le_pow.trans hex_le_Eext).trans (hEext_le_D0.trans hD0_le_E)⟩

private lemma per_pair_step3b_bound
    (C_fib C_avg N4 A2D A3D VM : ℝ)
    (hC_fib : 0 < C_fib) (hC_avg : 0 < C_avg)
    (hN4 : 0 ≤ N4) (hA2D : 0 ≤ A2D) (hA3D : 0 ≤ A3D) (hVM : 0 < VM)
    (g0 : ℕ) (S : BadPrimeSpec) (hg0_pos : 1 ≤ g0) (hcop : Nat.Coprime g0 S.Mbad)
    (T : Finset (ℤ × ℤ × ℤ × ℤ)) (fibCard : (ℤ × ℤ × ℤ × ℤ) → ℝ)
    (hFib : ∀ t4 ∈ T,
      fibCard t4 ≤
        C_fib * (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
            (t4.2.2.1 * t4.2.1 ^ 2) : ℝ) *
          (3 : ℝ) ^ (smallOmega S.Mbad) *
          ((S.Q3Star : ℝ) ^ 2 +
            (7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              (A2D / VM) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                      (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
            (7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              (A3D / VM) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) ^ 3 *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                      (if p ∣ S.Plin then (1 : ℤ) else 0)))))))
    (hR0 :
      (∑ t4 ∈ T,
        (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
          (t4.2.2.1 * t4.2.1 ^ 2) : ℝ)) ≤
        C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          ((tauK 4 (g0 ^ 2 * S.gExt) : ℝ) / ((g0 ^ 2 * S.gExt : ℕ) : ℝ)))
    (hR23 :
      (∑ t4 ∈ T,
        (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
          (t4.2.2.1 * t4.2.1 ^ 2) : ℝ)) ≤
        C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ))) :
    ∑ t4 ∈ T, fibCard t4 ≤
      (C_fib * C_avg * N4) * (fg0 g0 * (∏ p ∈ S.primes, localW0 p (S.tau p))) +
      (C_fib * C_avg * ((N4 / VM) * A2D)) * (fg0 g0 * (∏ p ∈ S.primes, localW2 p (S.tau p))) +
      (C_fib * C_avg * ((N4 / VM) * A3D)) * (fg0 g0 * (∏ p ∈ S.primes, localW3 p (S.tau p))) := by
  set Rsum : ℝ := ∑ t4 ∈ T,
    (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
      (t4.2.2.1 * t4.2.1 ^ 2) : ℝ)
  set P2 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))
  set P3 : ℝ := ∏ p ∈ S.primes,
    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))
  have hP2_pos : 0 < P2 :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (S.prime_of_mem_primes hp).pos) _
  have hP3_pos : 0 < P3 :=
    Finset.prod_pos fun p hp => zpow_pos (by exact_mod_cast (S.prime_of_mem_primes hp).pos) _
  set K0 : ℝ := C_fib * (3 : ℝ) ^ (smallOmega S.Mbad) * (S.Q3Star : ℝ) ^ 2
  set K2 : ℝ := C_fib * (3 : ℝ) ^ (smallOmega S.Mbad) *
    ((7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      (A2D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) * P2)))
  set K3 : ℝ := C_fib * (3 : ℝ) ^ (smallOmega S.Mbad) *
    ((7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      (A3D / VM) * ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 * P3)))
  have hsum_le : ∑ t4 ∈ T, fibCard t4 ≤ K0 * Rsum + K2 * Rsum + K3 * Rsum := by
    calc ∑ t4 ∈ T, fibCard t4
        ≤ ∑ t4 ∈ T,
            (K0 * (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
                (t4.2.2.1 * t4.2.1 ^ 2) : ℝ) +
             K2 * (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
                (t4.2.2.1 * t4.2.1 ^ 2) : ℝ) +
             K3 * (rho3Count (S.Mgood (t4.2.1 * t4.2.2.1 * t4.2.2.2 - t4.1 ^ 3))
                (t4.2.2.1 * t4.2.1 ^ 2) : ℝ)) := by
          refine Finset.sum_le_sum fun t4 ht4 => (hFib t4 ht4).trans_eq ?_
          dsimp only [K0, K2, K3]
          ring
      _ = K0 * Rsum + K2 * Rsum + K3 * Rsum := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hg0_real_pos : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast (by omega : 0 < g0)
  have hg0_ge1 : (1 : ℝ) ≤ (g0 : ℝ) := by exact_mod_cast hg0_pos
  have hphi_pos : (0 : ℝ) < (Nat.totient g0 : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < g0)
  have hg0_ne : (g0 : ℝ) ≠ 0 := hg0_real_pos.ne'
  have hphi_ne : (Nat.totient g0 : ℝ) ≠ 0 := hphi_pos.ne'
  have hgExt_ne : (S.gExt : ℝ) ≠ 0 := by exact_mod_cast S.gExt_pos.ne'
  have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
  have hK2_nn : 0 ≤ K2 := by dsimp only [K2]; positivity
  have hK3_nn : 0 ≤ K3 := by dsimp only [K3]; positivity
  -- Bound K0 * Rsum
  have hB0 : K0 * Rsum ≤
      (C_fib * C_avg * N4) * (fg0 g0 * (∏ p ∈ S.primes, localW0 p (S.tau p))) := by
    have hcop_gExt : Nat.Coprime (g0 ^ 2) S.gExt := (spec_coprime_gExt hcop).pow_left 2
    have htau_split : tauK 4 (g0 ^ 2 * S.gExt) = tauK 4 (g0 ^ 2) * tauK 4 S.gExt :=
      (pow_omega_le_tau_pow.2.2.1 4 (by omega)).2 _ _ hcop_gExt
    have hg0_cancel :
        ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          ((tauK 4 (g0 ^ 2) : ℝ) * (tauK 4 S.gExt : ℝ) / ((g0 : ℝ) ^ 2 * (S.gExt : ℝ))) =
        fg0 g0 * ((tauK 4 S.gExt : ℝ) / (S.gExt : ℝ)) := by
      unfold fg0
      field_simp
    calc K0 * Rsum
        ≤ K0 * (C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
            ((tauK 4 (g0 ^ 2 * S.gExt) : ℝ) / ((g0 ^ 2 * S.gExt : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hR0 hK0_nn
      _ = K0 * (C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            (fg0 g0 * ((tauK 4 S.gExt : ℝ) / (S.gExt : ℝ)))) := by
          rw [htau_split, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc _ ((g0 : ℝ) / _),
            hg0_cancel]
      _ = (C_fib * C_avg * N4) * (fg0 g0 *
            (((3 : ℝ) ^ (smallOmega S.Mbad) * (S.Q3Star : ℝ) ^ 2 *
                ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
              ((tauK 4 S.gExt : ℝ) / (S.gExt : ℝ)))) := by
          dsimp only [K0]
          ring
      _ = (C_fib * C_avg * N4) * (fg0 g0 * (∏ p ∈ S.primes, localW0 p (S.tau p))) := by
          rw [spec_0d_weight_eq]
  -- Bound K2 * Rsum
  have hB2_term : K2 * Rsum ≤
      (C_fib * C_avg * ((N4 / VM) * A2D)) * (fg0 g0 * (∏ p ∈ S.primes, localW2 p (S.tau p))) := by
    have hg0_frac :
        ((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) /
          (g0 : ℝ) ≤ fg0 g0 := by
      rw [Nat.cast_pow]
      unfold fg0
      have h1 : ((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / (g0 : ℝ) ^ 2) /
          (g0 : ℝ) = (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) ^ 2 * (Nat.totient g0 : ℝ)) := by
        field_simp
      rw [h1]
      have hle_den : (g0 : ℝ) * (Nat.totient g0 : ℝ) ≤ (g0 : ℝ) ^ 2 * (Nat.totient g0 : ℝ) := by
        have hsq : (g0 : ℝ) ≤ (g0 : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq hphi_pos.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den
    have hw2_le :
        ((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
          (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) / P2 ≤
        ∏ p ∈ S.primes, localW2 p (S.tau p) := spec_2d_weight_le S
    have hfactor_eq :
        K2 * (C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
            ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ))) =
        (C_fib * C_avg * ((N4 / VM) * A2D)) *
          (((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) /
            (g0 : ℝ)) *
          (((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
            (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) / P2) := by
      dsimp only [K2]
      ring
    calc K2 * Rsum
        ≤ K2 * (C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
            ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hR23 hK2_nn
      _ = (C_fib * C_avg * ((N4 / VM) * A2D)) *
            (((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) /
              (g0 : ℝ)) *
            (((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
              (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
              ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) / P2) := hfactor_eq
      _ ≤ (C_fib * C_avg * ((N4 / VM) * A2D)) * fg0 g0 * (∏ p ∈ S.primes, localW2 p (S.tau p)) := by
          have h1 : (C_fib * C_avg * ((N4 / VM) * A2D)) *
              (((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
                ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) / (g0 : ℝ)) ≤
              (C_fib * C_avg * ((N4 / VM) * A2D)) * fg0 g0 :=
            mul_le_mul_of_nonneg_left hg0_frac (by positivity)
          have hfg0_nn : 0 ≤ fg0 g0 := by unfold fg0; positivity
          exact mul_le_mul h1 hw2_le (by positivity) (by positivity)
      _ = (C_fib * C_avg * ((N4 / VM) * A2D)) * (fg0 g0 * (∏ p ∈ S.primes, localW2 p (S.tau p))) := by
          ring
  -- Bound K3 * Rsum
  have hB3_term : K3 * Rsum ≤
      (C_fib * C_avg * ((N4 / VM) * A3D)) * (fg0 g0 * (∏ p ∈ S.primes, localW3 p (S.tau p))) := by
    have hg0_frac :
        ((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) /
          ((g0 : ℝ) ^ 3) ≤ fg0 g0 := by
      rw [Nat.cast_pow]
      unfold fg0
      have h1 : ((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / (g0 : ℝ) ^ 2) /
          ((g0 : ℝ) ^ 3) = (tauK 4 (g0 ^ 2) : ℝ) / ((g0 : ℝ) ^ 4 * (Nat.totient g0 : ℝ)) := by
        field_simp
      rw [h1]
      have hle_den : (g0 : ℝ) * (Nat.totient g0 : ℝ) ≤ (g0 : ℝ) ^ 4 * (Nat.totient g0 : ℝ) := by
        have h4 : (g0 : ℝ) ≤ (g0 : ℝ) ^ 4 := by
          calc (g0 : ℝ) = (g0 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (g0 : ℝ) ^ 4 := pow_le_pow_right₀ hg0_ge1 (by omega)
        exact mul_le_mul_of_nonneg_right h4 hphi_pos.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle_den
    have hw3_le :
        ((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
          (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) / P3 ≤
        ∏ p ∈ S.primes, localW3 p (S.tau p) := spec_3d_weight_le S
    have hfactor_eq :
        K3 * (C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
            ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ))) =
        (C_fib * C_avg * ((N4 / VM) * A3D)) *
          (((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) /
            ((g0 : ℝ) ^ 3)) *
          (((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
            (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) / P3) := by
      dsimp only [K3]
      ring
    calc K3 * Rsum
        ≤ K3 * (C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
            ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hR23 hK3_nn
      _ = (C_fib * C_avg * ((N4 / VM) * A3D)) *
            (((g0 : ℝ) / (Nat.totient g0 : ℝ)) * ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) /
              ((g0 : ℝ) ^ 3)) *
            (((3 : ℝ) ^ (smallOmega S.Mbad) * (7 : ℝ) ^ (smallOmega S.Q3Star) *
              (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
              ((S.Mbad : ℝ) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) / P3) := hfactor_eq
      _ ≤ (C_fib * C_avg * ((N4 / VM) * A3D)) * fg0 g0 * (∏ p ∈ S.primes, localW3 p (S.tau p)) := by
          have h1 : (C_fib * C_avg * ((N4 / VM) * A3D)) *
              (((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
                ((tauK 4 (g0 ^ 2) : ℝ) / ((g0 ^ 2 : ℕ) : ℝ)) / ((g0 : ℝ) ^ 3)) ≤
              (C_fib * C_avg * ((N4 / VM) * A3D)) * fg0 g0 :=
            mul_le_mul_of_nonneg_left hg0_frac (by positivity)
          have hfg0_nn : 0 ≤ fg0 g0 := by unfold fg0; positivity
          exact mul_le_mul h1 hw3_le (by positivity) (by positivity)
      _ = (C_fib * C_avg * ((N4 / VM) * A3D)) * (fg0 g0 * (∏ p ∈ S.primes, localW3 p (S.tau p))) := by
          ring
  exact hsum_le.trans (add_le_add (add_le_add hB0 hB2_term) hB3_term)

private lemma sum_goodPairs_le_prod
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (E : ℕ)
    (goodPairs : Finset (ℕ × BadPrimeSpec))
    (hsub : goodPairs ⊆ (Finset.Icc 1 E) ×ˢ admSpecs P hP E)
    (w : ℕ → LocalType → ℝ) (hw : ∀ p ∈ P, ∀ τ : LocalType, 0 ≤ w p τ) :
    ∑ gs ∈ goodPairs, fg0 gs.1 * (∏ p ∈ gs.2.primes, w p (gs.2.tau p)) ≤
      (∑ g0 ∈ Finset.Icc 1 E, fg0 g0) *
        (∑ S ∈ admSpecs P hP E, ∏ p ∈ S.primes, w p (S.tau p)) := by
  have hnn : ∀ gs ∈ (Finset.Icc 1 E) ×ˢ admSpecs P hP E,
      0 ≤ fg0 gs.1 * (∏ p ∈ gs.2.primes, w p (gs.2.tau p)) := by
    intro gs hgs
    rcases Finset.mem_product.mp hgs with ⟨_, hS⟩
    have hfg0_nn : 0 ≤ fg0 gs.1 := by unfold fg0; positivity
    have hprod_nn : 0 ≤ ∏ p ∈ gs.2.primes, w p (gs.2.tau p) := by
      have hS' := (mem_admSpecs_iff P hP E gs.2).mp hS
      exact Finset.prod_nonneg fun p hp => hw p (hS'.1 hp) (gs.2.tau p)
    exact mul_nonneg hfg0_nn hprod_nn
  calc ∑ gs ∈ goodPairs, fg0 gs.1 * (∏ p ∈ gs.2.primes, w p (gs.2.tau p))
      ≤ ∑ gs ∈ (Finset.Icc 1 E) ×ˢ admSpecs P hP E,
          fg0 gs.1 * (∏ p ∈ gs.2.primes, w p (gs.2.tau p)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun gs hgs _ => hnn gs hgs
    _ = (∑ g0 ∈ Finset.Icc 1 E, fg0 g0) *
          (∑ S ∈ admSpecs P hP E, ∏ p ∈ S.primes, w p (S.tau p)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g0 _ => ?_
        rw [Finset.mul_sum]

private lemma sum_three_terms_bound {α : Type*} (s : Finset α)
    (f g0 g2 g3 : α → ℝ) (c0 c2 c3 b0 b2 b3 : ℝ)
    (hc0 : 0 ≤ c0) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hf : ∀ x ∈ s, f x ≤ c0 * g0 x + c2 * g2 x + c3 * g3 x)
    (hg0 : ∑ x ∈ s, g0 x ≤ b0) (hg2 : ∑ x ∈ s, g2 x ≤ b2) (hg3 : ∑ x ∈ s, g3 x ≤ b3) :
    ∑ x ∈ s, f x ≤ c0 * b0 + c2 * b2 + c3 * b3 := by
  calc ∑ x ∈ s, f x
      ≤ ∑ x ∈ s, (c0 * g0 x + c2 * g2 x + c3 * g3 x) := Finset.sum_le_sum hf
    _ = c0 * (∑ x ∈ s, g0 x) + c2 * (∑ x ∈ s, g2 x) + c3 * (∑ x ∈ s, g3 x) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ c0 * b0 + c2 * b2 + c3 * b3 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg0 hc0)
          (mul_le_mul_of_nonneg_left hg2 hc2)) (mul_le_mul_of_nonneg_left hg3 hc3)

private lemma box_step3b_sum_bound
    (B C_fib C_avg C_e2 C_e3 N4 A2D A3D VM : ℝ)
    (hB2 : 2 ≤ B) (hC_fib : 0 < C_fib) (hC_avg : 0 < C_avg)
    (hC_e2 : 0 < C_e2) (hC_e3 : 0 < C_e3)
    (hN4 : 0 ≤ N4) (hA2D : 0 ≤ A2D) (hA3D : 0 ≤ A3D) (hVM : 0 < VM)
    (RealizesBox : ∀ {p : Rank2Pair}, Rank2Datum p → Prop)
    (TBox : Finset (ℤ × ℤ × ℤ × ℤ))
    (hReal_basic : ∀ {p : Rank2Pair} (d : Rank2Datum p), RealizesBox d →
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧
      (d.v1, d.q2, d.q3, d.q4) ∈ TBox)
    (hFib : ∀ (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ),
      1 ≤ g0 →
      (∃ (p : Rank2Pair) (d : Rank2Datum p), RealizesBox d ∧ d.Realizes g0 S v1 q2 q3 q4) →
      Set.Finite
        {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
          RealizesBox d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
      (Set.ncard
        {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
          RealizesBox d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
        C_fib * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
          (3 : ℝ) ^ (smallOmega S.Mbad) *
          ((S.Q3Star : ℝ) ^ 2 +
            (7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              (A2D / VM) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                      (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
            (7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              (A3D / VM) *
              ((S.Mbad : ℝ) /
                ((g0 : ℝ) ^ 3 *
                  (∏ p ∈ S.primes,
                    (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                      (if p ∣ S.Plin then (1 : ℤ) else 0)))))))
    (hAvg : ∀ (g0 : ℕ) (S : BadPrimeSpec),
      1 ≤ g0 → IsAdmissibleSpec S → Nat.Coprime g0 S.Mbad →
      (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) →
      (S.D0 g0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) →
      ∀ Dstar : ℕ, (Dstar = g0 ^ 2 ∨ Dstar = g0 ^ 2 * S.gExt) →
      ∀ T : Finset (ℤ × ℤ × ℤ × ℤ),
        (∀ v1 q2 q3 q4 : ℤ, (v1, q2, q3, q4) ∈ T →
          ∃ (p : Rank2Pair) (d : Rank2Datum p), RealizesBox d ∧ d.Realizes g0 S v1 q2 q3 q4) →
        ∑ t ∈ T,
          (rho3Count (S.Mgood (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))
            (t.2.2.1 * t.2.1 ^ 2) : ℝ) ≤
          C_avg * (N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
            ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
            ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
            ((tauK 4 Dstar : ℝ) / (Dstar : ℝ)))
    (h_g0_sum :
      (∑ g0 ∈ Finset.Icc 1 (Nat.floor B), fg0 g0) ≤ C_e3)
    (h_euler0 :
      (∏ p ∈ (Finset.Icc 2 (Nat.floor B)).filter Nat.Prime,
        (1 + 3 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType //
              IsAdmissibleLocalType p τ ∧ τ.e ≤ Nat.floor B ∧ τ.extra ≤ Nat.floor B}),
            ((p : ℝ) ^ ((if IsTypeQ3Star p τ.1 then (2 : ℤ) else 0) -
              (τ.1.e : ℤ) - (τ.1.a : ℤ))) *
            (((tauK 4 (p ^ τ.1.extra) : ℝ) / ((p : ℝ) ^ τ.1.extra)) ^
              (if τ.1.e < τ.1.extra then (1 : ℕ) else 0))))) ≤ C_e3)
    (h_euler2 :
      (∏ p ∈ (Finset.Icc 2 (Nat.floor B)).filter Nat.Prime,
        (1 + 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType //
              IsAdmissibleLocalType p τ ∧ τ.e ≤ Nat.floor B ∧ τ.extra ≤ Nat.floor B}),
            (p : ℝ) ^ (-s2Star p τ.1)))) ≤ C_e2 ^ 2)
    (h_euler3 :
      (∏ p ∈ (Finset.Icc 2 (Nat.floor B)).filter Nat.Prime,
        (1 + 21 * ((p : ℝ) / ((p : ℝ) - 1)) *
          (∑' (τ : {τ : LocalType //
              IsAdmissibleLocalType p τ ∧ τ.e ≤ Nat.floor B ∧ τ.extra ≤ Nat.floor B}),
            (p : ℝ) ^ (-s3Star p τ.1)))) ≤ C_e2 ^ 2) :
    let SB : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
      {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBox d ∧
        (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
        (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
        d.sevenTuple = t}
    SB.Finite ∧
      (SB.ncard : ℝ) ≤
        C_fib * C_avg * C_e3 *
          (C_e3 * N4 + C_e2 ^ 2 * ((N4 / VM) * A2D) + C_e2 ^ 2 * ((N4 / VM) * A3D)) := by
  classical
  intro SB
  let E : ℕ := Nat.floor B
  let P : Finset ℕ := (Finset.Icc 2 E).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  let specs : Finset BadPrimeSpec := admSpecs P hP E
  let goodPairs : Finset (ℕ × BadPrimeSpec) :=
    ((Finset.Icc 1 E) ×ˢ specs).filter (fun gs =>
      Nat.Coprime gs.1 gs.2.Mbad ∧
      (gs.2.A0 : ℝ) * (gs.2.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
      (gs.2.D0 gs.1 : ℝ) ≤ B ^ ((1 : ℝ) / 100))
  let T4 : (ℕ × BadPrimeSpec) → Finset (ℤ × ℤ × ℤ × ℤ) := fun gs =>
    TBox.filter (fun t4 =>
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBox d ∧ d.Realizes gs.1 gs.2 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2)
  let Fiber : (ℕ × BadPrimeSpec) → (ℤ × ℤ × ℤ × ℤ) → Set (ℤ × ℤ × ℤ) := fun gs t4 =>
    {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBox d ∧ d.Realizes gs.1 gs.2 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2 ∧ d.nVec = n}
  let mk7 : (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun t4 n =>
    (t4.1, t4.2.1, t4.2.2.1, t4.2.2.2, n.1, n.2.1, n.2.2)
  let Cover : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    ⋃ gs ∈ goodPairs, ⋃ t4 ∈ T4 gs, (mk7 t4) '' (Fiber gs t4)
  have hSB_sub : SB ⊆ Cover := by
    rintro t ⟨p, d, hbox, hAM, hD0, rfl⟩
    obtain ⟨hD_lo, hD_hi, hd_nondeg, ht4_mem⟩ := hReal_basic d hbox
    obtain ⟨hg0_mem, hS_mem, hcop⟩ :=
      datum_mem_admSpecs_and_g0 hB2 d hD_lo hD_hi hd_nondeg hAM hD0
    have hgs_mem : (d.g0, d.badPrimeSpec) ∈ goodPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg0_mem, hS_mem⟩, hcop, hAM, hD0⟩
    have ht4_in : (d.v1, d.q2, d.q3, d.q4) ∈ T4 (d.g0, d.badPrimeSpec) :=
      Finset.mem_filter.mpr ⟨ht4_mem, p, d, hbox, d.realizes_self hd_nondeg⟩
    have hn_in : d.nVec ∈ Fiber (d.g0, d.badPrimeSpec) (d.v1, d.q2, d.q3, d.q4) :=
      ⟨p, d, hbox, d.realizes_self hd_nondeg, rfl⟩
    refine Set.mem_biUnion hgs_mem (Set.mem_biUnion ht4_in ?_)
    exact ⟨d.nVec, hn_in, rfl⟩
  have hFib_fin : ∀ gs ∈ goodPairs, ∀ t4 ∈ T4 gs, (Fiber gs t4).Finite := by
    intro gs hgs t4 ht4
    have hg0_pos : 1 ≤ gs.1 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hgs).1).1).1
    exact (hFib gs.1 gs.2 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2 hg0_pos (Finset.mem_filter.mp ht4).2).1
  have hInner_fin_card : ∀ gs ∈ goodPairs,
      (⋃ t4 ∈ T4 gs, (mk7 t4) '' (Fiber gs t4)).Finite ∧
      (⋃ t4 ∈ T4 gs, (mk7 t4) '' (Fiber gs t4)).ncard ≤
        ∑ t4 ∈ T4 gs, (Fiber gs t4).ncard := by
    intro gs hgs
    have h1 := ncard_biUnion_finset_le (T4 gs) (fun t4 => (mk7 t4) '' (Fiber gs t4))
      (fun t4 ht4 => (hFib_fin gs hgs t4 ht4).image _)
    refine ⟨h1.1, h1.2.trans ?_⟩
    exact Finset.sum_le_sum fun t4 ht4 => Set.ncard_image_le (hFib_fin gs hgs t4 ht4)
  have hCover_fin_card := ncard_biUnion_finset_le goodPairs
    (fun gs => ⋃ t4 ∈ T4 gs, (mk7 t4) '' (Fiber gs t4))
    (fun gs hgs => (hInner_fin_card gs hgs).1)
  refine ⟨hCover_fin_card.1.subset hSB_sub, ?_⟩
  have hSB_card_le : (SB.ncard : ℝ) ≤
      ∑ gs ∈ goodPairs, ∑ t4 ∈ T4 gs, ((Fiber gs t4).ncard : ℝ) := by
    have hnat : SB.ncard ≤ ∑ gs ∈ goodPairs, ∑ t4 ∈ T4 gs, (Fiber gs t4).ncard :=
      (Set.ncard_le_ncard hSB_sub hCover_fin_card.1).trans
        (hCover_fin_card.2.trans (Finset.sum_le_sum fun gs hgs => (hInner_fin_card gs hgs).2))
    exact_mod_cast hnat
  have hPerPair : ∀ gs ∈ goodPairs,
      ∑ t4 ∈ T4 gs, ((Fiber gs t4).ncard : ℝ) ≤
        (C_fib * C_avg * N4) * (fg0 gs.1 * (∏ p ∈ gs.2.primes, localW0 p (gs.2.tau p))) +
        (C_fib * C_avg * ((N4 / VM) * A2D)) *
          (fg0 gs.1 * (∏ p ∈ gs.2.primes, localW2 p (gs.2.tau p))) +
        (C_fib * C_avg * ((N4 / VM) * A3D)) *
          (fg0 gs.1 * (∏ p ∈ gs.2.primes, localW3 p (gs.2.tau p))) := by
    intro gs hgs
    rcases Finset.mem_filter.mp hgs with ⟨hmem_prod, hcop, hAM, hD0⟩
    rcases Finset.mem_product.mp hmem_prod with ⟨hg0_mem, hS_mem⟩
    have hg0_pos : 1 ≤ gs.1 := (Finset.mem_Icc.mp hg0_mem).1
    have hadm : IsAdmissibleSpec gs.2 := fun p hp =>
      (((mem_admSpecs_iff P hP E gs.2).mp hS_mem).2 p hp).1
    have hAM' : (gs.2.A0 : ℝ) * (gs.2.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) := by
      have hpow : (1 : ℝ) / (10 : ℝ) ^ (6 : ℕ) = (1 : ℝ) / 1000000 := by norm_num
      rwa [← hpow]
    have hT4_real : ∀ v1 q2 q3 q4 : ℤ, (v1, q2, q3, q4) ∈ T4 gs →
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          RealizesBox d ∧ d.Realizes gs.1 gs.2 v1 q2 q3 q4 :=
      fun _ _ _ _ ht => (Finset.mem_filter.mp ht).2
    exact per_pair_step3b_bound C_fib C_avg N4 A2D A3D VM hC_fib hC_avg hN4 hA2D hA3D hVM
      gs.1 gs.2 hg0_pos hcop (T4 gs) (fun t4 => ((Fiber gs t4).ncard : ℝ))
      (fun t4 ht4 =>
        (hFib gs.1 gs.2 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2 hg0_pos (Finset.mem_filter.mp ht4).2).2)
      (hAvg gs.1 gs.2 hg0_pos hadm hcop hAM' hD0 (gs.1 ^ 2 * gs.2.gExt) (Or.inr rfl)
        (T4 gs) hT4_real)
      (hAvg gs.1 gs.2 hg0_pos hadm hcop hAM' hD0 (gs.1 ^ 2) (Or.inl rfl) (T4 gs) hT4_real)
  have hSum_w0 : ∑ S ∈ specs, (∏ p ∈ S.primes, localW0 p (S.tau p)) ≤ C_e3 := by
    rw [sum_admSpecs_localW0_eq]
    exact h_euler0
  have hSum_w2 : ∑ S ∈ specs, (∏ p ∈ S.primes, localW2 p (S.tau p)) ≤ C_e2 ^ 2 := by
    rw [sum_admSpecs_localW2_eq]
    exact h_euler2
  have hSum_w3 : ∑ S ∈ specs, (∏ p ∈ S.primes, localW3 p (S.tau p)) ≤ C_e2 ^ 2 := by
    rw [sum_admSpecs_localW3_eq]
    exact h_euler3
  have hw0_sum_nn : 0 ≤ ∑ S ∈ specs, ∏ p ∈ S.primes, localW0 p (S.tau p) :=
    Finset.sum_nonneg fun S hS =>
      Finset.prod_nonneg fun p hp =>
        localW0_nonneg (hP p (((mem_admSpecs_iff P hP E S).mp hS).1 hp)) (S.tau p)
  have hw2_sum_nn : 0 ≤ ∑ S ∈ specs, ∏ p ∈ S.primes, localW2 p (S.tau p) :=
    Finset.sum_nonneg fun S hS =>
      Finset.prod_nonneg fun p hp =>
        localW2_nonneg (hP p (((mem_admSpecs_iff P hP E S).mp hS).1 hp)) (S.tau p)
  have hw3_sum_nn : 0 ≤ ∑ S ∈ specs, ∏ p ∈ S.primes, localW3 p (S.tau p) :=
    Finset.sum_nonneg fun S hS =>
      Finset.prod_nonneg fun p hp =>
        localW3_nonneg (hP p (((mem_admSpecs_iff P hP E S).mp hS).1 hp)) (S.tau p)
  have hG0 : ∑ gs ∈ goodPairs, fg0 gs.1 * (∏ p ∈ gs.2.primes, localW0 p (gs.2.tau p)) ≤
      C_e3 * C_e3 :=
    (sum_goodPairs_le_prod P hP E goodPairs (Finset.filter_subset _ _) localW0
        (fun p hp τ => localW0_nonneg (hP p hp) τ)).trans
      (mul_le_mul h_g0_sum hSum_w0 hw0_sum_nn hC_e3.le)
  have hG2 : ∑ gs ∈ goodPairs, fg0 gs.1 * (∏ p ∈ gs.2.primes, localW2 p (gs.2.tau p)) ≤
      C_e3 * C_e2 ^ 2 :=
    (sum_goodPairs_le_prod P hP E goodPairs (Finset.filter_subset _ _) localW2
        (fun p hp τ => localW2_nonneg (hP p hp) τ)).trans
      (mul_le_mul h_g0_sum hSum_w2 hw2_sum_nn hC_e3.le)
  have hG3 : ∑ gs ∈ goodPairs, fg0 gs.1 * (∏ p ∈ gs.2.primes, localW3 p (gs.2.tau p)) ≤
      C_e3 * C_e2 ^ 2 :=
    (sum_goodPairs_le_prod P hP E goodPairs (Finset.filter_subset _ _) localW3
        (fun p hp τ => localW3_nonneg (hP p hp) τ)).trans
      (mul_le_mul h_g0_sum hSum_w3 hw3_sum_nn hC_e3.le)
  have hc_base : 0 ≤ C_fib * C_avg := mul_nonneg hC_fib.le hC_avg.le
  have hN4_VM : 0 ≤ N4 / VM := div_nonneg hN4 hVM.le
  have hsum_final := sum_three_terms_bound goodPairs
    (fun gs => ∑ t4 ∈ T4 gs, ((Fiber gs t4).ncard : ℝ))
    (fun gs => fg0 gs.1 * ∏ p ∈ gs.2.primes, localW0 p (gs.2.tau p))
    (fun gs => fg0 gs.1 * ∏ p ∈ gs.2.primes, localW2 p (gs.2.tau p))
    (fun gs => fg0 gs.1 * ∏ p ∈ gs.2.primes, localW3 p (gs.2.tau p))
    (C_fib * C_avg * N4)
    (C_fib * C_avg * ((N4 / VM) * A2D))
    (C_fib * C_avg * ((N4 / VM) * A3D))
    (C_e3 * C_e3) (C_e3 * C_e2 ^ 2) (C_e3 * C_e2 ^ 2)
    (mul_nonneg hc_base hN4)
    (mul_nonneg hc_base (mul_nonneg hN4_VM hA2D))
    (mul_nonneg hc_base (mul_nonneg hN4_VM hA3D))
    hPerPair hG0 hG2 hG3
  exact (hSB_card_le.trans hsum_final).trans_eq (by ring)

private lemma boxR1_pos_params (b1 : BoxR1) :
    0 ≤ b1.N4 ∧ 0 ≤ b1.A1_2D ∧ 0 ≤ b1.A1_3D ∧ 0 < (b1.V : ℝ) * (b1.M : ℝ) := by
  have hY2 : (0 : ℝ) < (b1.Y2 : ℝ) := by unfold BoxR1.Y2; positivity
  have hY3 : (0 : ℝ) < (b1.Y3 : ℝ) := by unfold BoxR1.Y3; positivity
  have hV : (0 : ℝ) < (b1.V : ℝ) := by unfold BoxR1.V; positivity
  have hQ2 : (0 : ℝ) < (b1.Q2' : ℝ) := by unfold BoxR1.Q2'; positivity
  have hQ3 : (0 : ℝ) < (b1.Q3' : ℝ) := by unfold BoxR1.Q3'; positivity
  have hQ4 : (0 : ℝ) < (b1.Q4' : ℝ) := by unfold BoxR1.Q4'; positivity
  have hM : (0 : ℝ) < (b1.M : ℝ) := by unfold BoxR1.M; positivity
  have hH2 : (0 : ℝ) < (b1.H2 : ℝ) := by unfold BoxR1.H2; positivity
  have hH3 : (0 : ℝ) < (b1.H3 : ℝ) := by unfold BoxR1.H3; positivity
  have hH4eff : 0 ≤ b1.H4eff := by
    unfold BoxR1.H4eff
    exact le_min (by positivity) (le_min (by positivity) (by positivity))
  refine ⟨?_, ?_, ?_, mul_pos hV hM⟩
  · unfold BoxR1.N4
    exact le_min (by positivity) (by positivity)
  · unfold BoxR1.A1_2D; positivity
  · unfold BoxR1.A1_3D; positivity

private lemma boxR2_pos_params (b2 : BoxR2) :
    0 ≤ b2.N4 ∧ 0 ≤ b2.A2_2D ∧ 0 ≤ b2.A2_3D ∧ 0 < (b2.V : ℝ) * (b2.M : ℝ) := by
  have hY1 : (0 : ℝ) < (b2.Y1 : ℝ) := by unfold BoxR1.Y1; positivity
  have hY2 : (0 : ℝ) < (b2.Y2 : ℝ) := by unfold BoxR1.Y2; positivity
  have hY3 : (0 : ℝ) < (b2.Y3 : ℝ) := by unfold BoxR1.Y3; positivity
  have hY4 : (0 : ℝ) < (b2.Y4 : ℝ) := by unfold BoxR1.Y4; positivity
  have hV : (0 : ℝ) < (b2.V : ℝ) := by unfold BoxR1.V; positivity
  have hQ2 : (0 : ℝ) < (b2.Q2' : ℝ) := by unfold BoxR1.Q2'; positivity
  have hQ3 : (0 : ℝ) < (b2.Q3' : ℝ) := by unfold BoxR1.Q3'; positivity
  have hQ4 : (0 : ℝ) < (b2.Q4' : ℝ) := by unfold BoxR1.Q4'; positivity
  have hM : (0 : ℝ) < (b2.M : ℝ) := by unfold BoxR1.M; positivity
  have hH2 : (0 : ℝ) < (b2.H2 : ℝ) := by unfold BoxR1.H2; positivity
  have hH3 : (0 : ℝ) < (b2.H3 : ℝ) := by unfold BoxR1.H3; positivity
  have hH4 : (0 : ℝ) < (b2.H4 : ℝ) := by unfold BoxR2.H4; positivity
  have hW : 0 ≤ b2.Wmid := by
    unfold BoxR2.Wmid boxWMid median3 boxW
    exact le_max_of_le_left (le_min (by positivity) (by positivity))
  have hdm : 0 < boxDeltaMid (b2.Y2 : ℝ) (b2.Y3 : ℝ) (b2.Y4 : ℝ) (b2.V : ℝ) (b2.M : ℝ)
      (b2.H2 : ℝ) (b2.H3 : ℝ) (b2.H4 : ℝ) := by
    unfold boxDeltaMid median3 boxDelta
    exact lt_max_of_lt_left (lt_min (by positivity) (by positivity))
  have hDmid : 0 < b2.Dmid := by
    unfold BoxR2.Dmid boxDmid
    split_ifs
    · norm_num
    · exact inv_pos.mpr hdm
  refine ⟨?_, ?_, ?_, mul_pos hV hM⟩
  · unfold BoxR1.N4
    exact le_min (by positivity) (by positivity)
  · unfold BoxR2.A2_2D; positivity
  · unfold BoxR2.A2_3D; positivity

private lemma boxR1_Pi1_nonneg {B : ℝ} (hB : 0 ≤ B) (b1 : BoxR1) : 0 ≤ b1.Pi1 B := by
  unfold BoxR1.Pi1 BoxR1.Y1 BoxR1.Y2 BoxR1.Y3 BoxR1.Y4 BoxR1.V
    BoxR1.Q2' BoxR1.Q3' BoxR1.Q4' BoxR1.M BoxR1.H2 BoxR1.H3
  positivity

private lemma boxR2_Pi2_nonneg {B : ℝ} (hB : 0 ≤ B) (b2 : BoxR2) : 0 ≤ b2.Pi2 B := by
  unfold BoxR2.Pi2 BoxR2.H4
  have h1 := boxR1_Pi1_nonneg hB b2.toBoxR1
  positivity

theorem nondeg_step3b_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, thresholdB1 ≤ B →
        ∀ S : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ),
          S = {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
            ∃ (p : Rank2Pair) (d : Rank2Datum p),
              ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)) ∨
               (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))) ∧
              (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
              (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
              d.sevenTuple = t} →
          S.Finite ∧ (S.ncard : ℝ) ≤ C * B ^ 4 := by
  classical
  obtain ⟨C_dec1, hC_dec1_pos, h_dec1⟩ := geometric_decay_regime1
  obtain ⟨C_dec2, hC_dec2_pos, h_dec2⟩ := geometric_decay_regime2
  obtain ⟨C_box, hC_box_pos, h_box⟩ := dyadic_box_count_and_geom_sum
  obtain ⟨C_fib, hC_fib_pos, h_fib1, h_fib2⟩ := master_fiber_bound
  obtain ⟨C_avg, hC_avg_pos, h_avg1, h_avg2⟩ := step3b_rho3_average
  obtain ⟨C_e2, hC_e2_pos, h_e2⟩ := step2_euler_products_bounded
  obtain ⟨C_e3, hC_e3_pos, h_e3⟩ := step3b_g0_and_0d_euler_bounded
  let G1 : ℝ := (2 : ℝ) ^ ((10 : ℝ) / 200) * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-11 : ℤ)
  let G2 : ℝ := (2 : ℝ) ^ ((11 : ℝ) / 200) * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-12 : ℤ)
  have hbase_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-((1 : ℝ) / 200)) := by
    have hlt : (2 : ℝ) ^ (-((1 : ℝ) / 200)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)
    rw [Real.rpow_zero] at hlt
    linarith
  have hG1_pos : 0 < G1 := by
    dsimp only [G1]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (zpow_pos hbase_pos _)
  have hG2_pos : 0 < G2 := by
    dsimp only [G2]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (zpow_pos hbase_pos _)
  let C : ℝ := C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * (C_dec1 * G1 + C_dec2 * G2)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro B hB S hS
  subst hS
  have hB2 : (2 : ℝ) ≤ B := two_le_thresholdB1.trans hB
  have hB_pos : (0 : ℝ) < B := by linarith
  have hE_pos : 1 ≤ Nat.floor B := by
    have : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    omega
  obtain ⟨S1, S2, hS1_iff, hS2_iff, _, hSum2_le, hSum1_le⟩ := h_box B hB2
  have h_e2_B := (h_e2 B hB2 (Nat.floor B) hE_pos).1
  have h_euler2 := (h_e2_B s2Star (Or.inl rfl)).2.2
  have h_euler3 := (h_e2_B s3Star (Or.inr rfl)).2.2
  have h_e3_B := h_e3 B (Nat.floor B) hB2 hE_pos
  have h_g0_sum : (∑ g0 ∈ Finset.Icc 1 (Nat.floor B), fg0 g0) ≤ C_e3 := h_e3_B.1
  have h_euler0 := h_e3_B.2
  let S1_peak : Finset BoxR1 := S1.filter (fun b1 => b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100))
  let S2_peak : Finset BoxR2 := S2.filter (fun b2 => b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))
  let F1 : BoxR1 → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b1 =>
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR1 B b1 d ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
      (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
      d.sevenTuple = t}
  let F2 : BoxR2 → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b2 =>
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR2 B b2 d ∧
      (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
      (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
      d.sevenTuple = t}
  have hF1 : ∀ b1 ∈ S1_peak, (F1 b1).Finite ∧
      ((F1 b1).ncard : ℝ) ≤
        C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 *
          (b1.Pi1 B) ^ (-((1 : ℝ) / 200)) := by
    intro b1 hb1
    rcases Finset.mem_filter.mp hb1 with ⟨hb1_S1, hpeak⟩
    have hne1 : NonemptyR1 B b1 := (hS1_iff b1).mp hb1_S1
    obtain ⟨hN4, hA2D, hA3D, hVM⟩ := boxR1_pos_params b1
    have hbox_bnd := box_step3b_sum_bound B C_fib C_avg C_e2 C_e3
      b1.N4 b1.A1_2D b1.A1_3D ((b1.V : ℝ) * (b1.M : ℝ))
      hB2 hC_fib_pos hC_avg_pos hC_e2_pos hC_e3_pos hN4 hA2D hA3D hVM
      (fun {p} d => RealizesBoxR1 B b1 d) (boxFourTupleFinset b1)
      (fun {p} d hr => by
        obtain ⟨hD_lo, hD_hi, hd_nondeg, hto, _⟩ := hr
        have hcb := datum_boxR1_coord_bounds hB2 hD_lo hD_hi hd_nondeg hto
        exact ⟨hD_lo, hD_hi, hd_nondeg,
          mem_boxFourTupleFinset hcb.1 hcb.2.1 hcb.2.2.2.1 hcb.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.1⟩)
      (fun g0 S_spec v1 q2 q3 q4 hg0_pos hex => by
        rcases hex with ⟨p, d, hr, hreal⟩
        obtain ⟨hD_lo, hD_hi, hd_nondeg, hto, _⟩ := hr
        rcases hreal with ⟨_, _, _, hv1, hq2, hq3, hq4⟩
        have hcb := datum_boxR1_coord_bounds hB2 hD_lo hD_hi hd_nondeg hto
        rw [hv1, hq2, hq3, hq4] at hcb
        exact h_fib1 B hB2 b1 hne1 v1 q2 q3 q4
          hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2.1
          hcb.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.2.2
          g0 hg0_pos S_spec S_spec.Q3Star (Or.inr rfl))
      (h_avg1 B hB b1 hne1 hpeak)
      h_g0_sum h_euler0 h_euler2 h_euler3
    refine ⟨hbox_bnd.1, hbox_bnd.2.trans ?_⟩
    have hdec := h_dec1 B hB2 b1 hne1
    have hT0 : b1.N4 ≤ C_dec1 * B ^ 4 * (b1.Pi1 B) ^ (-((1 : ℝ) / 200)) := hdec.2.2.1
    have hT2 : (b1.N4 / ((b1.V : ℝ) * (b1.M : ℝ))) * b1.A1_2D ≤
        C_dec1 * B ^ 4 * (b1.Pi1 B) ^ (-((1 : ℝ) / 200)) := hdec.2.2.2.1
    have hT3 : (b1.N4 / ((b1.V : ℝ) * (b1.M : ℝ))) * b1.A1_3D ≤
        C_dec1 * B ^ 4 * (b1.Pi1 B) ^ (-((1 : ℝ) / 200)) := hdec.2.2.2.2
    have hinner :
        C_e3 * b1.N4 + C_e2 ^ 2 * ((b1.N4 / ((b1.V : ℝ) * (b1.M : ℝ))) * b1.A1_2D) +
          C_e2 ^ 2 * ((b1.N4 / ((b1.V : ℝ) * (b1.M : ℝ))) * b1.A1_3D) ≤
        (C_e3 + 2 * C_e2 ^ 2) * (C_dec1 * B ^ 4 * (b1.Pi1 B) ^ (-((1 : ℝ) / 200))) := by
      have h1 := mul_le_mul_of_nonneg_left hT0 hC_e3_pos.le
      have h2 := mul_le_mul_of_nonneg_left hT2 (sq_nonneg C_e2)
      have h3 := mul_le_mul_of_nonneg_left hT3 (sq_nonneg C_e2)
      linarith
    calc C_fib * C_avg * C_e3 *
          (C_e3 * b1.N4 + C_e2 ^ 2 * ((b1.N4 / ((b1.V : ℝ) * (b1.M : ℝ))) * b1.A1_2D) +
            C_e2 ^ 2 * ((b1.N4 / ((b1.V : ℝ) * (b1.M : ℝ))) * b1.A1_3D))
        ≤ C_fib * C_avg * C_e3 *
            ((C_e3 + 2 * C_e2 ^ 2) * (C_dec1 * B ^ 4 * (b1.Pi1 B) ^ (-((1 : ℝ) / 200)))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 *
            (b1.Pi1 B) ^ (-((1 : ℝ) / 200)) := by ring
  have hF2 : ∀ b2 ∈ S2_peak, (F2 b2).Finite ∧
      ((F2 b2).ncard : ℝ) ≤
        C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 *
          (b2.Pi2 B) ^ (-((1 : ℝ) / 200)) := by
    intro b2 hb2
    rcases Finset.mem_filter.mp hb2 with ⟨hb2_S2, hpeak⟩
    have hne2 : NonemptyR2 B b2 := (hS2_iff b2).mp hb2_S2
    obtain ⟨hN4, hA2D, hA3D, hVM⟩ := boxR2_pos_params b2
    have hbox_bnd := box_step3b_sum_bound B C_fib C_avg C_e2 C_e3
      b2.N4 b2.A2_2D b2.A2_3D ((b2.V : ℝ) * (b2.M : ℝ))
      hB2 hC_fib_pos hC_avg_pos hC_e2_pos hC_e3_pos hN4 hA2D hA3D hVM
      (fun {p} d => RealizesBoxR2 B b2 d) (boxFourTupleFinset b2.toBoxR1)
      (fun {p} d hr => by
        obtain ⟨hD_lo, hD_hi, hd_nondeg, hto, _⟩ := hr
        have hto1 : d.toBoxR1 = b2.toBoxR1 := congrArg BoxR2.toBoxR1 hto
        have hcb := datum_boxR1_coord_bounds hB2 hD_lo hD_hi hd_nondeg hto1
        exact ⟨hD_lo, hD_hi, hd_nondeg,
          mem_boxFourTupleFinset hcb.1 hcb.2.1 hcb.2.2.2.1 hcb.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.1⟩)
      (fun g0 S_spec v1 q2 q3 q4 hg0_pos hex => by
        rcases hex with ⟨p, d, hr, hreal⟩
        obtain ⟨hD_lo, hD_hi, hd_nondeg, hto, _⟩ := hr
        have hto1 : d.toBoxR1 = b2.toBoxR1 := congrArg BoxR2.toBoxR1 hto
        rcases hreal with ⟨_, _, _, hv1, hq2, hq3, hq4⟩
        have hcb := datum_boxR1_coord_bounds hB2 hD_lo hD_hi hd_nondeg hto1
        rw [hv1, hq2, hq3, hq4] at hcb
        exact h_fib2 B hB2 b2 hne2 v1 q2 q3 q4
          hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2.1
          hcb.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2.2.2
          g0 hg0_pos S_spec S_spec.Q3Star (Or.inr rfl))
      (h_avg2 B hB b2 hne2 hpeak)
      h_g0_sum h_euler0 h_euler2 h_euler3
    refine ⟨hbox_bnd.1, hbox_bnd.2.trans ?_⟩
    have hdec := h_dec2 B hB2 b2 hne2
    have hT0 : b2.N4 ≤ C_dec2 * B ^ 4 * (b2.Pi2 B) ^ (-((1 : ℝ) / 200)) := hdec.2.2.1
    have hT2 : (b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_2D ≤
        C_dec2 * B ^ 4 * (b2.Pi2 B) ^ (-((1 : ℝ) / 200)) := hdec.2.2.2.1
    have hT3 : (b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_3D ≤
        C_dec2 * B ^ 4 * (b2.Pi2 B) ^ (-((1 : ℝ) / 200)) := hdec.2.2.2.2
    have hinner :
        C_e3 * b2.N4 + C_e2 ^ 2 * ((b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_2D) +
          C_e2 ^ 2 * ((b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_3D) ≤
        (C_e3 + 2 * C_e2 ^ 2) * (C_dec2 * B ^ 4 * (b2.Pi2 B) ^ (-((1 : ℝ) / 200))) := by
      have h1 := mul_le_mul_of_nonneg_left hT0 hC_e3_pos.le
      have h2 := mul_le_mul_of_nonneg_left hT2 (sq_nonneg C_e2)
      have h3 := mul_le_mul_of_nonneg_left hT3 (sq_nonneg C_e2)
      linarith
    calc C_fib * C_avg * C_e3 *
          (C_e3 * b2.N4 + C_e2 ^ 2 * ((b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_2D) +
            C_e2 ^ 2 * ((b2.N4 / ((b2.V : ℝ) * (b2.M : ℝ))) * b2.A2_3D))
        ≤ C_fib * C_avg * C_e3 *
            ((C_e3 + 2 * C_e2 ^ 2) * (C_dec2 * B ^ 4 * (b2.Pi2 B) ^ (-((1 : ℝ) / 200)))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 *
            (b2.Pi2 B) ^ (-((1 : ℝ) / 200)) := by ring
  let U1 : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := ⋃ b1 ∈ S1_peak, F1 b1
  let U2 : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := ⋃ b2 ∈ S2_peak, F2 b2
  have hU1 := ncard_biUnion_finset_le S1_peak F1 (fun b1 hb1 => (hF1 b1 hb1).1)
  have hU2 := ncard_biUnion_finset_le S2_peak F2 (fun b2 hb2 => (hF2 b2 hb2).1)
  have hsub : {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)) ∨
         (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))) ∧
        (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
        (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
        d.sevenTuple = t} ⊆ U1 ∪ U2 := by
    rintro t ⟨p, d, hbox_or, hAM, hD0, ht⟩
    rcases hbox_or with ⟨b1, hr1, hpeak1⟩ | ⟨b2, hr2, hpeak2⟩
    · left
      have hb1_mem : b1 ∈ S1_peak :=
        Finset.mem_filter.mpr ⟨(hS1_iff b1).mpr ⟨p, d, hr1⟩, hpeak1⟩
      exact Set.mem_biUnion hb1_mem ⟨p, d, hr1, hAM, hD0, ht⟩
    · right
      have hb2_mem : b2 ∈ S2_peak :=
        Finset.mem_filter.mpr ⟨(hS2_iff b2).mpr ⟨p, d, hr2⟩, hpeak2⟩
      exact Set.mem_biUnion hb2_mem ⟨p, d, hr2, hAM, hD0, ht⟩
  refine ⟨(hU1.1.union hU2.1).subset hsub, ?_⟩
  have hcard_le :
      (({t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)) ∨
             (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))) ∧
            (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
            (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
            d.sevenTuple = t}.ncard) : ℝ) ≤
        (∑ b1 ∈ S1_peak, ((F1 b1).ncard : ℝ)) + (∑ b2 ∈ S2_peak, ((F2 b2).ncard : ℝ)) := by
    have hnat :
        {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)) ∨
             (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))) ∧
            (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
            (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
            d.sevenTuple = t}.ncard ≤
          (∑ b1 ∈ S1_peak, (F1 b1).ncard) + (∑ b2 ∈ S2_peak, (F2 b2).ncard) :=
      (Set.ncard_le_ncard hsub (hU1.1.union hU2.1)).trans
        ((Set.ncard_union_le U1 U2).trans (Nat.add_le_add hU1.2 hU2.2))
    exact_mod_cast hnat
  have hS1_sum :
      ∑ b1 ∈ S1_peak, ((F1 b1).ncard : ℝ) ≤
        C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 * G1 := by
    calc ∑ b1 ∈ S1_peak, ((F1 b1).ncard : ℝ)
        ≤ ∑ b1 ∈ S1_peak,
            (C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 *
              (b1.Pi1 B) ^ (-((1 : ℝ) / 200))) :=
          Finset.sum_le_sum fun b1 hb1 => (hF1 b1 hb1).2
      _ = C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 *
            (∑ b1 ∈ S1_peak, (b1.Pi1 B) ^ (-((1 : ℝ) / 200))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 *
            (∑ b1 ∈ S1, (b1.Pi1 B) ^ (-((1 : ℝ) / 200))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b1 _ _ =>
            Real.rpow_nonneg (boxR1_Pi1_nonneg hB_pos.le b1) _
      _ ≤ C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 * G1 :=
          mul_le_mul_of_nonneg_left hSum1_le (by positivity)
  have hS2_sum :
      ∑ b2 ∈ S2_peak, ((F2 b2).ncard : ℝ) ≤
        C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 * G2 := by
    calc ∑ b2 ∈ S2_peak, ((F2 b2).ncard : ℝ)
        ≤ ∑ b2 ∈ S2_peak,
            (C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 *
              (b2.Pi2 B) ^ (-((1 : ℝ) / 200))) :=
          Finset.sum_le_sum fun b2 hb2 => (hF2 b2 hb2).2
      _ = C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 *
            (∑ b2 ∈ S2_peak, (b2.Pi2 B) ^ (-((1 : ℝ) / 200))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 *
            (∑ b2 ∈ S2, (b2.Pi2 B) ^ (-((1 : ℝ) / 200))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b2 _ _ =>
            Real.rpow_nonneg (boxR2_Pi2_nonneg hB_pos.le b2) _
      _ ≤ C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 * G2 :=
          mul_le_mul_of_nonneg_left hSum2_le (by positivity)
  calc (({t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
          ∃ (p : Rank2Pair) (d : Rank2Datum p),
            ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)) ∨
             (∃ b2 : BoxR2, RealizesBoxR2 B b2 d ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))) ∧
            (d.A0 : ℝ) * (d.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / (10 : ℝ) ^ (6 : ℕ)) ∧
            (d.D0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) ∧
            d.sevenTuple = t}.ncard) : ℝ)
      ≤ (∑ b1 ∈ S1_peak, ((F1 b1).ncard : ℝ)) + (∑ b2 ∈ S2_peak, ((F2 b2).ncard : ℝ)) := hcard_le
    _ ≤ C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec1 * B ^ 4 * G1 +
        C_fib * C_avg * C_e3 * (C_e3 + 2 * C_e2 ^ 2) * C_dec2 * B ^ 4 * G2 :=
        add_le_add hS1_sum hS2_sum
    _ = C * B ^ 4 := by dsimp only [C]; ring

end Cl3SecondMoment
end
