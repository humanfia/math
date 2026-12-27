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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_local_struct_1
import Formal.Cl3DhN2Lattice.L_local_struct_3
import Formal.Cl3DhN2Lattice.L_local_struct_4
import Formal.Cl3DhN2Lattice.P_densities
import Formal.Cl3DhN2Lattice.L_poisson
import Formal.Cl3DhN2Lattice.L_crt_congruence_density
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_sq_dvd_intCast_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (p : PadicInt p) ^ 2 ∣ (n : PadicInt p) ↔ (p : ℤ) ^ 2 ∣ n := by
  constructor
  · rintro ⟨k, hk⟩
    have h0 : PadicInt.toZModPow 2 (n : PadicInt p) = 0 := by
      rw [hk, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [map_intCast] at h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ 2)).mp h0
    simpa [Nat.cast_pow] using hdvd
  · rintro ⟨k, hk⟩
    refine ⟨(k : PadicInt p), ?_⟩
    have := congr_arg (Int.cast : ℤ → PadicInt p) hk
    simpa using this

private lemma Dnum_intCast_padicInt (p : ℕ) [Fact p.Prime] (x : Fin 4 → ℤ) :
    Dnum (fun i => (x i : PadicInt p)) = ((Dnum x : ℤ) : PadicInt p) := by
  simp only [Dnum]
  push_cast
  rfl

private lemma toFinset_card_eq_ncard {α : Type*} (S : Set α) [Fintype S] :
    S.toFinset.card = S.ncard := by
  have hfin : S.Finite := Set.toFinite S
  rw [Set.ncard_eq_toFinset_card S hfin]
  congr 1
  ext x
  simp

private lemma prod_primeFactors_eq_self_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hfac := Nat.prod_factorization_pow_eq_self hd0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  refine (Finset.prod_congr rfl fun p hp => ?_).trans hfac
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hsupp : p ∈ d.factorization.support := by rwa [Nat.support_factorization]
  have hpos : 0 < d.factorization p := Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsupp)
  have hle : d.factorization p ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ d.factorization p := by omega
    have h2 : p * p ∣ d := by
      rw [← sq]
      exact (Nat.pow_dvd_pow p hge2).trans (Nat.ordProj_dvd d p)
    exact hprime.ne_one (Nat.isUnit_iff.mp (hd p h2))
  have heq : d.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma prod_primeFactors_pow_padicValNat {s : ℕ} (hs0 : s ≠ 0) :
    ∏ p ∈ s.primeFactors, p ^ padicValNat p s = s := by
  have hfac := Nat.prod_factorization_pow_eq_self hs0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  refine (Finset.prod_congr rfl fun p hp => ?_).trans hfac
  rw [Nat.padicValNat_def, Nat.factorization_def s (Nat.prime_of_mem_primeFactors hp)]

private lemma totient_prod_of_pairwise_coprime {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hcop : (S : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j))) :
    Nat.totient (∏ i ∈ S, f i) = ∏ i ∈ S, Nat.totient (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_cop : Nat.Coprime (f a) (∏ i ∈ S, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Nat.totient_mul ha_cop,
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a S)))]

private lemma prod_prime_sq_dvd {S : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ^ 2 ∣ m) :
    (∏ p ∈ S, p ^ 2) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a S)
    have hcop_a : Nat.Coprime (a ^ 2) (∏ p ∈ S, p ^ 2) :=
      Nat.Coprime.prod_right fun p hp =>
        ((Nat.coprime_primes ha_p (hprime p (Finset.mem_insert_of_mem hp))).mpr
          (fun h => ha (h ▸ hp))).pow 2 2
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma sq_dvd_int_iff_forall_primeFactors {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (n : ℤ) :
    (d : ℤ) ^ 2 ∣ n ↔ ∀ p ∈ d.primeFactors, (p : ℤ) ^ 2 ∣ n := by
  have hprod : ∏ p ∈ d.primeFactors, p ^ 2 = d ^ 2 := by
    rw [Finset.prod_pow, prod_primeFactors_eq_self_of_squarefree hd hd0]
  constructor
  · intro h p hp
    have hpd : p ^ 2 ∣ d ^ 2 := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun q => q ^ 2) hp
    exact dvd_trans (by exact_mod_cast hpd) h
  · intro h
    have hnat : ∀ p ∈ d.primeFactors, p ^ 2 ∣ n.natAbs := fun p hp => by
      have hpz : ((p ^ 2 : ℕ) : ℤ) ∣ n := by simpa [Nat.cast_pow] using h p hp
      exact Int.natCast_dvd.mp hpz
    have hdvd_nat : d ^ 2 ∣ n.natAbs := by
      rw [← hprod]
      exact prod_prime_sq_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) hnat
    have : ((d ^ 2 : ℕ) : ℤ) ∣ n := Int.natCast_dvd.mpr hdvd_nat
    simpa [Nat.cast_pow] using this

private lemma two_pow_card_primeFactors_le_card_divisors {d : ℕ} (hd : Squarefree d)
    (hd0 : d ≠ 0) :
    2 ^ d.primeFactors.card ≤ d.divisors.card := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_self_of_squarefree hd hd0
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powerset] at hT
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset T d.primeFactors id hT
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    dsimp only at heq
    ext p
    constructor
    · intro hp₁
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hT₁ hp₁)
      have hdvd : p ∣ ∏ q ∈ T₂, q := by
        rw [← heq]
        exact Finset.dvd_prod_of_mem id hp₁
      obtain ⟨q, hq₂, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (hT₂ hq₂)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq]
    · intro hp₂
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hT₂ hp₂)
      have hdvd : p ∣ ∏ q ∈ T₁, q := by
        rw [heq]
        exact Finset.dvd_prod_of_mem id hp₂
      obtain ⟨q, hq₁, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (hT₁ hq₁)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq]

private lemma localValidSet_toZModPow_density (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    ((((fun (y : Fin 4 → PadicInt p) (i : Fin 4) =>
      PadicInt.toZModPow (6 * padicValNat p s + localExp p) (y i)) ''
        localValidSet p s).ncard : ℝ) /
      (p : ℝ) ^ (4 * (6 * padicValNat p s + localExp p))) =
      sigmaLocal p (padicValNat p s) := by
  have hmeas := (localValidSet_mod_pow p s hs).2.2.2.2.2
  have hsig := (localValidSet_measure_eq_sigmaLocal p s hs).2.2
  rw [← hsig, hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

private lemma inv_sq_prime_bounds {p : ℕ} (hp : p.Prime) :
    (0 : ℝ) < 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsq : (1 : ℝ) < (p : ℝ) ^ 2 := one_lt_pow₀ hp1 (by norm_num)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hsq⟩

private lemma sigmaBase_pos_and_le {s : ℕ} (hs : 1 ≤ s) :
    0 < sigmaBase s ∧ sigmaBase s ≤ Real.pi ^ 4 / 36 * sigmaGlobal s := by
  have hs0 : s ≠ 0 := by omega
  have hbase_prime : ∀ p ∈ basePrimes s, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp'
  obtain ⟨hloc, _, _, _, hglob⟩ := sigmaLocal_eq
  constructor
  · unfold sigmaBase
    refine Finset.prod_pos fun p hp_mem => ?_
    have hp : p.Prime := hbase_prime p hp_mem
    have : Fact p.Prime := ⟨hp⟩
    rw [dif_pos hp, hloc p (padicValNat p s)]
    have ⟨_, hinv_lt⟩ := inv_sq_prime_bounds hp
    have hfac1 : 0 < (1 - 1 / (p : ℝ) ^ 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hinv_lt)
    have htot_pos : (0 : ℝ) < (Nat.totient (p ^ padicValNat p s) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (6 * padicValNat p s) :=
      pow_pos (by exact_mod_cast hp.pos) _
    exact mul_pos hfac1 (div_pos htot_pos hpow_pos)
  · have h1 : sigmaBase s ≤
        ∏ p ∈ basePrimes s,
          (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) := by
      unfold sigmaBase
      refine Finset.prod_le_prod₀ (fun p hp_mem => ?_) (fun p hp_mem => ?_)
      · have hp : p.Prime := hbase_prime p hp_mem
        have : Fact p.Prime := ⟨hp⟩
        rw [dif_pos hp, hloc p (padicValNat p s)]
        exact mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (by positivity))
      · have hp : p.Prime := hbase_prime p hp_mem
        have : Fact p.Prime := ⟨hp⟩
        rw [dif_pos hp, hloc p (padicValNat p s)]
        have ⟨hinv_pos, hinv_lt⟩ := inv_sq_prime_bounds hp
        have hsub0 : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := sub_nonneg.mpr hinv_lt.le
        have hsub1 : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := sub_le_self 1 hinv_pos.le
        have hsq_le : (1 - 1 / (p : ℝ) ^ 2) ^ 2 ≤ 1 := by
          rw [sq]
          exact mul_le_one₀ hsub1 hsub0 hsub1
        exact mul_le_of_le_one_left (by positivity) hsq_le
    have h2 :
        (∏ p ∈ basePrimes s,
          (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s)) =
        ∏ p ∈ s.primeFactors,
          (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) := by
      unfold basePrimes
      by_cases h2mem : 2 ∈ s.primeFactors
      · rw [Finset.insert_eq_of_mem h2mem]
      · rw [Finset.prod_insert h2mem]
        have hndvd : ¬ (2 ∣ s) := fun hdvd =>
          h2mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hs0⟩)
        have hv : padicValNat 2 s = 0 := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def s Nat.prime_two]
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        simp [hv]
    have h3 :
        (∏ p ∈ s.primeFactors,
          (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s)) =
        (Nat.totient s : ℝ) / (s : ℝ) ^ 6 := by
      rw [Finset.prod_div_distrib]
      congr 1
      · have hcop_s : (s.primeFactors : Set ℕ).Pairwise
            (fun p q => Nat.Coprime (p ^ padicValNat p s) (q ^ padicValNat q s)) := by
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
        have htot_eq :
            ∏ p ∈ s.primeFactors, Nat.totient (p ^ padicValNat p s) = Nat.totient s := by
          rw [← totient_prod_of_pairwise_coprime s.primeFactors
            (fun p => p ^ padicValNat p s) hcop_s,
            prod_primeFactors_pow_padicValNat hs0]
        exact_mod_cast htot_eq
      · have hden_eq : ∏ p ∈ s.primeFactors, p ^ (6 * padicValNat p s) = s ^ 6 := by
          calc ∏ p ∈ s.primeFactors, p ^ (6 * padicValNat p s)
              = ∏ p ∈ s.primeFactors, (p ^ padicValNat p s) ^ 6 :=
                Finset.prod_congr rfl fun p _ => by rw [mul_comm, pow_mul]
            _ = (∏ p ∈ s.primeFactors, p ^ padicValNat p s) ^ 6 := Finset.prod_pow _ _ _
            _ = s ^ 6 := by rw [prod_primeFactors_pow_padicValNat hs0]
        exact_mod_cast hden_eq
    have h4 : (Nat.totient s : ℝ) / (s : ℝ) ^ 6 = Real.pi ^ 4 / 36 * sigmaGlobal s := by
      rw [hglob s hs]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rw [h2, h3, h4] at h1
    exact h1

private lemma dProd_pos_and_le {d : ℕ} (hd : Squarefree d) (hd1 : 1 ≤ d) :
    0 < (∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1) ∧
    (∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1) ≤
      (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨_, hloc0, _, _, _⟩ := sigmaLocal_eq
  have hterm_pos : ∀ p ∈ d.primeFactors,
      0 < (if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    rw [dif_pos hp, hloc0 p]
    have ⟨hinv_pos, hinv_lt⟩ := inv_sq_prime_bounds hp
    have hfac : 1 - (1 - 1 / (p : ℝ) ^ 2) ^ 2 =
        (1 / (p : ℝ) ^ 2) * (2 - 1 / (p : ℝ) ^ 2) := by ring
    rw [hfac]
    exact mul_pos hinv_pos (by linarith)
  constructor
  · exact Finset.prod_pos hterm_pos
  · have h1 :
        (∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1) ≤
        ∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ) ^ 2 := by
      refine Finset.prod_le_prod₀ (fun p hp_mem => ?_) (fun p hp_mem => ?_)
      · exact (hterm_pos p hp_mem).le
      · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have : Fact p.Prime := ⟨hp⟩
        rw [dif_pos hp, hloc0 p]
        have hfac : 1 - (1 - 1 / (p : ℝ) ^ 2) ^ 2 =
            2 / (p : ℝ) ^ 2 - (1 / (p : ℝ) ^ 2) ^ 2 := by ring
        rw [hfac]
        exact sub_le_self _ (sq_nonneg _)
    have h2 :
        (∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ) ^ 2) =
        ((2 ^ d.primeFactors.card : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
      congr 1
      · norm_cast
      · have hdsq : ∏ p ∈ d.primeFactors, p ^ 2 = d ^ 2 := by
          rw [Finset.prod_pow, prod_primeFactors_eq_self_of_squarefree hd hd0]
        exact_mod_cast hdsq
    have h3 : ((2 ^ d.primeFactors.card : ℕ) : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast two_pow_card_primeFactors_le_card_divisors hd hd0
    calc (∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1)
        ≤ ∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ) ^ 2 := h1
      _ = ((2 ^ d.primeFactors.card : ℕ) : ℝ) / (d : ℝ) ^ 2 := h2
      _ ≤ (d.divisors.card : ℝ) / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h3 (sq_nonneg _)

theorem sieve_poisson_asymp (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X T D₁ : ℝ), X1 ≤ X → T = X ^ (1 / 400 : ℝ) → D₁ = X ^ (1 / 32 : ℝ) →
      ∀ ε₀ : ℝ, X ^ (-1 / 400 : ℝ) ≤ ε₀ → ε₀ ≤ 1 / 4 →
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
        (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
        tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
        (∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
      ∀ s : ℕ, 1 ≤ s → (s : ℝ) < 2 * T →
      ∀ d : ℕ, Squarefree d → 1 ≤ d → (d : ℝ) ≤ D₁ ^ 2 → Nat.Coprime d (2 * s) →
      ∀ δ : ℝ,
        δ = sigmaBase s *
          (∏ p ∈ d.primeFactors, if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1) →
        |(∑' x : Fin 4 → ℤ,
            Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
              (fun x => archWeight X T s η (fun i => (x i : ℝ))) x) -
          δ * fiberIntegral X T s η| ≤ C * X⁻¹ ∧
          0 < δ ∧
          δ ≤ Real.pi ^ 4 / 36 * sigmaGlobal s * ((d.divisors.card : ℝ) / (d : ℝ) ^ 2) := by
  classical
  obtain ⟨C, hC_pos, hPois⟩ := (poisson_congruence_bound B hB).2
  refine ⟨C, hC_pos, ?_⟩
  intro X T D₁ hX hT hD₁ ε₀ hε_lo hε_hi η hη_smooth hη_01 hη_supp hη_deriv
    s hs hsT d hd_sqf hd1 hdD₁ hcop δ hδ
  have hd0 : d ≠ 0 := by omega
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ X1 := by
      unfold X1
      exact one_le_pow₀ (by norm_num)
    exact this.trans hX
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX_ge1
  obtain ⟨_, h4T, _, _, _, _, h4096, _⟩ :=
    (sieve_param_bounds X T D₁ (3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) hX hT hD₁ rfl).1
  -- Disjointness and basic prime properties for `basePrimes s` and `d.primeFactors`
  have hbase_prime : ∀ p ∈ basePrimes s, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp'
  have hd_not_dvd_2s : ∀ p ∈ d.primeFactors, ¬ (p ∣ 2 * s) := by
    intro p hp h2s
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have h1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h2s
    exact hprime.not_dvd_one h1
  have hdisj : Disjoint (basePrimes s) d.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpb hpd
    apply hd_not_dvd_2s p hpd
    rcases Finset.mem_insert.mp hpb with rfl | hps
    · exact dvd_mul_right 2 s
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hps) 2
  -- CRT setup on `P := basePrimes s ∪ d.primeFactors`
  let P : Finset ℕ := basePrimes s ∪ d.primeFactors
  let M : ℕ → ℕ := fun p => 6 * padicValNat p s + localExp p
  let A : (p : ℕ) → Finset (Fin 4 → ZMod (p ^ M p)) := fun p =>
    if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      haveI : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let Sfin : Finset (Fin 4 → ZMod (p ^ M p)) :=
        ((fun (y : Fin 4 → PadicInt p) (i : Fin 4) =>
          PadicInt.toZModPow (M p) (y i)) '' localValidSet p s).toFinset
      if p ∈ basePrimes s then Sfin else Sfinᶜ
    else
      ∅
  let Q : ℕ := ∏ p ∈ P, p ^ M p
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpb | hpd
    · exact hbase_prime p hpb
    · exact Nat.prime_of_mem_primeFactors hpd
  have hM_pos : ∀ p ∈ P, 1 ≤ M p := by
    intro p _
    simp only [M, localExp]
    split_ifs <;> omega
  have hd_val : ∀ p ∈ d.primeFactors, padicValNat p s = 0 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hndvd : ¬ (p ∣ s) := fun h => hd_not_dvd_2s p hp (dvd_mul_of_dvd_right h 2)
    rw [Nat.padicValNat_def, ← Nat.factorization_def s hprime]
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  have hd_M : ∀ p ∈ d.primeFactors, M p = 2 := by
    intro p hp
    have hp2 : p ≠ 2 := fun h => hd_not_dvd_2s p hp (h ▸ dvd_mul_right 2 s)
    simp [M, hd_val p hp, localExp, hp2]
  obtain ⟨hQ_ge1, 𝒜, h𝒜_mem, h𝒜_dens⟩ :=
    crt_congruence_density.1 P M A Q hP_prime hM_pos rfl
  -- Part (1a): Exact congruence set characterization
  have hset_iff : ∀ x : Fin 4 → ℤ,
      (x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x) ↔
        (fun i : Fin 4 => (x i : ZMod Q)) ∈ 𝒜 := by
    intro x
    rw [h𝒜_mem]
    have h1 : x ∈ Ubase s ↔
        ∀ p ∈ basePrimes s, (fun i : Fin 4 => (x i : ZMod (p ^ M p))) ∈ A p := by
      constructor
      · intro hx p hp_mem
        have hp : p.Prime := hbase_prime p hp_mem
        have : Fact p.Prime := ⟨hp⟩
        have : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
        simp only [A, dif_pos hp, if_pos hp_mem, Set.mem_toFinset]
        exact ((localValidSet_mod_pow p s hs).2.2.2.2.1 x).mp (hx p hp_mem)
      · intro hx p inst hp_mem
        have hp : p.Prime := inst.out
        have : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hmem := hx p hp_mem
        simp only [A, dif_pos hp, if_pos hp_mem, Set.mem_toFinset] at hmem
        exact ((localValidSet_mod_pow p s hs).2.2.2.2.1 x).mpr hmem
    have h2 : (d : ℤ) ^ 2 ∣ Dnum x ↔
        ∀ p ∈ d.primeFactors, (fun i : Fin 4 => (x i : ZMod (p ^ M p))) ∈ A p := by
      rw [sq_dvd_int_iff_forall_primeFactors hd_sqf hd0 (Dnum x)]
      refine forall₂_congr fun p hp_mem => ?_
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_not_base : p ∉ basePrimes s := Finset.disjoint_right.mp hdisj hp_mem
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      simp only [A, dif_pos hp, if_neg hp_not_base, Finset.mem_compl, Set.mem_toFinset]
      rw [← (localValidSet_mod_pow p s hs).2.2.2.2.1 x,
        (localValidSet_of_coprime_two_mul p s hs (hd_not_dvd_2s p hp_mem)).2,
        Set.mem_ofPred_eq, not_not, Dnum_intCast_padicInt p x,
        padicInt_sq_dvd_intCast_iff p (Dnum x)]
    rw [h1, h2]
    constructor
    · rintro ⟨hb, hd'⟩ p hp
      rcases Finset.mem_union.mp hp with hpb | hpd
      · exact hb p hpb
      · exact hd' p hpd
    · intro h
      exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
        fun p hp => h p (Finset.mem_union_right _ hp)⟩
  -- Part (1b): Exact density calculation `(𝒜.card : ℝ) / (Q : ℝ) ^ 4 = δ`
  have hdens_eq : (𝒜.card : ℝ) / (Q : ℝ) ^ 4 = δ := by
    rw [h𝒜_dens, Finset.prod_union hdisj, hδ]
    congr 1
    · unfold sigmaBase
      refine Finset.prod_congr rfl fun p hp_mem => ?_
      have hp : p.Prime := hbase_prime p hp_mem
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      simp only [A, dif_pos hp, if_pos hp_mem]
      rw [toFinset_card_eq_ncard]
      exact localValidSet_toZModPow_density p s hs
    · refine Finset.prod_congr rfl fun p hp_mem => ?_
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_not_base : p ∉ basePrimes s := Finset.disjoint_right.mp hdisj hp_mem
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero (p ^ M p) := ⟨pow_ne_zero _ hp.ne_zero⟩
      simp only [A, dif_pos hp, if_neg hp_not_base]
      set S : Set (Fin 4 → ZMod (p ^ M p)) :=
        (fun (y : Fin 4 → PadicInt p) (i : Fin 4) =>
          PadicInt.toZModPow (M p) (y i)) '' localValidSet p s
      have hcard_univ : Fintype.card (Fin 4 → ZMod (p ^ M p)) = p ^ (4 * M p) := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]
      have hcard_sum : S.toFinset.card + S.toFinsetᶜ.card = p ^ (4 * M p) := by
        have hcompl := Finset.card_compl S.toFinset
        have hle := Finset.card_le_univ S.toFinset
        rw [hcard_univ] at hcompl hle
        omega
      have hcard_sumR :
          (S.toFinset.card : ℝ) + (S.toFinsetᶜ.card : ℝ) = (p : ℝ) ^ (4 * M p) := by
        exact_mod_cast hcard_sum
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ (4 * M p) := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        positivity
      have hratio :
          (S.toFinsetᶜ.card : ℝ) / (p : ℝ) ^ (4 * M p) =
            1 - (S.toFinset.card : ℝ) / (p : ℝ) ^ (4 * M p) := by
        field_simp [hp_pos.ne']
        linarith
      have hloc_d : (S.ncard : ℝ) / (p : ℝ) ^ (4 * M p) = sigmaLocal p 0 := by
        calc (S.ncard : ℝ) / (p : ℝ) ^ (4 * M p)
            = sigmaLocal p (padicValNat p s) := localValidSet_toZModPow_density p s hs
          _ = sigmaLocal p 0 := by rw [hd_val p hp_mem]
      rw [hratio, toFinset_card_eq_ncard, hloc_d]
  -- Part (1c): Modulus bound `(Q : ℝ) ≤ X ^ (1 / 6 : ℝ)`
  have hQ_nat : Q ≤ 16 * s ^ 8 * d ^ 2 := by
    change ∏ p ∈ basePrimes s ∪ d.primeFactors, p ^ M p ≤ 16 * s ^ 8 * d ^ 2
    rw [Finset.prod_union hdisj]
    have h1 : ∏ p ∈ basePrimes s, p ^ M p ≤ 16 * s ^ 8 :=
      (crt_congruence_density.2 s hs).2
    have h2 : ∏ p ∈ d.primeFactors, p ^ M p = d ^ 2 := by
      calc ∏ p ∈ d.primeFactors, p ^ M p
          = ∏ p ∈ d.primeFactors, p ^ 2 := Finset.prod_congr rfl fun p hp => by rw [hd_M p hp]
        _ = (∏ p ∈ d.primeFactors, p) ^ 2 := Finset.prod_pow _ _ _
        _ = d ^ 2 := by rw [prod_primeFactors_eq_self_of_squarefree hd_sqf hd0]
    rw [h2]
    exact Nat.mul_le_mul_right (d ^ 2) h1
  have hQ_le : (Q : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
    have hQ_cast : (Q : ℝ) ≤ 16 * (s : ℝ) ^ 8 * (d : ℝ) ^ 2 := by exact_mod_cast hQ_nat
    have hs_pow : (s : ℝ) ^ 8 ≤ (2 * T) ^ 8 :=
      pow_le_pow_left₀ (Nat.cast_nonneg s) hsT.le 8
    have hd_pow : (d : ℝ) ^ 2 ≤ (D₁ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hdD₁ 2
    have hT8 : T ^ 8 = X ^ (8 / 400 : ℝ) := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hD4 : D₁ ^ 4 = X ^ (4 / 32 : ℝ) := by
      rw [hD₁, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hTD : T ^ 8 * D₁ ^ 4 = X ^ (29 / 200 : ℝ) := by
      rw [hT8, hD4, ← Real.rpow_add hX_pos]
      norm_num
    have h1 : 16 * (s : ℝ) ^ 8 * (d : ℝ) ^ 2 ≤ 16 * (2 * T) ^ 8 * (D₁ ^ 2) ^ 2 := by
      gcongr
    have h2 : 16 * (2 * T) ^ 8 * (D₁ ^ 2) ^ 2 = 4096 * (T ^ 8 * D₁ ^ 4) := by ring
    calc (Q : ℝ) ≤ 16 * (s : ℝ) ^ 8 * (d : ℝ) ^ 2 := hQ_cast
      _ ≤ 16 * (2 * T) ^ 8 * (D₁ ^ 2) ^ 2 := h1
      _ = 4096 * X ^ (29 / 200 : ℝ) := by rw [h2, hTD]
      _ ≤ X ^ (1 / 6 : ℝ) := h4096
  -- Part (1d): Apply Poisson summation bound
  have hpart1 :
      |(∑' x : Fin 4 → ℤ,
          Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
            (fun x => archWeight X T s η (fun i => (x i : ℝ))) x) -
        δ * fiberIntegral X T s η| ≤ C * X⁻¹ := by
    have hsum_eq :
        (∑' x : Fin 4 → ℤ,
          Set.indicator {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
            (fun x => archWeight X T s η (fun i => (x i : ℝ))) x) =
        (∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ 𝒜 then
            archWeight X T s η (fun i => (x i : ℝ))
          else 0) := by
      refine tsum_congr fun x => ?_
      rw [Set.indicator_apply]
      by_cases h1 : x ∈ {x : Fin 4 → ℤ | x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x}
      · rw [if_pos h1, if_pos ((hset_iff x).mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 ((hset_iff x).mpr h2))]
    rw [hsum_eq, ← hdens_eq]
    have hε_lo' : X ^ (-(1 / 400 : ℝ)) ≤ ε₀ := by
      convert hε_lo using 2
      norm_num
    exact hPois ε₀ η X T s Q 𝒜 hε_lo' hε_hi (fun u => (hη_01 u).1) hη_smooth hη_supp
      hη_deriv hX_ge1 hT h4T.le hs hsT hQ_ge1 hQ_le
  -- Part (2): Positivity and upper bound for `δ`
  obtain ⟨hsigmaBase_pos, hsigmaBase_le⟩ := sigmaBase_pos_and_le hs
  obtain ⟨hdProd_pos, hdProd_le⟩ := dProd_pos_and_le hd_sqf hd1
  refine ⟨hpart1, ?_, ?_⟩
  · rw [hδ]
    exact mul_pos hsigmaBase_pos hdProd_pos
  · rw [hδ]
    exact mul_le_mul hsigmaBase_le hdProd_le hdProd_pos.le
      (hsigmaBase_pos.le.trans hsigmaBase_le)

end Cl3DhN2Lattice
end
