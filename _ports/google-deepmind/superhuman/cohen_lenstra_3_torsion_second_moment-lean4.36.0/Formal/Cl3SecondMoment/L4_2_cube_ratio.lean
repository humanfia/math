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
import Formal.Cl3SecondMoment.L1_prime_splitting

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma span_nat_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)] {m : ℕ} (hm : 1 ≤ m) :
    Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma two_le_absNorm_of_isPrime {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    2 ≤ Ideal.absNorm P := by
  have hne0 : Ideal.absNorm P ≠ 0 := by
    intro h0
    exact hP0 (Ideal.absNorm_eq_zero_iff.mp h0)
  have hne1 : Ideal.absNorm P ≠ 1 := by
    intro h1
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  omega

private lemma finiteMultiplicity_of_isPrime {D : ℕ} [Fact (IsNegFundDisc D)]
    {P I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hI : I ≠ ⊥) :
    FiniteMultiplicity P I := by
  refine ⟨Ideal.absNorm I, fun hdvd => ?_⟩
  have hpos : 0 < Ideal.absNorm I := by
    have hne0 : Ideal.absNorm I ≠ 0 := fun h0 => hI (Ideal.absNorm_eq_zero_iff.mp h0)
    omega
  have hdvd_norm : Ideal.absNorm P ^ (Ideal.absNorm I + 1) ∣ Ideal.absNorm I := by
    simpa [map_pow] using map_dvd Ideal.absNorm hdvd
  have hle_norm : Ideal.absNorm P ^ (Ideal.absNorm I + 1) ≤ Ideal.absNorm I :=
    Nat.le_of_dvd hpos hdvd_norm
  have h2le : 2 ≤ Ideal.absNorm P := two_le_absNorm_of_isPrime hP hP0
  have h2pow : 2 ^ (Ideal.absNorm I + 1) ≤ Ideal.absNorm P ^ (Ideal.absNorm I + 1) :=
    Nat.pow_le_pow_left h2le _
  have hlt : Ideal.absNorm I < 2 ^ Ideal.absNorm I := Nat.lt_two_pow_self
  have hpow_le : 2 ^ Ideal.absNorm I ≤ 2 ^ (Ideal.absNorm I + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  omega

private lemma ideal_multiplicity_eq_zero_of_not_dvd {D : ℕ} [Fact (IsNegFundDisc D)]
    {P I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hnd : ¬ (P ∣ I)) :
    multiplicity P I = 0 := by
  by_contra h0
  have h1 : 1 ≤ multiplicity P I := Nat.pos_of_ne_zero h0
  exact hnd (dvd_trans (by simpa using pow_dvd_pow P h1) (pow_multiplicity_dvd P I))

private lemma ideal_multiplicity_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    {R a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hR : R.IsPrime) (hR0 : R ≠ ⊥) (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    multiplicity R (a * b) = multiplicity R a + multiplicity R b := by
  have hRprime : Prime R := Ideal.prime_of_isPrime hR0 hR
  have hfa : FiniteMultiplicity R a := finiteMultiplicity_of_isPrime hR hR0 ha
  have hfb : FiniteMultiplicity R b := finiteMultiplicity_of_isPrime hR hR0 hb
  have hab : a * b ≠ ⊥ := mul_ne_zero ha hb
  have hfab : FiniteMultiplicity R (a * b) := finiteMultiplicity_of_isPrime hR hR0 hab
  set k := multiplicity R a
  set l := multiplicity R b
  have hk_dvd : R ^ k ∣ a := pow_multiplicity_dvd R a
  have hl_dvd : R ^ l ∣ b := pow_multiplicity_dvd R b
  have hge : k + l ≤ multiplicity R (a * b) := by
    apply hfab.le_multiplicity_of_pow_dvd
    rw [pow_add]
    exact mul_dvd_mul hk_dvd hl_dvd
  have hle : multiplicity R (a * b) ≤ k + l := by
    by_contra hgt
    have hsucc : k + l + 1 ≤ multiplicity R (a * b) := by omega
    have hdvd : R ^ (k + l + 1) ∣ a * b :=
      dvd_trans (pow_dvd_pow R hsucc) (pow_multiplicity_dvd R (a * b))
    rcases hk_dvd with ⟨a', ha'⟩
    rcases hl_dvd with ⟨b', hb'⟩
    have hna' : ¬ (R ∣ a') := by
      intro hRa'
      have : R ^ (k + 1) ∣ a := by
        rw [ha', pow_succ]
        exact mul_dvd_mul_left (R ^ k) hRa'
      have := hfa.le_multiplicity_of_pow_dvd this
      omega
    have hnb' : ¬ (R ∣ b') := by
      intro hRb'
      have : R ^ (l + 1) ∣ b := by
        rw [hb', pow_succ]
        exact mul_dvd_mul_left (R ^ l) hRb'
      have := hfb.le_multiplicity_of_pow_dvd this
      omega
    have hnab' : ¬ (R ∣ a' * b') := fun h => (hRprime.2.2 a' b' h).elim hna' hnb'
    have hmul_eq : a * b = R ^ (k + l) * (a' * b') := by
      rw [ha', hb', pow_add, mul_mul_mul_comm]
    rw [hmul_eq, pow_succ] at hdvd
    have hRkl0 : R ^ (k + l) ≠ ⊥ := pow_ne_zero (k + l) hR0
    exact hnab' ((mul_dvd_mul_iff_left hRkl0).mp hdvd)
  exact le_antisymm hle hge

private lemma ideal_multiplicity_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    {R a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hR : R.IsPrime) (hR0 : R ≠ ⊥) (ha : a ≠ ⊥) (n : ℕ) :
    multiplicity R (a ^ n) = n * multiplicity R a := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    apply ideal_multiplicity_eq_zero_of_not_dvd
    intro hR1
    have hle : (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) ≤ R := by
      simpa [Ideal.one_eq_top] using Ideal.dvd_iff_le.mp hR1
    exact hR.ne_top (top_le_iff.mp hle)
  | succ n ih =>
    rw [pow_succ, ideal_multiplicity_mul hR hR0 (pow_ne_zero n ha) ha, ih, Nat.succ_mul]

private lemma ideal_multiplicity_self {D : ℕ} [Fact (IsNegFundDisc D)]
    {R : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hR : R.IsPrime) (hR0 : R ≠ ⊥) :
    multiplicity R R = 1 := by
  have hfR : FiniteMultiplicity R R := finiteMultiplicity_of_isPrime hR hR0 hR0
  have hge : 1 ≤ multiplicity R R := hfR.le_multiplicity_of_pow_dvd (by simp)
  have hle : multiplicity R R ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ multiplicity R R := by omega
    have hdvd : R * R ∣ R * 1 := by
      simpa [sq, mul_one] using dvd_trans (pow_dvd_pow R h2) (pow_multiplicity_dvd R R)
    have hR1 : R ∣ 1 := (mul_dvd_mul_iff_left hR0).mp hdvd
    have hle' : (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) ≤ R := by
      simpa [Ideal.one_eq_top] using Ideal.dvd_iff_le.mp hR1
    exact hR.ne_top (top_le_iff.mp hle')
  exact le_antisymm hle hge

private lemma exists_prime_nat_mem_aux {D : ℕ} [Fact (IsNegFundDisc D)]
    {Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hQ : Q.IsPrime) :
    ∀ n : ℕ, 2 ≤ n → (n : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q →
      ∃ p : ℕ, Nat.Prime p ∧ (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hmem
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    rcases hpdvd with ⟨k, hnk⟩
    have hmul : (p : NumberField.RingOfIntegers (ImagQuadField D)) *
        (k : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
      rw [← Nat.cast_mul, ← hnk]
      exact hmem
    rcases hQ.mem_or_mem hmul with hpQ | hkQ
    · exact ⟨p, hp, hpQ⟩
    · have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hnk
        omega
      have hk1 : k ≠ 1 := by
        intro h1
        rw [h1, Nat.cast_one] at hkQ
        exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr hkQ)
      have hk_lt : k < n := by
        rw [hnk]
        nlinarith [hp.two_le]
      exact ih k hk_lt (by omega) hkQ

private lemma exists_prime_nat_mem {D : ℕ} [Fact (IsNegFundDisc D)]
    {Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q :=
  exists_prime_nat_mem_aux hQ (Ideal.absNorm Q) (two_le_absNorm_of_isPrime hQ hQ0)
    (Ideal.absNorm_mem Q)

private lemma ideal_dvd_of_forall_multiplicity_le {D : ℕ} [Fact (IsNegFundDisc D)]
    {a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hmult : ∀ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      Q.IsPrime → Q ≠ ⊥ → multiplicity Q a ≤ multiplicity Q b) :
    a ∣ b := by
  suffices ∀ n : ℕ, ∀ a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      Ideal.absNorm a = n → a ≠ ⊥ → b ≠ ⊥ →
      (∀ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        Q.IsPrime → Q ≠ ⊥ → multiplicity Q a ≤ multiplicity Q b) → a ∣ b by
    exact this (Ideal.absNorm a) a b rfl ha hb hmult
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn ha hb hmult
    by_cases ha_top : a = ⊤
    · subst ha_top
      exact Ideal.dvd_iff_le.mpr le_top
    · obtain ⟨Q, hQmax, haQ⟩ := Ideal.exists_le_maximal a ha_top
      have hQ : Q.IsPrime := hQmax.isPrime
      have hQ0 : Q ≠ ⊥ := fun h0 => ha (le_bot_iff.mp (h0 ▸ haQ))
      have hQa : Q ∣ a := Ideal.dvd_iff_le.mpr haQ
      have hfa : FiniteMultiplicity Q a := finiteMultiplicity_of_isPrime hQ hQ0 ha
      have h1a : 1 ≤ multiplicity Q a :=
        hfa.le_multiplicity_of_pow_dvd (by simpa using hQa)
      have h1b : 1 ≤ multiplicity Q b := h1a.trans (hmult Q hQ hQ0)
      have hQb : Q ∣ b :=
        dvd_trans (by simpa using pow_dvd_pow Q h1b) (pow_multiplicity_dvd Q b)
      rcases hQa with ⟨a', rfl⟩
      rcases hQb with ⟨b', rfl⟩
      have ha' : a' ≠ ⊥ := by
        intro h0
        apply ha
        rw [h0, ← Ideal.zero_eq_bot, mul_zero]
      have hb' : b' ≠ ⊥ := by
        intro h0
        apply hb
        rw [h0, ← Ideal.zero_eq_bot, mul_zero]
      have ha'_pos : 1 ≤ Ideal.absNorm a' := by
        have hne0 : Ideal.absNorm a' ≠ 0 := fun h0 => ha' (Ideal.absNorm_eq_zero_iff.mp h0)
        omega
      have hQ_ge2 : 2 ≤ Ideal.absNorm Q := two_le_absNorm_of_isPrime hQ hQ0
      have hn_lt : Ideal.absNorm a' < n := by
        rw [← hn, map_mul]
        nlinarith
      have hmult' : ∀ R : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          R.IsPrime → R ≠ ⊥ → multiplicity R a' ≤ multiplicity R b' := by
        intro R hR hR0
        have hle := hmult R hR hR0
        rw [ideal_multiplicity_mul hR hR0 hQ0 ha', ideal_multiplicity_mul hR hR0 hQ0 hb'] at hle
        omega
      exact mul_dvd_mul_left Q (ih (Ideal.absNorm a') hn_lt a' b' rfl ha' hb' hmult')

private lemma not_dvd_span_nat_of_not_dvd {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hP : P.IsPrime)
    {p m : ℕ} (hp : Nat.Prime p)
    (hpP : (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P)
    (hndvd : ¬ (p ∣ m)) :
    ¬ (P ∣ Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) := by
  intro hdvd
  have hmP : (m : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P :=
    (Ideal.dvd_iff_le.mp hdvd) (Ideal.subset_span rfl)
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m := by
    have h := Nat.gcd_eq_gcd_ab p m
    simpa [hcop.gcd_eq_one] using h
  have h1O : (1 : NumberField.RingOfIntegers (ImagQuadField D)) =
      (p : NumberField.RingOfIntegers (ImagQuadField D)) *
        (Nat.gcdA p m : NumberField.RingOfIntegers (ImagQuadField D)) +
      (m : NumberField.RingOfIntegers (ImagQuadField D)) *
        (Nat.gcdB p m : NumberField.RingOfIntegers (ImagQuadField D)) := by
    have h := congrArg (Int.cast : ℤ → NumberField.RingOfIntegers (ImagQuadField D)) hbez
    simpa using h
  have h1P : (1 : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P := by
    rw [h1O]
    exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hmP)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)

private lemma even_multiplicity_span_nat_of_ramified {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hP : P.IsPrime)
    {p : ℕ} (hp : Nat.Prime p)
    (hram : Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ^ 2) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ k : ℕ, multiplicity P
        (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) = 2 * k := by
  have hP0 : P ≠ ⊥ := by
    intro h0
    apply span_nat_ne_bot (D := D) hp.one_le
    rw [hram, h0]
    simp
  have hpP : (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P := by
    have hmem : (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P ^ 2 := by
      rw [← hram]
      exact Ideal.subset_span rfl
    exact Ideal.pow_le_self (by norm_num : 2 ≠ 0) hmem
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨m', rfl⟩
      have hm'1 : 1 ≤ m' := by nlinarith [hp.two_le]
      have hm'lt : m' < p * m' := by nlinarith [hp.two_le]
      obtain ⟨k, hk⟩ := ih m' hm'lt hm'1
      have hspan : Ideal.span {((p * m' : ℕ) : NumberField.RingOfIntegers (ImagQuadField D))} =
          P ^ 2 * Ideal.span {(m' : NumberField.RingOfIntegers (ImagQuadField D))} := by
        rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, hram]
      have hP20 : P ^ 2 ≠ ⊥ := by
        rw [← hram]
        exact span_nat_ne_bot (D := D) hp.one_le
      have hm'0 : Ideal.span {(m' : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ :=
        span_nat_ne_bot (D := D) hm'1
      refine ⟨k + 1, ?_⟩
      rw [hspan, ideal_multiplicity_mul hP hP0 hP20 hm'0,
        ideal_multiplicity_pow hP hP0 hP0 2, ideal_multiplicity_self hP hP0, hk]
      omega
    · refine ⟨0, ?_⟩
      exact ideal_multiplicity_eq_zero_of_not_dvd (not_dvd_span_nat_of_not_dvd hP hp hpP hpm)

private lemma conjIdeal_involutive {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (conjIdeal I) = I := by
  simp only [conjIdeal, Ideal.map_map]
  have hid : (conjAut D).toRingHom.comp (conjAut D).toRingHom = RingHom.id _ :=
    RingHom.ext fun x => (conjAut D).left_inv x
  rw [hid, Ideal.map_id]

private lemma conjIdeal_span_nat {D : ℕ} [Fact (IsNegFundDisc D)] (m : ℕ) :
    conjIdeal (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) =
      Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} := by
  simp [conjIdeal, Ideal.map_span]

private lemma multiplicity_conjIdeal_span_nat {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hPc : (conjIdeal P).IsPrime) (hPc0 : conjIdeal P ≠ ⊥)
    {m : ℕ} (hm : 1 ≤ m) :
    multiplicity P (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) =
      multiplicity (conjIdeal P)
        (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) := by
  have hiff : ∀ k : ℕ,
      P ^ k ∣ Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} ↔
        (conjIdeal P) ^ k ∣ Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} := by
    intro k
    rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
    constructor
    · intro hle
      have hmap : conjIdeal (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) ≤
          conjIdeal (P ^ k) := Ideal.map_mono hle
      rw [conjIdeal_span_nat, conjIdeal, Ideal.map_pow] at hmap
      exact hmap
    · intro hle
      have hmap : conjIdeal (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) ≤
          conjIdeal ((conjIdeal P) ^ k) := Ideal.map_mono hle
      rw [conjIdeal_span_nat, conjIdeal, Ideal.map_pow] at hmap
      change Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} ≤
        (conjIdeal (conjIdeal P)) ^ k at hmap
      rwa [conjIdeal_involutive] at hmap
  have hm0 := span_nat_ne_bot (D := D) hm
  have hfP : FiniteMultiplicity P
      (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) :=
    finiteMultiplicity_of_isPrime hP hP0 hm0
  have hfPc : FiniteMultiplicity (conjIdeal P)
      (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) :=
    finiteMultiplicity_of_isPrime hPc hPc0 hm0
  exact le_antisymm
    (hfPc.le_multiplicity_of_pow_dvd ((hiff _).mp (pow_multiplicity_dvd _ _)))
    (hfP.le_multiplicity_of_pow_dvd ((hiff _).mpr (pow_multiplicity_dvd _ _)))

theorem primitive_ideal_cube_ratio_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha : IsPrimitiveIdeal a) (hb : IsPrimitiveIdeal b)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : Ideal.span {(m₂ : NumberField.RingOfIntegers (ImagQuadField D))} * a ^ 3 =
      Ideal.span {(m₁ : NumberField.RingOfIntegers (ImagQuadField D))} * b ^ 3) :
    a = b := by
  have hm10 : Ideal.span {(m₁ : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ :=
    span_nat_ne_bot hm₁
  have hm20 : Ideal.span {(m₂ : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ :=
    span_nat_ne_bot hm₂
  have ha3 : a ^ 3 ≠ ⊥ := pow_ne_zero 3 ha.1
  have hb3 : b ^ 3 ≠ ⊥ := pow_ne_zero 3 hb.1
  have hval : ∀ R : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      R.IsPrime → R ≠ ⊥ →
      multiplicity R (Ideal.span {(m₂ : NumberField.RingOfIntegers (ImagQuadField D))}) +
        3 * multiplicity R a =
      multiplicity R (Ideal.span {(m₁ : NumberField.RingOfIntegers (ImagQuadField D))}) +
        3 * multiplicity R b := by
    intro R hR hR0
    have heq := congrArg (multiplicity R) h
    rw [ideal_multiplicity_mul hR hR0 hm20 ha3, ideal_multiplicity_mul hR hR0 hm10 hb3,
      ideal_multiplicity_pow hR hR0 ha.1 3, ideal_multiplicity_pow hR hR0 hb.1 3] at heq
    exact heq
  have hmult : ∀ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      Q.IsPrime → Q ≠ ⊥ → multiplicity Q a = multiplicity Q b := by
    intro Q hQ hQ0
    obtain ⟨p, hp, hpQ⟩ := exists_prime_nat_mem hQ hQ0
    have hspQ : Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} ≤ Q :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpQ)
    have hp0 : Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ :=
      span_nat_ne_bot hp.one_le
    rcases (prime_splitting_imag_quad D p hp).1 with
      ⟨P, hPeq, hPprime, _, _, hPprim⟩ |
      ⟨P, hPeq, hPprime, _, _, _, _, hPprim⟩ |
      ⟨P, hPeq, hPprime, hPcprime, _, _, _, _, _, hPprim⟩
    · have hP0 : P ≠ ⊥ := hPeq ▸ hp0
      have hPQ : P ≤ Q := hPeq ▸ hspQ
      have hQP : Q = P := ((hPprime.isMaximal hP0).eq_of_le hQ.ne_top hPQ).symm
      rw [hQP, hPprim a ha, hPprim b hb]
    · have hP0 : P ≠ ⊥ := by
        intro h0
        apply hp0
        rw [hPeq, h0]
        simp
      have hP2Q : P ^ 2 ≤ Q := hPeq ▸ hspQ
      have hPQ : P ≤ Q := fun x hx => hQ.mem_of_pow_mem 2 (hP2Q (Ideal.pow_mem_pow hx 2))
      have hQP : Q = P := ((hPprime.isMaximal hP0).eq_of_le hQ.ne_top hPQ).symm
      have ha01 := hPprim a ha
      have hb01 := hPprim b hb
      obtain ⟨k₁, hk₁⟩ := even_multiplicity_span_nat_of_ramified hPprime hp hPeq m₁ hm₁
      obtain ⟨k₂, hk₂⟩ := even_multiplicity_span_nat_of_ramified hPprime hp hPeq m₂ hm₂
      have heq := hval P hPprime hP0
      rw [hQP]
      omega
    · have hP0 : P ≠ ⊥ := by
        intro h0
        apply hp0
        rw [hPeq, h0, ← Ideal.zero_eq_bot, zero_mul]
      have hPc0 : conjIdeal P ≠ ⊥ := by
        intro h0
        apply hp0
        rw [hPeq, h0, ← Ideal.zero_eq_bot, mul_zero]
      have hPPcQ : P * conjIdeal P ≤ Q := hPeq ▸ hspQ
      have hQeq : Q = P ∨ Q = conjIdeal P := by
        rcases hQ.mul_le.mp hPPcQ with hPQ | hPcQ
        · exact Or.inl ((hPprime.isMaximal hP0).eq_of_le hQ.ne_top hPQ).symm
        · exact Or.inr ((hPcprime.isMaximal hPc0).eq_of_le hQ.ne_top hPcQ).symm
      have hmina := hPprim a ha
      have hminb := hPprim b hb
      have heqP := hval P hPprime hP0
      have heqPc := hval (conjIdeal P) hPcprime hPc0
      have hm1c := multiplicity_conjIdeal_span_nat hPprime hP0 hPcprime hPc0 hm₁
      have hm2c := multiplicity_conjIdeal_span_nat hPprime hP0 hPcprime hPc0 hm₂
      rcases hQeq with rfl | rfl <;> omega
  have hab : a ∣ b :=
    ideal_dvd_of_forall_multiplicity_le ha.1 hb.1 (fun Q hQ hQ0 => (hmult Q hQ hQ0).le)
  have hba : b ∣ a :=
    ideal_dvd_of_forall_multiplicity_le hb.1 ha.1 (fun Q hQ hQ0 => (hmult Q hQ hQ0).ge)
  exact le_antisymm (Ideal.dvd_iff_le.mp hba) (Ideal.dvd_iff_le.mp hab)

end Cl3SecondMoment
end
