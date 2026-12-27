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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma quadInt_natCast_ne_zero (D : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (m : quadInt D) ≠ 0 := by
  intro h
  have h1 : algebraMap (quadInt D) (quadField D) (m : quadInt D) = 0 := by
    rw [h, map_zero]
  rw [map_natCast] at h1
  exact hm (Nat.cast_eq_zero.mp h1)

private lemma span_natCast_ne_bot (D : ℕ) {m : ℕ} (hm : m ≠ 0) :
    Ideal.span {(m : quadInt D)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact quadInt_natCast_ne_zero D hm

private lemma ne_bot_of_mul_ne_bot_left (D : ℕ) {I J : Ideal (quadInt D)} (h : I * J ≠ ⊥) :
    I ≠ ⊥ := by
  intro hI
  apply h
  change I * J = 0
  have hI0 : I = 0 := hI
  rw [hI0, zero_mul]

private lemma ne_bot_of_mul_ne_bot_right (D : ℕ) {I J : Ideal (quadInt D)} (h : I * J ≠ ⊥) :
    J ≠ ⊥ := by
  intro hJ
  apply h
  change I * J = 0
  have hJ0 : J = 0 := hJ
  rw [hJ0, mul_zero]

private lemma ne_bot_of_sq_eq_span_prime (D : ℕ) {p : ℕ} (hp : p.Prime) {P : Ideal (quadInt D)}
    (hpP : Ideal.span {(p : quadInt D)} = P ^ 2) : P ≠ ⊥ := by
  have hspan : P * P ≠ ⊥ := by
    rw [← sq, ← hpP]
    exact span_natCast_ne_bot D hp.ne_zero
  exact ne_bot_of_mul_ne_bot_left D hspan

private lemma maxOrderConj_involutive (D : ℕ) (x : quadInt D) :
    maxOrderConj D (maxOrderConj D x) = x :=
  (maxOrderConj D).left_inv x

private lemma map_conj_involutive (D : ℕ) (I : Ideal (quadInt D)) :
    Ideal.map (maxOrderConj D).toRingHom (Ideal.map (maxOrderConj D).toRingHom I) = I := by
  rw [Ideal.map_map]
  have hcomp : ((maxOrderConj D).toRingHom).comp ((maxOrderConj D).toRingHom) =
      RingHom.id (quadInt D) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingHom.id_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact maxOrderConj_involutive D x
  rw [hcomp, Ideal.map_id]

private lemma map_conj_eq_comap (D : ℕ) (I : Ideal (quadInt D)) :
    Ideal.map (maxOrderConj D).toRingHom I = Ideal.comap (maxOrderConj D).toRingHom I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [maxOrderConj_involutive]
    exact hx
  · intro x hx
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hx
    have hmem : (maxOrderConj D).toRingHom (maxOrderConj D x) ∈
        Ideal.map (maxOrderConj D).toRingHom I :=
      Ideal.mem_map_of_mem _ hx
    simpa [maxOrderConj_involutive] using hmem

private lemma map_conj_isPrime (D : ℕ) {P : Ideal (quadInt D)} (hP : P.IsPrime) :
    (Ideal.map (maxOrderConj D).toRingHom P).IsPrime := by
  rw [map_conj_eq_comap]
  exact hP.comap _

private lemma map_conj_eq_bot_iff (D : ℕ) (I : Ideal (quadInt D)) :
    Ideal.map (maxOrderConj D).toRingHom I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [← map_conj_involutive D I, h, Ideal.map_bot]
  · rintro rfl
    exact Ideal.map_bot

private lemma map_conj_pow (D : ℕ) (I : Ideal (quadInt D)) (n : ℕ) :
    Ideal.map (maxOrderConj D).toRingHom (I ^ n) =
      (Ideal.map (maxOrderConj D).toRingHom I) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.map_top]
  | succ n ih =>
    rw [pow_succ, Ideal.map_mul, ih, pow_succ]

private lemma map_conj_span_natCast (D m : ℕ) :
    Ideal.map (maxOrderConj D).toRingHom (Ideal.span {(m : quadInt D)}) =
      Ideal.span {(m : quadInt D)} := by
  rw [Ideal.map_span, Set.image_singleton]
  simp

private lemma ideal_unit_eq_one (D : ℕ) (u : (Ideal (quadInt D))ˣ) :
    (u : Ideal (quadInt D)) = 1 := by
  rw [Ideal.one_eq_top, eq_top_iff]
  have hmul : (u : Ideal (quadInt D)) * ↑u⁻¹ = ⊤ := by
    rw [← Ideal.one_eq_top]
    exact Units.mul_inv u
  rw [← hmul]
  exact Ideal.mul_le.mpr fun a ha _ _ => (u : Ideal (quadInt D)).mul_mem_right _ ha

private lemma ideal_eq_of_associated (D : ℕ) {I J : Ideal (quadInt D)} (h : Associated I J) :
    I = J := by
  rcases h with ⟨u, rfl⟩
  rw [ideal_unit_eq_one D u, mul_one]

private lemma ideal_normalize_eq (D : ℕ) (I : Ideal (quadInt D)) :
    normalize I = I :=
  (ideal_eq_of_associated D (associated_normalize I)).symm

private lemma ideal_multiplicity_one (D : ℕ) {P : Ideal (quadInt D)} (hP : _root_.Prime P) :
    multiplicity P 1 = 0 := by
  classical
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]

private lemma ideal_multiplicity_mul (D : ℕ) {P I J : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    multiplicity P (I * J) = multiplicity P I + multiplicity P J := by
  classical
  have hI0 : I ≠ 0 := hI
  have hJ0 : J ≠ 0 := hJ
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
    UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
    UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
    UniqueFactorizationMonoid.normalizedFactors_mul hI0 hJ0, Multiset.count_add]

private lemma ideal_multiplicity_pow (D : ℕ) {P I : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hI : I ≠ ⊥) (n : ℕ) :
    multiplicity P (I ^ n) = n * multiplicity P I := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ideal_multiplicity_one D hP]
  | succ n ih =>
    rw [pow_succ, ideal_multiplicity_mul D hP (pow_ne_zero n hI) hI, ih, add_one_mul]

private lemma ideal_multiplicity_self (D : ℕ) {P : Ideal (quadInt D)} (hP : _root_.Prime P) :
    multiplicity P P = 1 := by
  open Classical in
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible,
    Multiset.count_singleton_self]

private lemma ideal_multiplicity_eq_zero_of_ne (D : ℕ) {P Q : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hQ : _root_.Prime Q) (hne : P ≠ Q) :
    multiplicity P Q = 0 := by
  open Classical in
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hQ.irreducible,
    ideal_normalize_eq D P, ideal_normalize_eq D Q, Multiset.count_eq_zero_of_notMem]
  simpa using hne

private lemma ideal_dvd_iff_multiplicity_ne_zero (D : ℕ) {P I : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hI : I ≠ ⊥) :
    P ∣ I ↔ multiplicity P I ≠ 0 := by
  classical
  constructor
  · rintro ⟨K, rfl⟩
    have hK : K ≠ ⊥ := ne_bot_of_mul_ne_bot_right D hI
    rw [ideal_multiplicity_mul D hP hP.ne_zero hK, ideal_multiplicity_self D hP]
    omega
  · intro hne
    have hI0 : I ≠ 0 := hI
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
      ideal_normalize_eq D P, Multiset.count_ne_zero] at hne
    have hdvd : P ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod := Multiset.dvd_prod hne
    have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
      ideal_eq_of_associated D (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
    rwa [hprod] at hdvd

private lemma ideal_eq_of_forall_prime_multiplicity_eq (D : ℕ) {I J : Ideal (quadInt D)}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ P : Ideal (quadInt D), _root_.Prime P → multiplicity P I = multiplicity P J) :
    I = J := by
  classical
  have hI0 : I ≠ 0 := hI
  have hJ0 : J ≠ 0 := hJ
  have hM : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J := by
    ext P
    by_cases h1 : P ∈ UniqueFactorizationMonoid.normalizedFactors I
    · have hP : _root_.Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P h1
      have hmult := h P hP
      rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
        UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
        ideal_normalize_eq D P] at hmult
    · by_cases h2 : P ∈ UniqueFactorizationMonoid.normalizedFactors J
      · have hP : _root_.Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P h2
        have hmult := h P hP
        rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
          UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible,
          ideal_normalize_eq D P] at hmult
      · rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]
  have hprodI : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
    ideal_eq_of_associated D (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
  have hprodJ : (UniqueFactorizationMonoid.normalizedFactors J).prod = J :=
    ideal_eq_of_associated D (UniqueFactorizationMonoid.prod_normalizedFactors hJ0)
  rw [← hprodI, ← hprodJ, hM]

private lemma ideal_exists_pow_mul_not_dvd (D : ℕ) {P I : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hI : I ≠ ⊥) :
    ∃ K : Ideal (quadInt D), K ≠ ⊥ ∧ ¬ P ∣ K ∧ I = P ^ multiplicity P I * K := by
  suffices h : ∀ (n : ℕ) (J : Ideal (quadInt D)), J ≠ ⊥ → multiplicity P J = n →
      ∃ K : Ideal (quadInt D), K ≠ ⊥ ∧ ¬ P ∣ K ∧ J = P ^ n * K from
    h (multiplicity P I) I hI rfl
  intro n
  induction n with
  | zero =>
    intro J hJ hmult
    refine ⟨J, hJ, ?_, by rw [pow_zero, one_mul]⟩
    intro hdvd
    exact ((ideal_dvd_iff_multiplicity_ne_zero D hP hJ).mp hdvd) hmult
  | succ n ih =>
    intro J hJ hmult
    have hdvd : P ∣ J :=
      (ideal_dvd_iff_multiplicity_ne_zero D hP hJ).mpr (by omega)
    rcases hdvd with ⟨J', rfl⟩
    have hJ' : J' ≠ ⊥ := ne_bot_of_mul_ne_bot_right D hJ
    have hmult' : multiplicity P J' = n := by
      rw [ideal_multiplicity_mul D hP hP.ne_zero hJ', ideal_multiplicity_self D hP] at hmult
      omega
    rcases ih J' hJ' hmult' with ⟨K, hK_ne, hPK, rfl⟩
    exact ⟨K, hK_ne, hPK, by rw [pow_succ', mul_assoc]⟩

private lemma ideal_prime_map_conj (D : ℕ) {P : Ideal (quadInt D)} (hP : _root_.Prime P) :
    _root_.Prime (Ideal.map (maxOrderConj D).toRingHom P) := by
  have hP_ne : P ≠ ⊥ := hP.ne_zero
  have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP
  exact Ideal.prime_of_isPrime ((map_conj_eq_bot_iff D P).not.mpr hP_ne)
    (map_conj_isPrime D hP_isPrime)

private lemma ideal_multiplicity_map_conj (D : ℕ) {P I : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hI : I ≠ ⊥) :
    multiplicity (Ideal.map (maxOrderConj D).toRingHom P)
      (Ideal.map (maxOrderConj D).toRingHom I) = multiplicity P I := by
  rcases ideal_exists_pow_mul_not_dvd D hP hI with ⟨K, hK_ne, hPK, hI_eq⟩
  set k := multiplicity P I
  have hconjP : _root_.Prime (Ideal.map (maxOrderConj D).toRingHom P) :=
    ideal_prime_map_conj D hP
  have hconjK_ne : Ideal.map (maxOrderConj D).toRingHom K ≠ ⊥ :=
    (map_conj_eq_bot_iff D K).not.mpr hK_ne
  have hnot_dvd : ¬ Ideal.map (maxOrderConj D).toRingHom P ∣
      Ideal.map (maxOrderConj D).toRingHom K := by
    rintro ⟨L, hL⟩
    apply hPK
    refine ⟨Ideal.map (maxOrderConj D).toRingHom L, ?_⟩
    have := congrArg (Ideal.map (maxOrderConj D).toRingHom) hL
    rwa [Ideal.map_mul, map_conj_involutive, map_conj_involutive] at this
  have hmultK : multiplicity (Ideal.map (maxOrderConj D).toRingHom P)
      (Ideal.map (maxOrderConj D).toRingHom K) = 0 := by
    by_contra hne
    exact hnot_dvd ((ideal_dvd_iff_multiplicity_ne_zero D hconjP hconjK_ne).mpr hne)
  have hmap_eq : Ideal.map (maxOrderConj D).toRingHom I =
      (Ideal.map (maxOrderConj D).toRingHom P) ^ k *
        Ideal.map (maxOrderConj D).toRingHom K := by
    rw [hI_eq, Ideal.map_mul, map_conj_pow]
  rw [hmap_eq, ideal_multiplicity_mul D hconjP (pow_ne_zero k hconjP.ne_zero) hconjK_ne,
    ideal_multiplicity_pow D hconjP hconjP.ne_zero k,
    ideal_multiplicity_self D hconjP, mul_one, hmultK, add_zero]

private lemma ideal_multiplicity_conj_right (D : ℕ) {P I : Ideal (quadInt D)}
    (hP : _root_.Prime P) (hI : I ≠ ⊥) :
    multiplicity P (Ideal.map (maxOrderConj D).toRingHom I) =
      multiplicity (Ideal.map (maxOrderConj D).toRingHom P) I := by
  have h := ideal_multiplicity_map_conj D (ideal_prime_map_conj D hP) hI
  rwa [map_conj_involutive] at h

private lemma not_span_prime_dvd_of_primitive (D : ℕ) {I : Ideal (quadInt D)}
    (hI : IsPrimitiveMaxIdeal D I) {p : ℕ} (hp : p.Prime) :
    ¬ Ideal.span {(p : quadInt D)} ∣ I := by
  rintro ⟨K, rfl⟩
  refine hI p hp.one_lt ?_
  exact Ideal.mul_le.mpr fun a ha _ _ => (Ideal.span {(p : quadInt D)}).mul_mem_right _ ha

private lemma prim_multiplicity_inert (D : ℕ) {I : Ideal (quadInt D)}
    (hI : IsPrimitiveMaxIdeal D I) (hI_ne : I ≠ ⊥) {p : ℕ} (hp : p.Prime)
    (hp_prime : (Ideal.span {(p : quadInt D)}).IsPrime) :
    multiplicity (Ideal.span {(p : quadInt D)}) I = 0 := by
  have hP : _root_.Prime (Ideal.span {(p : quadInt D)}) :=
    Ideal.prime_of_isPrime (span_natCast_ne_bot D hp.ne_zero) hp_prime
  by_contra hne
  exact not_span_prime_dvd_of_primitive D hI hp
    ((ideal_dvd_iff_multiplicity_ne_zero D hP hI_ne).mpr hne)

private lemma prim_multiplicity_ramified_le_one (D : ℕ) {I : Ideal (quadInt D)}
    (hI : IsPrimitiveMaxIdeal D I) (hI_ne : I ≠ ⊥) {p : ℕ} (hp : p.Prime)
    {P : Ideal (quadInt D)} (hP_prime : P.IsPrime)
    (hpP : Ideal.span {(p : quadInt D)} = P ^ 2) :
    multiplicity P I ≤ 1 := by
  have hP_ne : P ≠ ⊥ := ne_bot_of_sq_eq_span_prime D hp hpP
  have hP : _root_.Prime P := Ideal.prime_of_isPrime hP_ne hP_prime
  by_contra hgt
  have hge : 2 ≤ multiplicity P I := by omega
  rcases ideal_exists_pow_mul_not_dvd D hP hI_ne with ⟨K, _, _, hI_eq⟩
  apply not_span_prime_dvd_of_primitive D hI hp
  refine ⟨P ^ (multiplicity P I - 2) * K, ?_⟩
  rw [hpP, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hge, ← hI_eq]

private lemma prim_multiplicity_split_eq_zero (D : ℕ) {I : Ideal (quadInt D)}
    (hI : IsPrimitiveMaxIdeal D I) (hI_ne : I ≠ ⊥) {p : ℕ} (hp : p.Prime)
    {P : Ideal (quadInt D)} (hP_prime : P.IsPrime)
    (hne : P ≠ Ideal.map (maxOrderConj D).toRingHom P)
    (hpP : Ideal.span {(p : quadInt D)} = P * Ideal.map (maxOrderConj D).toRingHom P) :
    multiplicity P I = 0 ∨ multiplicity (Ideal.map (maxOrderConj D).toRingHom P) I = 0 := by
  have hP_ne : P ≠ ⊥ :=
    ne_bot_of_mul_ne_bot_left D (hpP ▸ span_natCast_ne_bot D hp.ne_zero)
  have hP : _root_.Prime P := Ideal.prime_of_isPrime hP_ne hP_prime
  have hconjP : _root_.Prime (Ideal.map (maxOrderConj D).toRingHom P) :=
    ideal_prime_map_conj D hP
  by_cases h1 : multiplicity P I = 0
  · exact Or.inl h1
  · right
    by_contra h2
    rcases (ideal_dvd_iff_multiplicity_ne_zero D hP hI_ne).mpr h1 with ⟨L, hL⟩
    have hL_ne : L ≠ ⊥ := ne_bot_of_mul_ne_bot_right D (hL ▸ hI_ne)
    have hmultL : multiplicity (Ideal.map (maxOrderConj D).toRingHom P) L ≠ 0 := by
      rw [hL, ideal_multiplicity_mul D hconjP hP.ne_zero hL_ne,
        ideal_multiplicity_eq_zero_of_ne D hconjP hP hne.symm, zero_add] at h2
      exact h2
    rcases (ideal_dvd_iff_multiplicity_ne_zero D hconjP hL_ne).mpr hmultL with ⟨L', hL'⟩
    apply not_span_prime_dvd_of_primitive D hI hp
    refine ⟨L', ?_⟩
    rw [hpP, mul_assoc, ← hL', ← hL]

private lemma ramified_conj_eq_self (D : ℕ) {p : ℕ} (hp : p.Prime)
    {P : Ideal (quadInt D)} (hP_prime : P.IsPrime)
    (hpP : Ideal.span {(p : quadInt D)} = P ^ 2) :
    Ideal.map (maxOrderConj D).toRingHom P = P := by
  have hP_ne : P ≠ ⊥ := ne_bot_of_sq_eq_span_prime D hp hpP
  have hconj_ne : Ideal.map (maxOrderConj D).toRingHom P ≠ ⊥ :=
    (map_conj_eq_bot_iff D P).not.mpr hP_ne
  have hconj_prime : (Ideal.map (maxOrderConj D).toRingHom P).IsPrime :=
    map_conj_isPrime D hP_prime
  have hconj_max : (Ideal.map (maxOrderConj D).toRingHom P).IsMaximal :=
    hconj_prime.isMaximal hconj_ne
  have hsq : (Ideal.map (maxOrderConj D).toRingHom P) ^ 2 ≤ P := by
    have hmap := congrArg (Ideal.map (maxOrderConj D).toRingHom) hpP
    rw [map_conj_span_natCast, map_conj_pow, hpP] at hmap
    rw [← hmap, sq]
    exact Ideal.mul_le.mpr fun a ha _ _ => P.mul_mem_right _ ha
  have hle : Ideal.map (maxOrderConj D).toRingHom P ≤ P := by
    intro x hx
    have hx2 : x * x ∈ P := hsq (by rw [sq]; exact Ideal.mul_mem_mul hx hx)
    rcases hP_prime.mem_or_mem hx2 with h | h <;> exact h
  exact hconj_max.eq_of_le hP_prime.ne_top hle

private lemma nat_factor_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ∃ v r : ℕ, 0 < r ∧ ¬ p ∣ r ∧ m = p ^ v * r := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨m', rfl⟩
      have hm'_pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm
        · exact hpos
      have hm'_lt : m' < p * m' := lt_mul_of_one_lt_left hm'_pos hp.one_lt
      rcases ih m' hm'_lt hm'_pos with ⟨v, r, hr_pos, hr_ndvd, rfl⟩
      exact ⟨v + 1, r, hr_pos, hr_ndvd, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, m, hm, hdvd, by simp⟩

private lemma multiplicity_span_ramified_even (D : ℕ) {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    {P : Ideal (quadInt D)} (hP_prime : P.IsPrime)
    (hpP : Ideal.span {(p : quadInt D)} = P ^ 2) :
    ∃ v : ℕ, multiplicity P (Ideal.span {(m : quadInt D)}) = 2 * v := by
  have hP_ne : P ≠ ⊥ := ne_bot_of_sq_eq_span_prime D hp hpP
  have hP : _root_.Prime P := Ideal.prime_of_isPrime hP_ne hP_prime
  rcases nat_factor_prime_pow hp hm with ⟨v, r, hr_pos, hr_ndvd, rfl⟩
  have hspan_eq : Ideal.span {((p ^ v * r : ℕ) : quadInt D)} =
      (P ^ 2) ^ v * Ideal.span {(r : quadInt D)} := by
    rw [Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow, hpP]
  have hr_span_ne : Ideal.span {(r : quadInt D)} ≠ ⊥ := span_natCast_ne_bot D hr_pos.ne'
  have hmult_r : multiplicity P (Ideal.span {(r : quadInt D)}) = 0 := by
    by_contra hne
    rcases (ideal_dvd_iff_multiplicity_ne_zero D hP hr_span_ne).mpr hne with ⟨K, hK⟩
    have hr_mem : (r : quadInt D) ∈ P := by
      have hle : Ideal.span {(r : quadInt D)} ≤ P := by
        rw [hK]
        exact Ideal.mul_le.mpr fun a ha _ _ => P.mul_mem_right _ ha
      exact hle (Ideal.mem_span_singleton_self _)
    have hp_mem : (p : quadInt D) ∈ P := by
      have hle : Ideal.span {(p : quadInt D)} ≤ P := by
        rw [hpP, sq]
        exact Ideal.mul_le.mpr fun a ha _ _ => P.mul_mem_right _ ha
      exact hle (Ideal.mem_span_singleton_self _)
    have hgcd1 : Nat.gcd p r = 1 := hp.coprime_iff_not_dvd.mpr hr_ndvd
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p r + (r : ℤ) * Nat.gcdB p r := by
      have hgcd := Nat.gcd_eq_gcd_ab p r
      rwa [hgcd1, Nat.cast_one] at hgcd
    have h1_eq : (1 : quadInt D) =
        (p : quadInt D) * (Nat.gcdA p r : quadInt D) +
          (r : quadInt D) * (Nat.gcdB p r : quadInt D) := by
      have := congrArg (Int.cast : ℤ → quadInt D) hbez
      simpa using this
    have h1_mem : (1 : quadInt D) ∈ P := by
      rw [h1_eq]
      exact P.add_mem (P.mul_mem_right _ hp_mem) (P.mul_mem_right _ hr_mem)
    exact hP_prime.ne_top (P.eq_top_iff_one.mpr h1_mem)
  refine ⟨v, ?_⟩
  rw [hspan_eq, ← pow_mul, ideal_multiplicity_mul D hP (pow_ne_zero (2 * v) hP_ne) hr_span_ne,
    ideal_multiplicity_pow D hP hP_ne (2 * v), ideal_multiplicity_self D hP, mul_one,
    hmult_r, add_zero]

private lemma prime_ideal_trichotomy (D : ℕ) (hD : IsNegFundDisc D)
    {Q : Ideal (quadInt D)} (hQ : _root_.Prime Q) :
    ∃ p : ℕ, p.Prime ∧
      ((Q = Ideal.span {(p : quadInt D)} ∧
          (Ideal.span {(p : quadInt D)}).IsPrime ∧
          Ideal.map (maxOrderConj D).toRingHom Q = Q) ∨
       (Ideal.span {(p : quadInt D)} = Q ^ 2 ∧
          Ideal.map (maxOrderConj D).toRingHom Q = Q) ∨
       (Q ≠ Ideal.map (maxOrderConj D).toRingHom Q ∧
          Ideal.span {(p : quadInt D)} = Q * Ideal.map (maxOrderConj D).toRingHom Q)) := by
  have hQ_ne : Q ≠ ⊥ := hQ.ne_zero
  have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  have hSplit := quadInt_prime_splitting D hD
  rcases (hSplit.2.1 Q hQ_ne hQ_prime).exists with ⟨p, hp, hcomap⟩
  have hp_mem : (p : quadInt D) ∈ Q := by
    have hmemZ : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (quadInt D)) Q := by
      rw [hcomap]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap] at hmemZ
    simpa using hmemZ
  have hpQ : Ideal.span {(p : quadInt D)} ≤ Q := by
    intro y hy
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact Q.mul_mem_right k hp_mem
  refine ⟨p, hp, ?_⟩
  rcases (hSplit.1 p hp).1 with
    ⟨_, hp_prime, _, hconj_p⟩ |
    ⟨_, P, hP_prime, hpP, _, hconjP, _⟩ |
    ⟨_, P, hP_prime, hconjP_prime, hP_ne_conj, hpP, _, _⟩
  · have hmax := hp_prime.isMaximal (span_natCast_ne_bot D hp.ne_zero)
    have hQe : Ideal.span {(p : quadInt D)} = Q := hmax.eq_of_le hQ_prime.ne_top hpQ
    left
    refine ⟨hQe.symm, hp_prime, ?_⟩
    rw [← hQe, hconj_p]
  · have hP_ne : P ≠ ⊥ := ne_bot_of_sq_eq_span_prime D hp hpP
    have hPQ : P ≤ Q := by
      intro x hx
      have hx2 : x * x ∈ Q := hpQ (by rw [hpP, sq]; exact Ideal.mul_mem_mul hx hx)
      rcases hQ_prime.mem_or_mem hx2 with h | h <;> exact h
    have hPe : P = Q := (hP_prime.isMaximal hP_ne).eq_of_le hQ_prime.ne_top hPQ
    right
    left
    subst hPe
    exact ⟨hpP, hconjP⟩
  · have hP_ne : P ≠ ⊥ :=
      ne_bot_of_mul_ne_bot_left D (hpP ▸ span_natCast_ne_bot D hp.ne_zero)
    have hconjP_ne : Ideal.map (maxOrderConj D).toRingHom P ≠ ⊥ :=
      (map_conj_eq_bot_iff D P).not.mpr hP_ne
    right
    right
    by_cases hPQ : P ≤ Q
    · have hPe : P = Q := (hP_prime.isMaximal hP_ne).eq_of_le hQ_prime.ne_top hPQ
      subst hPe
      exact ⟨hP_ne_conj, hpP⟩
    · have hex : ∃ x ∈ P, x ∉ Q := by
        by_contra h
        apply hPQ
        intro x hx
        by_contra hxQ
        exact h ⟨x, hx, hxQ⟩
      rcases hex with ⟨x, hxP, hxQ⟩
      have hconjPQ : Ideal.map (maxOrderConj D).toRingHom P ≤ Q := by
        intro y hy
        have hxy : x * y ∈ Q := hpQ (by rw [hpP]; exact Ideal.mul_mem_mul hxP hy)
        rcases hQ_prime.mem_or_mem hxy with hx | hyQ
        · exact absurd hx hxQ
        · exact hyQ
      have hQe : Ideal.map (maxOrderConj D).toRingHom P = Q :=
        (hconjP_prime.isMaximal hconjP_ne).eq_of_le hQ_prime.ne_top hconjPQ
      rw [← hQe, map_conj_involutive]
      exact ⟨hP_ne_conj.symm, by rw [hpP, mul_comm]⟩

private lemma part2_valuations
    (D : ℕ)
    (a₁ b : Ideal (quadInt D))
    (ha₁ : IsPrimitiveMaxIdeal D a₁) (ha₁_ne : a₁ ≠ ⊥)
    (hb : IsPrimitiveMaxIdeal D b) (hb_ne : b ≠ ⊥)
    (hm : ∃ m : ℕ, 0 < m ∧
      a₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom b = Ideal.span {(m : quadInt D)}) :
    ∀ p : ℕ, p.Prime →
      ((Ideal.span {(p : quadInt D)}).IsPrime →
        multiplicity (Ideal.span {(p : quadInt D)}) b = 0) ∧
      (∀ P : Ideal (quadInt D), P.IsPrime →
        Ideal.span {(p : quadInt D)} = P ^ 2 →
        multiplicity P b = 0) ∧
      (∀ P : Ideal (quadInt D), P.IsPrime →
        P ≠ Ideal.map (maxOrderConj D).toRingHom P →
        Ideal.span {(p : quadInt D)} = P * Ideal.map (maxOrderConj D).toRingHom P →
        multiplicity P b = 2 * multiplicity P a₁ ∧
        multiplicity (Ideal.map (maxOrderConj D).toRingHom P) b =
          2 * multiplicity (Ideal.map (maxOrderConj D).toRingHom P) a₁) := by
  rcases hm with ⟨m, hm_pos, hm_eq⟩
  have hconjb_ne : Ideal.map (maxOrderConj D).toRingHom b ≠ ⊥ :=
    (map_conj_eq_bot_iff D b).not.mpr hb_ne
  have hspan_ne : Ideal.span {(m : quadInt D)} ≠ ⊥ := span_natCast_ne_bot D hm_pos.ne'
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · intro hp_prime
    exact prim_multiplicity_inert D hb hb_ne hp hp_prime
  · intro P hP_prime hpP
    have hP_ne : P ≠ ⊥ := ne_bot_of_sq_eq_span_prime D hp hpP
    have hP : _root_.Prime P := Ideal.prime_of_isPrime hP_ne hP_prime
    have hconjP : Ideal.map (maxOrderConj D).toRingHom P = P :=
      ramified_conj_eq_self D hp hP_prime hpP
    have hmult_eq := congrArg (multiplicity P) hm_eq
    rw [ideal_multiplicity_mul D hP (pow_ne_zero 2 ha₁_ne) hconjb_ne,
      ideal_multiplicity_pow D hP ha₁_ne 2,
      ideal_multiplicity_conj_right D hP hb_ne, hconjP] at hmult_eq
    rcases multiplicity_span_ramified_even D hp hm_pos hP_prime hpP with ⟨v, hv⟩
    rw [hv] at hmult_eq
    have hle : multiplicity P b ≤ 1 :=
      prim_multiplicity_ramified_le_one D hb hb_ne hp hP_prime hpP
    omega
  · intro P hP_prime hne hpP
    have hP_ne : P ≠ ⊥ :=
      ne_bot_of_mul_ne_bot_left D (hpP ▸ span_natCast_ne_bot D hp.ne_zero)
    have hP : _root_.Prime P := Ideal.prime_of_isPrime hP_ne hP_prime
    have hQ : _root_.Prime (Ideal.map (maxOrderConj D).toRingHom P) :=
      ideal_prime_map_conj D hP
    have hmult1 := congrArg (multiplicity P) hm_eq
    rw [ideal_multiplicity_mul D hP (pow_ne_zero 2 ha₁_ne) hconjb_ne,
      ideal_multiplicity_pow D hP ha₁_ne 2,
      ideal_multiplicity_conj_right D hP hb_ne] at hmult1
    have hmult2 := congrArg (multiplicity (Ideal.map (maxOrderConj D).toRingHom P)) hm_eq
    rw [ideal_multiplicity_mul D hQ (pow_ne_zero 2 ha₁_ne) hconjb_ne,
      ideal_multiplicity_pow D hQ ha₁_ne 2,
      ideal_multiplicity_map_conj D hP hb_ne] at hmult2
    have hrhs : multiplicity (Ideal.map (maxOrderConj D).toRingHom P)
        (Ideal.span {(m : quadInt D)}) = multiplicity P (Ideal.span {(m : quadInt D)}) := by
      have h := ideal_multiplicity_map_conj D hP hspan_ne
      rwa [map_conj_span_natCast] at h
    rw [hrhs] at hmult2
    have hprim_a₁ := prim_multiplicity_split_eq_zero D ha₁ ha₁_ne hp hP_prime hne hpP
    have hprim_b := prim_multiplicity_split_eq_zero D hb hb_ne hp hP_prime hne hpP
    omega

private lemma part2_unique
    (D : ℕ) (hD : IsNegFundDisc D)
    (a₁ a₂ a₂' : Ideal (quadInt D))
    (ha₁ : IsPrimitiveMaxIdeal D a₁) (ha₁_ne : a₁ ≠ ⊥)
    (ha₂ : IsPrimitiveMaxIdeal D a₂) (ha₂_ne : a₂ ≠ ⊥)
    (hm : ∃ m : ℕ, 0 < m ∧
      a₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom a₂ = Ideal.span {(m : quadInt D)})
    (ha₂' : IsPrimitiveMaxIdeal D a₂') (ha₂'_ne : a₂' ≠ ⊥)
    (hm' : ∃ m' : ℕ, 0 < m' ∧
      a₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom a₂' = Ideal.span {(m' : quadInt D)}) :
    a₂' = a₂ := by
  have hv := part2_valuations D a₁ a₂ ha₁ ha₁_ne ha₂ ha₂_ne hm
  have hv' := part2_valuations D a₁ a₂' ha₁ ha₁_ne ha₂' ha₂'_ne hm'
  apply ideal_eq_of_forall_prime_multiplicity_eq D ha₂'_ne ha₂_ne
  intro Q hQ
  have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
  rcases prime_ideal_trichotomy D hD hQ with ⟨p, hp, hcase⟩
  rcases hcase with ⟨rfl, hp_prime, _⟩ | ⟨hpQ, _⟩ | ⟨hne, hpQ⟩
  · rw [(hv' p hp).1 hp_prime, (hv p hp).1 hp_prime]
  · rw [(hv' p hp).2.1 Q hQ_prime hpQ, (hv p hp).2.1 Q hQ_prime hpQ]
  · rw [((hv' p hp).2.2 Q hQ_prime hne hpQ).1, ((hv p hp).2.2 Q hQ_prime hne hpQ).1]

theorem degenerate_pair_unique_partner
    (D : ℕ) (hD : IsNegFundDisc D)
    (a₁ a₂ : Ideal (quadInt D))
    (ha₁ : IsPrimitiveMaxIdeal D a₁) (ha₁_ne : a₁ ≠ ⊥)
    (ha₂ : IsPrimitiveMaxIdeal D a₂) (ha₂_ne : a₂ ≠ ⊥) :
    ((∃ m : ℕ, 0 < m ∧ a₁ * a₂ = Ideal.span {(m : quadInt D)}) →
      a₂ = Ideal.map (maxOrderConj D).toRingHom a₁) ∧
    ((∃ m : ℕ, 0 < m ∧
        a₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom a₂ = Ideal.span {(m : quadInt D)}) →
      (∀ a₂' : Ideal (quadInt D), IsPrimitiveMaxIdeal D a₂' → a₂' ≠ ⊥ →
        (∃ m' : ℕ, 0 < m' ∧
          a₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom a₂' = Ideal.span {(m' : quadInt D)}) →
        a₂' = a₂) ∧
      (∀ p : ℕ, p.Prime →
        ((Ideal.span {(p : quadInt D)}).IsPrime →
          multiplicity (Ideal.span {(p : quadInt D)}) a₂ = 0) ∧
        (∀ P : Ideal (quadInt D), P.IsPrime →
          Ideal.span {(p : quadInt D)} = P ^ 2 →
          multiplicity P a₂ = 0) ∧
        (∀ P : Ideal (quadInt D), P.IsPrime →
          P ≠ Ideal.map (maxOrderConj D).toRingHom P →
          Ideal.span {(p : quadInt D)} = P * Ideal.map (maxOrderConj D).toRingHom P →
          multiplicity P a₂ = 2 * multiplicity P a₁ ∧
          multiplicity (Ideal.map (maxOrderConj D).toRingHom P) a₂ =
            2 * multiplicity (Ideal.map (maxOrderConj D).toRingHom P) a₁))) ∧
    ((∃ m : ℕ, 0 < m ∧
        Ideal.map (maxOrderConj D).toRingHom a₁ * a₂ ^ 2 = Ideal.span {(m : quadInt D)}) →
      ∀ a₁' : Ideal (quadInt D), IsPrimitiveMaxIdeal D a₁' → a₁' ≠ ⊥ →
        (∃ m' : ℕ, 0 < m' ∧
          Ideal.map (maxOrderConj D).toRingHom a₁' * a₂ ^ 2 = Ideal.span {(m' : quadInt D)}) →
        a₁' = a₁) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm_pos, hm_eq⟩
    have hconja₁_ne : Ideal.map (maxOrderConj D).toRingHom a₁ ≠ ⊥ :=
      (map_conj_eq_bot_iff D a₁).not.mpr ha₁_ne
    have hspan_ne : Ideal.span {(m : quadInt D)} ≠ ⊥ := span_natCast_ne_bot D hm_pos.ne'
    apply ideal_eq_of_forall_prime_multiplicity_eq D ha₂_ne hconja₁_ne
    intro Q hQ
    rw [ideal_multiplicity_conj_right D hQ ha₁_ne]
    have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQ
    rcases prime_ideal_trichotomy D hD hQ with ⟨p, hp, hcase⟩
    rcases hcase with ⟨rfl, hp_prime, hconjQ⟩ | ⟨hpQ, hconjQ⟩ | ⟨hne, hpQ⟩
    · rw [hconjQ, prim_multiplicity_inert D ha₂ ha₂_ne hp hp_prime,
        prim_multiplicity_inert D ha₁ ha₁_ne hp hp_prime]
    · rw [hconjQ]
      have hmult := congrArg (multiplicity Q) hm_eq
      rw [ideal_multiplicity_mul D hQ ha₁_ne ha₂_ne] at hmult
      rcases multiplicity_span_ramified_even D hp hm_pos hQ_prime hpQ with ⟨v, hv⟩
      rw [hv] at hmult
      have hle1 := prim_multiplicity_ramified_le_one D ha₁ ha₁_ne hp hQ_prime hpQ
      have hle2 := prim_multiplicity_ramified_le_one D ha₂ ha₂_ne hp hQ_prime hpQ
      omega
    · have hconjQ : _root_.Prime (Ideal.map (maxOrderConj D).toRingHom Q) :=
        ideal_prime_map_conj D hQ
      have hmult1 := congrArg (multiplicity Q) hm_eq
      rw [ideal_multiplicity_mul D hQ ha₁_ne ha₂_ne] at hmult1
      have hmult2 := congrArg (multiplicity (Ideal.map (maxOrderConj D).toRingHom Q)) hm_eq
      rw [ideal_multiplicity_mul D hconjQ ha₁_ne ha₂_ne] at hmult2
      have hrhs : multiplicity (Ideal.map (maxOrderConj D).toRingHom Q)
          (Ideal.span {(m : quadInt D)}) = multiplicity Q (Ideal.span {(m : quadInt D)}) := by
        have h := ideal_multiplicity_map_conj D hQ hspan_ne
        rwa [map_conj_span_natCast] at h
      rw [hrhs] at hmult2
      have hprim1 := prim_multiplicity_split_eq_zero D ha₁ ha₁_ne hp hQ_prime hne hpQ
      have hprim2 := prim_multiplicity_split_eq_zero D ha₂ ha₂_ne hp hQ_prime hne hpQ
      omega
  · intro hm
    exact ⟨fun a₂' ha₂' ha₂'_ne hm' =>
        part2_unique D hD a₁ a₂ a₂' ha₁ ha₁_ne ha₂ ha₂_ne hm ha₂' ha₂'_ne hm',
      part2_valuations D a₁ a₂ ha₁ ha₁_ne ha₂ ha₂_ne hm⟩
  · intro hm a₁' ha₁' ha₁'_ne hm'
    rcases hm with ⟨m, hm_pos, hm_eq⟩
    rcases hm' with ⟨m', hm'_pos, hm'_eq⟩
    rw [mul_comm] at hm_eq hm'_eq
    exact part2_unique D hD a₂ a₁ a₁' ha₂ ha₂_ne ha₁ ha₁_ne ⟨m, hm_pos, hm_eq⟩
      ha₁' ha₁'_ne ⟨m', hm'_pos, hm'_eq⟩

end Cl3DhN2Lattice
end
