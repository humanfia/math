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
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_quot_prime_ring
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private theorem isNegDisc_of_isNegFundDisc {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) :
    IsNegDisc D₀ := by
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private theorem exists_mem_ne_zero_of_ne_bot {R : Type*} [Semiring R] {I : Ideal R}
    (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hI
  ext x
  simp only [Ideal.mem_bot]
  exact ⟨hall x, fun h => h ▸ I.zero_mem⟩

private theorem maxOrderConj_invol (D : ℕ) (x : quadInt D) :
    maxOrderConj D (maxOrderConj D x) = x := by
  apply IsFractionRing.injective (quadInt D) (quadField D)
  rw [algebraMap_maxOrderConj, algebraMap_maxOrderConj]
  exact Subtype.ext (by simp [quadFieldConj])

private theorem mem_conjIdeal_iff (D₀ : ℕ) (I : Ideal (quadInt D₀)) (x : quadInt D₀) :
    x ∈ Ideal.map (maxOrderConj D₀).toRingHom I ↔ maxOrderConj D₀ x ∈ I := by
  constructor
  · intro hx
    have h : Ideal.map (maxOrderConj D₀).toRingHom I ≤
        Ideal.comap (maxOrderConj D₀).toRingHom I := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      change maxOrderConj D₀ (maxOrderConj D₀ y) ∈ I
      rw [maxOrderConj_invol]
      exact hy
    exact h hx
  · intro hx
    have h := Ideal.mem_map_of_mem (maxOrderConj D₀).toRingHom hx
    change maxOrderConj D₀ (maxOrderConj D₀ x) ∈ Ideal.map (maxOrderConj D₀).toRingHom I at h
    rwa [maxOrderConj_invol] at h

private theorem conjIdeal_eq_comap (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    Ideal.map (maxOrderConj D₀).toRingHom I = Ideal.comap (maxOrderConj D₀).toRingHom I := by
  ext x
  exact mem_conjIdeal_iff D₀ I x

private theorem conjIdeal_invol (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map (maxOrderConj D₀).toRingHom I) = I := by
  ext x
  rw [mem_conjIdeal_iff, mem_conjIdeal_iff, maxOrderConj_invol]

private theorem conjIdeal_isPrime (D₀ : ℕ) {I : Ideal (quadInt D₀)} (hI : I.IsPrime) :
    (Ideal.map (maxOrderConj D₀).toRingHom I).IsPrime := by
  rw [conjIdeal_eq_comap]
  exact hI.comap (maxOrderConj D₀).toRingHom

private theorem conjIdeal_span_nat (D₀ n : ℕ) :
    Ideal.map (maxOrderConj D₀).toRingHom (Ideal.span {(n : quadInt D₀)}) =
      Ideal.span {(n : quadInt D₀)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem maxIdealNorm_conjIdeal (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom I) = maxIdealNorm D₀ I := by
  unfold maxIdealNorm
  have e : (quadInt D₀ ⧸ I) ≃+* (quadInt D₀ ⧸ Ideal.map (maxOrderConj D₀).toRingHom I) :=
    Ideal.quotientEquiv I (Ideal.map (maxOrderConj D₀).toRingHom I) (maxOrderConj D₀) rfl
  exact (Nat.card_congr e.toEquiv).symm

private theorem maxIdealNorm_eq_absNorm (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    maxIdealNorm D₀ I = Ideal.absNorm I := by
  unfold maxIdealNorm
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  rfl

private theorem maxIdealNorm_top (D₀ : ℕ) : maxIdealNorm D₀ ⊤ = 1 := by
  rw [maxIdealNorm_eq_absNorm]
  exact Ideal.absNorm_top

private theorem maxIdealNorm_mul (D₀ : ℕ) (I J : Ideal (quadInt D₀)) :
    maxIdealNorm D₀ (I * J) = maxIdealNorm D₀ I * maxIdealNorm D₀ J := by
  rw [maxIdealNorm_eq_absNorm, maxIdealNorm_eq_absNorm, maxIdealNorm_eq_absNorm, map_mul]

private theorem maxIdealNorm_pos_of_ne_bot (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀)
    {I : Ideal (quadInt D₀)} (hI : I ≠ ⊥) :
    0 < maxIdealNorm D₀ I := by
  obtain ⟨e, _⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
  let J : Ideal (quadOrder D₀) := Ideal.map e.symm.toRingHom I
  have hJ : J ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hxI, hx0⟩ := exists_mem_ne_zero_of_ne_bot hI
    have hxJ : e.symm x ∈ J := Ideal.mem_map_of_mem e.symm.toRingHom hxI
    rw [hbot, Ideal.mem_bot] at hxJ
    exact hx0 (e.symm.injective (by rwa [map_zero]))
  have hpos : 0 < idealNorm D₀ J :=
    ((quadOrder_norm_eq_index D₀ (isNegDisc_of_isNegFundDisc hD₀)).2.2.2 J hJ).2
  have eqv : (quadInt D₀ ⧸ I) ≃+* (quadOrder D₀ ⧸ J) :=
    Ideal.quotientEquiv I J e.symm rfl
  have hcard : maxIdealNorm D₀ I = idealNorm D₀ J :=
    Nat.card_congr eqv.toEquiv
  rwa [hcard]

private theorem span_prime_ne_bot (D₀ p : ℕ) (hp : p.Prime) :
    Ideal.span {(p : quadInt D₀)} ≠ ⊥ := by
  intro h
  have hp0 : (p : quadInt D₀) = 0 := Ideal.span_singleton_eq_bot.mp h
  have hq0 : (p : quadField D₀) = 0 := by
    have := congrArg (algebraMap (quadInt D₀) (quadField D₀)) hp0
    simpa using this
  exact hp.ne_zero (Nat.cast_eq_zero.mp hq0)

private theorem ideal_eq_of_le_of_norm_eq (D₀ : ℕ) {I J : Ideal (quadInt D₀)}
    (hle : I ≤ J) (hIpos : 0 < maxIdealNorm D₀ I)
    (hnorm : maxIdealNorm D₀ I = maxIdealNorm D₀ J) : I = J := by
  apply le_antisymm hle
  have hJpos : 0 < maxIdealNorm D₀ J := hnorm ▸ hIpos
  have hfinI : Finite (quadInt D₀ ⧸ I) := Nat.finite_of_card_ne_zero (Nat.ne_of_gt hIpos)
  have hfinJ : Finite (quadInt D₀ ⧸ J) := Nat.finite_of_card_ne_zero (Nat.ne_of_gt hJpos)
  let : Fintype (quadInt D₀ ⧸ I) := Fintype.ofFinite _
  let : Fintype (quadInt D₀ ⧸ J) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Ideal.Quotient.factor hle) :=
    Ideal.Quotient.factor_surjective hle
  have hcard : Fintype.card (quadInt D₀ ⧸ I) = Fintype.card (quadInt D₀ ⧸ J) := by
    simpa [maxIdealNorm, Nat.card_eq_fintype_card] using hnorm
  have hinj : Function.Injective (Ideal.Quotient.factor hle) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩).1
  intro x hx
  have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk I x) =
      Ideal.Quotient.factor hle 0 := by
    rw [map_zero, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)

private theorem prime_eq_of_pow_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P Q : Ideal R} (hP0 : P ≠ ⊥) (hPp : P.IsPrime) (hQp : Q.IsPrime) {n : ℕ}
    (hle : P ^ n ≤ Q) : P = Q := by
  have hPQ : P ≤ Q := fun x hx => hQp.mem_of_pow_mem n (hle (Ideal.pow_mem_pow hx n))
  exact (hPp.isMaximal hP0).eq_of_le hQp.ne_top hPQ

private theorem exists_prime_multiset_quadInt (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀)
    (I : Ideal (quadInt D₀)) (hI : I ≠ ⊥) :
    ∃ s : Multiset (Ideal (quadInt D₀)), (∀ Q ∈ s, Q ≠ ⊥ ∧ Q.IsPrime) ∧ s.prod = I := by
  suffices h : ∀ n : ℕ, ∀ I : Ideal (quadInt D₀), I ≠ ⊥ → maxIdealNorm D₀ I = n →
      ∃ s : Multiset (Ideal (quadInt D₀)), (∀ Q ∈ s, Q ≠ ⊥ ∧ Q.IsPrime) ∧ s.prod = I from
    h (maxIdealNorm D₀ I) I hI rfl
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro I hI hn
  by_cases htop : I = ⊤
  · refine ⟨0, by simp, ?_⟩
    rw [Multiset.prod_zero, Ideal.one_eq_top, htop]
  · obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I htop
    have hP0 : P ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hIP))
    have hPp : P.IsPrime := hPmax.isPrime
    obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIP
    have hJ0 : J ≠ ⊥ := fun h0 => hI (by rw [hIJ, h0, Ideal.mul_bot])
    have hPpos : 0 < maxIdealNorm D₀ P := maxIdealNorm_pos_of_ne_bot D₀ hD₀ hP0
    have hJpos : 0 < maxIdealNorm D₀ J := maxIdealNorm_pos_of_ne_bot D₀ hD₀ hJ0
    have hPfin : Finite (quadInt D₀ ⧸ P) := Nat.finite_of_card_ne_zero (Nat.ne_of_gt hPpos)
    let : Fintype (quadInt D₀ ⧸ P) := Fintype.ofFinite _
    have : Nontrivial (quadInt D₀ ⧸ P) :=
      ⟨⟨Ideal.Quotient.mk P 1, 0, fun h => by
        have h1 : (1 : quadInt D₀) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h
        exact hPmax.ne_top (top_le_iff.mp (fun z _ => mul_one z ▸ P.mul_mem_left z h1))⟩⟩
    have hP_gt1 : 1 < maxIdealNorm D₀ P := by
      unfold maxIdealNorm
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hmul_norm : n = maxIdealNorm D₀ P * maxIdealNorm D₀ J := by
      rw [← hn, hIJ, maxIdealNorm_mul]
    have hJlt : maxIdealNorm D₀ J < n := by nlinarith
    obtain ⟨t, ht_prime, ht_prod⟩ := ih (maxIdealNorm D₀ J) hJlt J hJ0 rfl
    refine ⟨P ::ₘ t, ?_, ?_⟩
    · intro Q hQ
      rcases Multiset.mem_cons.mp hQ with rfl | hQt
      · exact ⟨hP0, hPp⟩
      · exact ht_prime Q hQt
    · rw [Multiset.prod_cons, ht_prod, ← hIJ]

private theorem exists_mem_le_of_multiset_prod_le {R : Type*} [CommRing R]
    {P : Ideal R} (hPp : P.IsPrime) (t : Multiset (Ideal R)) (hle : t.prod ≤ P) :
    ∃ Q ∈ t, Q ≤ P := by
  induction t using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Ideal.one_eq_top] at hle
    exact absurd (top_le_iff.mp hle) hPp.ne_top
  | cons Q u ih =>
    rw [Multiset.prod_cons] at hle
    rcases hPp.mul_le.mp hle with hQ | hu
    · exact ⟨Q, Multiset.mem_cons_self Q u, hQ⟩
    · obtain ⟨Q', hQ'u, hQ'P⟩ := ih hu
      exact ⟨Q', Multiset.mem_cons_of_mem hQ'u, hQ'P⟩

private theorem multiplicity_eq_count_of_prime_multiset {R : Type*} [CommRing R]
    [IsDedekindDomain R] [DecidableEq (Ideal R)]
    {P I : Ideal R} (hP0 : P ≠ ⊥) (hPp : P.IsPrime)
    (s : Multiset (Ideal R)) (hs_prime : ∀ Q ∈ s, Q ≠ ⊥ ∧ Q.IsPrime) (hs_prod : s.prod = I) :
    multiplicity P I = s.count P := by
  set k := s.count P
  have hrep_le : Multiset.replicate k P ≤ s :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  set t := s - Multiset.replicate k P
  have hst : Multiset.replicate k P + t = s := add_tsub_cancel_of_le hrep_le
  have hP_not_mem : P ∉ t := by
    intro hmem
    have h1 : 1 ≤ t.count P := Multiset.one_le_count_iff_mem.mpr hmem
    have h2 : s.count P = k + t.count P := by
      rw [← hst, Multiset.count_add, Multiset.count_replicate_self]
    omega
  have hI_eq : I = P ^ k * t.prod := by
    rw [← hs_prod, ← hst, Multiset.prod_add, Multiset.prod_replicate]
  have hdvd : P ^ k ∣ I := ⟨t.prod, hI_eq⟩
  have hndvd : ¬ P ^ (k + 1) ∣ I := by
    intro h
    rw [hI_eq, pow_succ] at h
    have hPk0 : P ^ k ≠ 0 := pow_ne_zero k (by rwa [Ideal.zero_eq_bot])
    have hPt : P ∣ t.prod := (mul_dvd_mul_iff_left hPk0).mp h
    have hle_prod : t.prod ≤ P := Ideal.le_of_dvd hPt
    obtain ⟨Q, hQt, hQP_le⟩ := exists_mem_le_of_multiset_prod_le hPp t hle_prod
    have hQs : Q ∈ s := Multiset.mem_of_le tsub_le_self hQt
    have hQP : Q = P :=
      ((hs_prime Q hQs).2.isMaximal (hs_prime Q hQs).1).eq_of_le hPp.ne_top hQP_le
    exact hP_not_mem (hQP ▸ hQt)
  exact multiplicity_eq_of_dvd_of_not_dvd hdvd hndvd

private theorem padicValNat_multiset_prod {p : ℕ} [Fact p.Prime] (s : Multiset ℕ)
    (hs : ∀ x ∈ s, x ≠ 0) :
    padicValNat p s.prod = (s.map (padicValNat p)).sum := (by
  induction s using Multiset.induction_on with
  | empty => simp [Nat.padicValNat_def]
  | cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have htprod : t.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => ht 0 h0 rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← ih ht]
    simp only [Nat.padicValNat_def, Nat.multiplicity_mul ha htprod]
  )

private theorem multiset_sum_ite_eq {α : Type*} [DecidableEq α]
    (s : Multiset α) (a : α) (c : ℕ) :
    (s.map (fun x => if x = a then c else 0)).sum = c * s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
    by_cases h : x = a
    · subst h; simp; ring
    · have h' : a ≠ x := Ne.symm h
      simp [h, h']

private theorem multiset_sum_add {α : Type*} (s : Multiset α) (f g : α → ℕ) :
    (s.map (fun x => f x + g x)).sum = (s.map f).sum + (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ih]
    ring

theorem quadInt_prime_splitting (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) :
    (∀ p : ℕ, p.Prime →
      ((¬ p ∣ D₀ ∧
        (Ideal.span {(p : quadInt D₀)}).IsPrime ∧
        maxIdealNorm D₀ (Ideal.span {(p : quadInt D₀)}) = p ^ 2 ∧
        Ideal.map (maxOrderConj D₀).toRingHom (Ideal.span {(p : quadInt D₀)}) =
          Ideal.span {(p : quadInt D₀)}) ∨
       (p ∣ D₀ ∧
        ∃ P : Ideal (quadInt D₀),
          P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2 ∧
          maxIdealNorm D₀ P = p ∧
          Ideal.map (maxOrderConj D₀).toRingHom P = P ∧
          ∀ Q : Ideal (quadInt D₀), Q.IsPrime →
            Ideal.span {(p : quadInt D₀)} = Q ^ 2 → Q = P) ∨
       (¬ p ∣ D₀ ∧
        ∃ P : Ideal (quadInt D₀),
          P.IsPrime ∧
          (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime ∧
          P ≠ Ideal.map (maxOrderConj D₀).toRingHom P ∧
          Ideal.span {(p : quadInt D₀)} =
            P * Ideal.map (maxOrderConj D₀).toRingHom P ∧
          maxIdealNorm D₀ P = p ∧
          maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) = p)) ∧
      ¬ ((Ideal.span {(p : quadInt D₀)}).IsPrime ∧
        ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2) ∧
      ¬ ((Ideal.span {(p : quadInt D₀)}).IsPrime ∧
        ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          P ≠ Ideal.map (maxOrderConj D₀).toRingHom P ∧
          Ideal.span {(p : quadInt D₀)} =
            P * Ideal.map (maxOrderConj D₀).toRingHom P) ∧
      ¬ ((∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2) ∧
        (∃ Q : Ideal (quadInt D₀), Q.IsPrime ∧
          Q ≠ Ideal.map (maxOrderConj D₀).toRingHom Q ∧
          Ideal.span {(p : quadInt D₀)} =
            Q * Ideal.map (maxOrderConj D₀).toRingHom Q)) ∧
      (p ∣ D₀ ↔
        ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2)) ∧
    ((∀ P : Ideal (quadInt D₀), P ≠ ⊥ → P.IsPrime →
      ∃! p : ℕ, p.Prime ∧
        Ideal.comap (algebraMap ℤ (quadInt D₀)) P = Ideal.span {(p : ℤ)}) ∧
     (maxIdealNorm D₀ ⊤ = 1 ∧
      ∀ I J : Ideal (quadInt D₀), I ≠ ⊥ → J ≠ ⊥ →
        maxIdealNorm D₀ (I * J) = maxIdealNorm D₀ I * maxIdealNorm D₀ J) ∧
     (∀ I : Ideal (quadInt D₀), I ≠ ⊥ →
      I * Ideal.map (maxOrderConj D₀).toRingHom I =
        Ideal.span {(maxIdealNorm D₀ I : quadInt D₀)}) ∧
     (∀ ξ : quadInt D₀, ξ ≠ 0 →
      ∀ p : ℕ, p.Prime →
        ((Ideal.span {(p : quadInt D₀)}).IsPrime →
          padicValInt p (Algebra.norm ℤ ξ) =
            2 * multiplicity (Ideal.span {(p : quadInt D₀)}) (Ideal.span {ξ})) ∧
        (∀ P : Ideal (quadInt D₀), P.IsPrime →
          Ideal.span {(p : quadInt D₀)} = P ^ 2 →
          padicValInt p (Algebra.norm ℤ ξ) =
            multiplicity P (Ideal.span {ξ})) ∧
        (∀ P : Ideal (quadInt D₀), P.IsPrime →
          P ≠ Ideal.map (maxOrderConj D₀).toRingHom P →
          Ideal.span {(p : quadInt D₀)} =
            P * Ideal.map (maxOrderConj D₀).toRingHom P →
          padicValInt p (Algebra.norm ℤ ξ) =
            multiplicity P (Ideal.span {ξ}) +
              multiplicity (Ideal.map (maxOrderConj D₀).toRingHom P) (Ideal.span {ξ})))) := (by
  have hpart1 : ∀ p : ℕ, p.Prime →
      ((¬ p ∣ D₀ ∧
        (Ideal.span {(p : quadInt D₀)}).IsPrime ∧
        maxIdealNorm D₀ (Ideal.span {(p : quadInt D₀)}) = p ^ 2 ∧
        Ideal.map (maxOrderConj D₀).toRingHom (Ideal.span {(p : quadInt D₀)}) =
          Ideal.span {(p : quadInt D₀)}) ∨
       (p ∣ D₀ ∧
        ∃ P : Ideal (quadInt D₀),
          P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2 ∧
          maxIdealNorm D₀ P = p ∧
          Ideal.map (maxOrderConj D₀).toRingHom P = P ∧
          ∀ Q : Ideal (quadInt D₀), Q.IsPrime →
            Ideal.span {(p : quadInt D₀)} = Q ^ 2 → Q = P) ∨
       (¬ p ∣ D₀ ∧
        ∃ P : Ideal (quadInt D₀),
          P.IsPrime ∧
          (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime ∧
          P ≠ Ideal.map (maxOrderConj D₀).toRingHom P ∧
          Ideal.span {(p : quadInt D₀)} =
            P * Ideal.map (maxOrderConj D₀).toRingHom P ∧
          maxIdealNorm D₀ P = p ∧
          maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) = p)) ∧
      ¬ ((Ideal.span {(p : quadInt D₀)}).IsPrime ∧
        ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2) ∧
      ¬ ((Ideal.span {(p : quadInt D₀)}).IsPrime ∧
        ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          P ≠ Ideal.map (maxOrderConj D₀).toRingHom P ∧
          Ideal.span {(p : quadInt D₀)} =
            P * Ideal.map (maxOrderConj D₀).toRingHom P) ∧
      ¬ ((∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2) ∧
        (∃ Q : Ideal (quadInt D₀), Q.IsPrime ∧
          Q ≠ Ideal.map (maxOrderConj D₀).toRingHom Q ∧
          Ideal.span {(p : quadInt D₀)} =
            Q * Ideal.map (maxOrderConj D₀).toRingHom Q)) ∧
      (p ∣ D₀ ↔
        ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          Ideal.span {(p : quadInt D₀)} = P ^ 2) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    set pO : Ideal (quadInt D₀) := Ideal.span {(p : quadInt D₀)}
    have hpO_ne_bot : pO ≠ ⊥ := span_prime_ne_bot D₀ p hp
    obtain ⟨ψ, hfin, hcard, hram_iff, hcases⟩ :=
      quadInt_quot_prime_trichotomy D₀ p hD₀ hp
    have hpO_norm : maxIdealNorm D₀ pO = p ^ 2 := hcard
    have htri : (¬ p ∣ D₀ ∧ pO.IsPrime ∧ maxIdealNorm D₀ pO = p ^ 2 ∧
          Ideal.map (maxOrderConj D₀).toRingHom pO = pO) ∨
        (p ∣ D₀ ∧ ∃ P : Ideal (quadInt D₀), P.IsPrime ∧ pO = P ^ 2 ∧
          maxIdealNorm D₀ P = p ∧
          Ideal.map (maxOrderConj D₀).toRingHom P = P ∧
          ∀ Q : Ideal (quadInt D₀), Q.IsPrime → pO = Q ^ 2 → Q = P) ∨
        (¬ p ∣ D₀ ∧ ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
          (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime ∧
          P ≠ Ideal.map (maxOrderConj D₀).toRingHom P ∧
          pO = P * Ideal.map (maxOrderConj D₀).toRingHom P ∧
          maxIdealNorm D₀ P = p ∧
          maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) = p) := by
      rcases hcases with ⟨⟨e⟩, _, _, hpD, _⟩ | ⟨_, hfld, _, hndvd, _, _⟩ |
          ⟨_, _, _, hndvd, r₁, r₂, φ, _, _, _, _, hconj⟩
      · right; left
        refine ⟨hpD, ?_⟩
        let ev0 : (Polynomial (ZMod p) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}) →+* ZMod p :=
          Ideal.Quotient.lift
            (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})
            (Polynomial.evalRingHom 0) (by
              intro g hg
              obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
              simp)
        let f : quadInt D₀ →+* ZMod p :=
          ev0.comp (e.toRingHom.comp (Ideal.Quotient.mk pO))
        have hev0_surj : Function.Surjective ev0 := by
          intro c
          refine ⟨Ideal.Quotient.mk _ (Polynomial.C c), ?_⟩
          simp [ev0]
        have hf_surj : Function.Surjective f :=
          hev0_surj.comp (e.surjective.comp Ideal.Quotient.mk_surjective)
        let P : Ideal (quadInt D₀) := RingHom.ker f
        have hP_max : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf_surj
        have hP_prime : P.IsPrime := hP_max.isPrime
        have hP_norm : maxIdealNorm D₀ P = p := by
          unfold maxIdealNorm
          rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf_surj).toEquiv,
            Nat.card_zmod p]
        have hP2_le : P ^ 2 ≤ pO := by
          rw [sq, Ideal.mul_le]
          intro x hx y hy
          obtain ⟨g₁, hg₁⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk pO x))
          obtain ⟨g₂, hg₂⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk pO y))
          have h1 : g₁.eval 0 = 0 := by
            have hx0 : f x = 0 := RingHom.mem_ker.mp hx
            have : ev0 (Ideal.Quotient.mk _ g₁) = 0 := by
              rw [hg₁]; exact hx0
            simpa [ev0] using this
          have h2 : g₂.eval 0 = 0 := by
            have hy0 : f y = 0 := RingHom.mem_ker.mp hy
            have : ev0 (Ideal.Quotient.mk _ g₂) = 0 := by
              rw [hg₂]; exact hy0
            simpa [ev0] using this
          have hdvd1 : Polynomial.X ∣ g₁ :=
            Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h1)
          have hdvd2 : Polynomial.X ∣ g₂ :=
            Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h2)
          obtain ⟨q₁, hq₁⟩ := hdvd1
          obtain ⟨q₂, hq₂⟩ := hdvd2
          have hmul0 : e (Ideal.Quotient.mk pO (x * y)) = 0 := by
            rw [map_mul, map_mul, ← hg₁, ← hg₂, ← map_mul, hq₁, hq₂]
            have hmem : Polynomial.X * q₁ * (Polynomial.X * q₂) ∈
                Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2} := by
              rw [Ideal.mem_span_singleton]
              exact ⟨q₁ * q₂, by ring⟩
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          have hmk0 : Ideal.Quotient.mk pO (x * y) = 0 := e.injective (by rwa [map_zero])
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        have hP2_norm : maxIdealNorm D₀ (P ^ 2) = p ^ 2 := by
          rw [sq, maxIdealNorm_mul, hP_norm, sq]
        have hpO_eq : pO = P ^ 2 := by
          symm
          exact ideal_eq_of_le_of_norm_eq D₀ hP2_le
            (by rw [hP2_norm]; exact pow_pos hp.pos 2)
            (by rw [hP2_norm, hpO_norm])
        have hP_ne_bot : P ≠ ⊥ := by
          intro h0
          apply hpO_ne_bot
          rw [hpO_eq, h0, sq, Ideal.mul_bot]
        have huniq : ∀ Q : Ideal (quadInt D₀), Q.IsPrime → pO = Q ^ 2 → Q = P := by
          intro Q hQp hQeq
          symm
          exact prime_eq_of_pow_le hP_ne_bot hP_prime hQp
            (by rw [← hpO_eq, hQeq]; exact Ideal.pow_le_self (by norm_num))
        have hP_conj : Ideal.map (maxOrderConj D₀).toRingHom P = P := by
          apply huniq _ (conjIdeal_isPrime D₀ hP_prime)
          rw [← Ideal.map_pow, ← hpO_eq, conjIdeal_span_nat]
        exact ⟨P, hP_prime, hpO_eq, hP_norm, hP_conj, huniq⟩
      · left
        refine ⟨hndvd, ?_, hpO_norm, conjIdeal_span_nat D₀ p⟩
        exact ((Ideal.Quotient.maximal_ideal_iff_isField_quotient pO).mpr hfld).isPrime
      · right; right
        refine ⟨hndvd, ?_⟩
        let f₁ : quadInt D₀ →+* ZMod p :=
          (RingHom.fst (ZMod p) (ZMod p)).comp (φ.toRingHom.comp (Ideal.Quotient.mk pO))
        let f₂ : quadInt D₀ →+* ZMod p :=
          (RingHom.snd (ZMod p) (ZMod p)).comp (φ.toRingHom.comp (Ideal.Quotient.mk pO))
        have hf₁_surj : Function.Surjective f₁ :=
          Prod.fst_surjective.comp (φ.surjective.comp Ideal.Quotient.mk_surjective)
        let P : Ideal (quadInt D₀) := RingHom.ker f₁
        let P' : Ideal (quadInt D₀) := RingHom.ker f₂
        have hP_prime : P.IsPrime := (RingHom.ker_isMaximal_of_surjective f₁ hf₁_surj).isPrime
        have hP_norm : maxIdealNorm D₀ P = p := by
          unfold maxIdealNorm
          rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf₁_surj).toEquiv,
            Nat.card_zmod p]
        have hconj_eq : Ideal.map (maxOrderConj D₀).toRingHom P = P' := by
          ext x
          rw [mem_conjIdeal_iff]
          change (φ (Ideal.Quotient.mk pO (maxOrderConj D₀ x))).1 = 0 ↔
            (φ (Ideal.Quotient.mk pO x)).2 = 0
          rw [hconj x]
          rfl
        have hP'_prime : (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime :=
          conjIdeal_isPrime D₀ hP_prime
        have hP'_norm : maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) = p := by
          rw [maxIdealNorm_conjIdeal, hP_norm]
        have hne : P ≠ Ideal.map (maxOrderConj D₀).toRingHom P := by
          rw [hconj_eq]
          intro heq
          obtain ⟨y, hy⟩ := φ.surjective (0, (1 : ZMod p))
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hxP : x ∈ P := by
            change (φ (Ideal.Quotient.mk pO x)).1 = 0
            rw [hy]
          have hxP' : x ∈ P' := heq ▸ hxP
          have h10 : (1 : ZMod p) = 0 := by
            have : (φ (Ideal.Quotient.mk pO x)).2 = 0 := hxP'
            rwa [hy] at this
          exact one_ne_zero h10
        have hmul_le : P * Ideal.map (maxOrderConj D₀).toRingHom P ≤ pO := by
          rw [hconj_eq, Ideal.mul_le]
          intro x hx y hy
          have hx1 : (φ (Ideal.Quotient.mk pO x)).1 = 0 := hx
          have hy2 : (φ (Ideal.Quotient.mk pO y)).2 = 0 := hy
          have hφ0 : φ (Ideal.Quotient.mk pO (x * y)) = 0 := by
            rw [map_mul, map_mul]
            ext
            · simp [hx1]
            · simp [hy2]
          exact Ideal.Quotient.eq_zero_iff_mem.mp (φ.injective (by rwa [map_zero]))
        have hmul_norm :
            maxIdealNorm D₀ (P * Ideal.map (maxOrderConj D₀).toRingHom P) = p ^ 2 := by
          rw [maxIdealNorm_mul, hP_norm, hP'_norm, sq]
        have hpO_eq : pO = P * Ideal.map (maxOrderConj D₀).toRingHom P := by
          symm
          exact ideal_eq_of_le_of_norm_eq D₀ hmul_le
            (by rw [hmul_norm]; exact pow_pos hp.pos 2)
            (by rw [hmul_norm, hpO_norm])
        exact ⟨P, hP_prime, hP'_prime, hne, hpO_eq, hP_norm, hP'_norm⟩
    have hexcl1 : ¬ (pO.IsPrime ∧ ∃ P : Ideal (quadInt D₀), P.IsPrime ∧ pO = P ^ 2) := by
      rintro ⟨hpOp, P, hPp, hpO_eq⟩
      have hP0 : P ≠ ⊥ := fun h0 => hpO_ne_bot (by rw [hpO_eq, h0, sq, Ideal.mul_bot])
      have hPeq : P = pO := prime_eq_of_pow_le hP0 hPp hpOp (le_of_eq hpO_eq.symm)
      have hnorm : p ^ 2 = p ^ 2 * p ^ 2 := by
        calc p ^ 2 = maxIdealNorm D₀ pO := hpO_norm.symm
          _ = maxIdealNorm D₀ (P ^ 2) := by rw [hpO_eq]
          _ = maxIdealNorm D₀ P * maxIdealNorm D₀ P := by rw [sq, maxIdealNorm_mul]
          _ = p ^ 2 * p ^ 2 := by rw [hPeq, hpO_norm]
      have h1 : 1 = p ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [mul_one]; exact hnorm)
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hexcl2 : ¬ (pO.IsPrime ∧ ∃ P : Ideal (quadInt D₀), P.IsPrime ∧
        P ≠ Ideal.map (maxOrderConj D₀).toRingHom P ∧
        pO = P * Ideal.map (maxOrderConj D₀).toRingHom P) := by
      rintro ⟨hpOp, P, hPp, _, hpO_eq⟩
      have hP0 : P ≠ ⊥ := fun h0 => hpO_ne_bot (by rw [hpO_eq, h0, Ideal.bot_mul])
      have hP'0 : Ideal.map (maxOrderConj D₀).toRingHom P ≠ ⊥ :=
        fun h0 => hpO_ne_bot (by rw [hpO_eq, h0, Ideal.mul_bot])
      have hP'p : (Ideal.map (maxOrderConj D₀).toRingHom P).IsPrime :=
        conjIdeal_isPrime D₀ hPp
      have hnorm_sq : p ^ 2 = maxIdealNorm D₀ P * maxIdealNorm D₀ P := by
        calc p ^ 2 = maxIdealNorm D₀ pO := hpO_norm.symm
          _ = maxIdealNorm D₀ P * maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom P) := by
              rw [hpO_eq, maxIdealNorm_mul]
          _ = maxIdealNorm D₀ P * maxIdealNorm D₀ P := by rw [maxIdealNorm_conjIdeal]
      have hle : P * Ideal.map (maxOrderConj D₀).toRingHom P ≤ pO := le_of_eq hpO_eq.symm
      rcases hpOp.mul_le.mp hle with h | h
      · have hPeq : P = pO := (hPp.isMaximal hP0).eq_of_le hpOp.ne_top h
        rw [hPeq, hpO_norm] at hnorm_sq
        have h1 : 1 = p ^ 2 :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [mul_one]; exact hnorm_sq)
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      · have hP'eq : Ideal.map (maxOrderConj D₀).toRingHom P = pO :=
          (hP'p.isMaximal hP'0).eq_of_le hpOp.ne_top h
        have hPnorm : maxIdealNorm D₀ P = p ^ 2 := by
          rw [← maxIdealNorm_conjIdeal D₀ P, hP'eq, hpO_norm]
        rw [hPnorm] at hnorm_sq
        have h1 : 1 = p ^ 2 :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [mul_one]; exact hnorm_sq)
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
    have hexcl3 : ¬ ((∃ P : Ideal (quadInt D₀), P.IsPrime ∧ pO = P ^ 2) ∧
        (∃ Q : Ideal (quadInt D₀), Q.IsPrime ∧
          Q ≠ Ideal.map (maxOrderConj D₀).toRingHom Q ∧
          pO = Q * Ideal.map (maxOrderConj D₀).toRingHom Q)) := by
      rintro ⟨⟨P, hPp, hPeq⟩, ⟨Q, hQp, hQne, hQeq⟩⟩
      have hP0 : P ≠ ⊥ := fun h0 => hpO_ne_bot (by rw [hPeq, h0, sq, Ideal.mul_bot])
      have hPQ : P = Q := prime_eq_of_pow_le hP0 hPp hQp
        (by rw [← hPeq, hQeq]; exact Ideal.mul_le_left)
      have hPQ' : P = Ideal.map (maxOrderConj D₀).toRingHom Q :=
        prime_eq_of_pow_le hP0 hPp (conjIdeal_isPrime D₀ hQp)
          (by rw [← hPeq, hQeq]; exact Ideal.mul_le_right)
      exact hQne (hPQ.symm.trans hPQ')
    have hram : p ∣ D₀ ↔ ∃ P : Ideal (quadInt D₀), P.IsPrime ∧ pO = P ^ 2 := by
      constructor
      · intro hpD
        rcases htri with ⟨hndvd, _⟩ | ⟨_, P, hPp, hpO_eq, _⟩ | ⟨hndvd, _⟩
        · exact absurd hpD hndvd
        · exact ⟨P, hPp, hpO_eq⟩
        · exact absurd hpD hndvd
      · intro hex
        rcases htri with ⟨_, hpOp, _⟩ | ⟨hpD, _⟩ | ⟨_, Q, hQp, _, hQne, hQeq, _⟩
        · exact absurd ⟨hpOp, hex⟩ hexcl1
        · exact hpD
        · exact absurd ⟨hex, ⟨Q, hQp, hQne, hQeq⟩⟩ hexcl3
    exact ⟨htri, hexcl1, hexcl2, hexcl3, hram⟩
  have hpart2a : ∀ P : Ideal (quadInt D₀), P ≠ ⊥ → P.IsPrime →
      ∃! p : ℕ, p.Prime ∧
        Ideal.comap (algebraMap ℤ (quadInt D₀)) P = Ideal.span {(p : ℤ)} := by
    intro P hP0 hPp
    let I : Ideal ℤ := Ideal.comap (algebraMap ℤ (quadInt D₀)) P
    have hIp : I.IsPrime := hPp.comap (algebraMap ℤ (quadInt D₀))
    have hI0 : I ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hxP, hx0⟩ := exists_mem_ne_zero_of_ne_bot hP0
      obtain ⟨e, he⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
      let y : quadOrder D₀ := e.symm x
      have hy0 : y ≠ 0 := fun h => hx0 (e.symm.injective (by rwa [map_zero]))
      obtain ⟨hnpos, ⟨a, b, hy_eq, hn_eq⟩, _⟩ :=
        (quadOrder_norm_eq_index D₀ (isNegDisc_of_isNegFundDisc hD₀)).2.1 y hy0
      set n : ℕ := idealNorm D₀ (Ideal.span {y})
      have hmul_eq : x * maxOrderConj D₀ x = (n : quadInt D₀) := by
        apply IsFractionRing.injective (quadInt D₀) (quadField D₀)
        apply Subtype.ext
        have hx_eq : ((algebraMap (quadInt D₀) (quadField D₀) x : quadField D₀) : ℂ) = (y : ℂ) := by
          simpa [y] using he y
        have hconj_eq : ((algebraMap (quadInt D₀) (quadField D₀) (maxOrderConj D₀ x) :
            quadField D₀) : ℂ) = starRingEnd ℂ (y : ℂ) := by
          rw [algebraMap_maxOrderConj]
          change starRingEnd ℂ ((algebraMap (quadInt D₀) (quadField D₀) x : quadField D₀) : ℂ) = _
          rw [hx_eq]
        rw [map_mul, map_natCast]
        have hcoe_nat : ((n : quadField D₀) : ℂ) = (n : ℂ) := by simp
        rw [hcoe_nat]
        change ((algebraMap (quadInt D₀) (quadField D₀) x : quadField D₀) : ℂ) *
            ((algebraMap (quadInt D₀) (quadField D₀) (maxOrderConj D₀ x) : quadField D₀) : ℂ) =
          (n : ℂ)
        rw [hx_eq, hconj_eq, hy_eq]
        have hstar : starRingEnd ℂ (((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) =
            ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2 := by
          have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
          simp [h2]
          ring
        rw [hstar]
        have h4 : (4 : ℂ) * (n : ℂ) = (a : ℂ) ^ 2 + (D₀ : ℂ) * (b : ℂ) ^ 2 := by
          exact_mod_cast hn_eq
        have hsqrt : (Real.sqrt D₀ : ℂ) ^ 2 = (D₀ : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D₀), Complex.ofReal_natCast]
        calc (((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2) *
                (((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D₀ : ℂ))) / 2)
            = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 * (Real.sqrt D₀ : ℂ) ^ 2) / 4 := by ring
          _ = ((a : ℂ) ^ 2 + (D₀ : ℂ) * (b : ℂ) ^ 2) / 4 := by rw [Complex.I_sq, hsqrt]; ring
          _ = (n : ℂ) := by rw [← h4]; ring
      have hmemP : (n : quadInt D₀) ∈ P := hmul_eq ▸ P.mul_mem_right (maxOrderConj D₀ x) hxP
      have hmemI : (n : ℤ) ∈ I := by
        change algebraMap ℤ (quadInt D₀) (n : ℤ) ∈ P
        simpa using hmemP
      rw [hbot, Ideal.mem_bot] at hmemI
      exact (Nat.ne_of_gt hnpos) (Int.ofNat_eq_zero.mp hmemI)
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
    let p : ℕ := a.natAbs
    have hI_eq : I = Ideal.span {(p : ℤ)} := by
      rw [ha]
      exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs a)
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hI0
      rw [hI_eq, hp0, Nat.cast_zero, Ideal.span_singleton_zero]
    have hp_int_prime : Prime (p : ℤ) := by
      rw [← Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr hp_ne), ← hI_eq]
      exact hIp
    have hp_prime : p.Prime := by
      have h : (p : ℤ).natAbs.Prime := Int.prime_iff_natAbs_prime.mp (hp_int_prime : Prime (p : ℤ))
      simpa using h
    refine ⟨p, ⟨hp_prime, hI_eq⟩, ?_⟩
    rintro q ⟨hq_prime, hq_eq⟩
    have hassoc : Associated (q : ℤ) (p : ℤ) :=
      Ideal.span_singleton_eq_span_singleton.mp (hq_eq.symm.trans hI_eq)
    exact Int.associated_iff_natAbs.mp hassoc
  have hpart2b : maxIdealNorm D₀ ⊤ = 1 ∧
      ∀ I J : Ideal (quadInt D₀), I ≠ ⊥ → J ≠ ⊥ →
        maxIdealNorm D₀ (I * J) = maxIdealNorm D₀ I * maxIdealNorm D₀ J :=
    ⟨maxIdealNorm_top D₀, fun I J _ _ => maxIdealNorm_mul D₀ I J⟩
  have hprime_mul_conj : ∀ P : Ideal (quadInt D₀), P ≠ ⊥ → P.IsPrime →
      P * Ideal.map (maxOrderConj D₀).toRingHom P =
        Ideal.span {(maxIdealNorm D₀ P : quadInt D₀)} := by
    intro P hP0 hPp
    obtain ⟨p, ⟨hp, hcomap⟩, _⟩ := hpart2a P hP0 hPp
    have hp_mem : (p : quadInt D₀) ∈ P := by
      have : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (quadInt D₀)) P := by
        rw [hcomap]; exact Ideal.mem_span_singleton_self _
      simpa using this
    have hpO_le : Ideal.span {(p : quadInt D₀)} ≤ P :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
    have hpO0 : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := span_prime_ne_bot D₀ p hp
    rcases (hpart1 p hp).1 with ⟨_, hpOp, hpOnorm, hpOconj⟩ |
        ⟨_, P₀, hP₀p, hP₀eq, hP₀norm, hP₀conj, _⟩ |
        ⟨_, P₀, hP₀p, hP₀'p, _, hP₀eq, hP₀norm, hP₀'norm⟩
    · have hPeq : P = Ideal.span {(p : quadInt D₀)} :=
        ((hpOp.isMaximal hpO0).eq_of_le hPp.ne_top hpO_le).symm
      rw [hPeq, hpOconj, hpOnorm, Ideal.span_singleton_mul_span_singleton, ← sq, Nat.cast_pow]
    · have hP₀0 : P₀ ≠ ⊥ := fun h0 => hpO0 (by rw [hP₀eq, h0, sq, Ideal.mul_bot])
      have hPeq : P = P₀ := (prime_eq_of_pow_le hP₀0 hP₀p hPp (hP₀eq ▸ hpO_le)).symm
      rw [hPeq, hP₀conj, ← sq, ← hP₀eq, hP₀norm]
    · have hP₀0 : P₀ ≠ ⊥ := fun h0 => hpO0 (by rw [hP₀eq, h0, Ideal.bot_mul])
      have hP₀'0 : Ideal.map (maxOrderConj D₀).toRingHom P₀ ≠ ⊥ :=
        fun h0 => hpO0 (by rw [hP₀eq, h0, Ideal.mul_bot])
      rcases hPp.mul_le.mp (hP₀eq ▸ hpO_le) with h | h
      · have hPeq : P = P₀ := ((hP₀p.isMaximal hP₀0).eq_of_le hPp.ne_top h).symm
        rw [hPeq, ← hP₀eq, hP₀norm]
      · have hPeq : P = Ideal.map (maxOrderConj D₀).toRingHom P₀ :=
          ((hP₀'p.isMaximal hP₀'0).eq_of_le hPp.ne_top h).symm
        rw [hPeq, conjIdeal_invol, mul_comm, ← hP₀eq, hP₀'norm]
  have hpart2c : ∀ I : Ideal (quadInt D₀), I ≠ ⊥ →
      I * Ideal.map (maxOrderConj D₀).toRingHom I =
        Ideal.span {(maxIdealNorm D₀ I : quadInt D₀)} := by
    intro I hI
    obtain ⟨s, hs_prime, hs_prod⟩ := exists_prime_multiset_quadInt D₀ hD₀ I hI
    rw [← hs_prod]
    clear hs_prod
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.prod_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.top_mul,
        maxIdealNorm_top, Nat.cast_one, Ideal.span_singleton_one]
    | cons P t ih =>
      have hP := hs_prime P (Multiset.mem_cons_self P t)
      have ht := fun Q hQ => hs_prime Q (Multiset.mem_cons_of_mem hQ)
      rw [Multiset.prod_cons, Ideal.map_mul, maxIdealNorm_mul, Nat.cast_mul,
        ← Ideal.span_singleton_mul_span_singleton, ← hprime_mul_conj P hP.1 hP.2, ← ih ht]
      ring
  refine ⟨hpart1, hpart2a, hpart2b, hpart2c, ?_⟩
  classical
  intro ξ hξ p hp
  have : Fact p.Prime := ⟨hp⟩
  set I : Ideal (quadInt D₀) := Ideal.span {ξ}
  have hI0 : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hξ
  obtain ⟨s, hs_prime, hs_prod⟩ := exists_prime_multiset_quadInt D₀ hD₀ I hI0
  have hnorm_eq : (Algebra.norm ℤ ξ).natAbs = maxIdealNorm D₀ I := by
    rw [maxIdealNorm_eq_absNorm]
    exact (Ideal.absNorm_span_singleton ξ).symm
  have hnorm_prod : maxIdealNorm D₀ I = (s.map (maxIdealNorm D₀)).prod := by
    have hfun : maxIdealNorm D₀ = (Ideal.absNorm : Ideal (quadInt D₀) → ℕ) :=
      funext (maxIdealNorm_eq_absNorm D₀)
    rw [← hs_prod, hfun, map_multiset_prod]
  have hval_sum : padicValInt p (Algebra.norm ℤ ξ) =
      (s.map (fun Q => padicValNat p (maxIdealNorm D₀ Q))).sum := by
    have hne : ∀ n ∈ s.map (maxIdealNorm D₀), n ≠ 0 := by
      intro n hn
      obtain ⟨Q, hQs, rfl⟩ := Multiset.mem_map.mp hn
      exact Nat.ne_of_gt (maxIdealNorm_pos_of_ne_bot D₀ hD₀ (hs_prime Q hQs).1)
    rw [padicValInt, ← Nat.padicValNat_def, hnorm_eq, hnorm_prod,
      padicValNat_multiset_prod _ hne, Multiset.map_map]
    <;> rfl
  have hval_zero_of_not_le : ∀ Q : Ideal (quadInt D₀), Q ≠ ⊥ → Q.IsPrime →
      ¬ Ideal.span {(p : quadInt D₀)} ≤ Q →
      padicValNat p (maxIdealNorm D₀ Q) = 0 := by
    intro Q hQ0 hQp hnotle
    obtain ⟨q, ⟨hq, hqcomap⟩, _⟩ := hpart2a Q hQ0 hQp
    have hne_qp : q ≠ p := by
      intro heq
      apply hnotle
      rw [Ideal.span_le, Set.singleton_subset_iff, ← heq]
      have : (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (quadInt D₀)) Q := by
        rw [hqcomap]; exact Ideal.mem_span_singleton_self _
      simpa using this
    have hq_mem : (q : quadInt D₀) ∈ Q := by
      have : (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (quadInt D₀)) Q := by
        rw [hqcomap]; exact Ideal.mem_span_singleton_self _
      simpa using this
    have hqO_le : Ideal.span {(q : quadInt D₀)} ≤ Q :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
    have hqO0 : Ideal.span {(q : quadInt D₀)} ≠ ⊥ := span_prime_ne_bot D₀ q hq
    have hndvd_pq : ¬ p ∣ q := fun hd => hne_qp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
    have hvpq : multiplicity p q = 0 := multiplicity_eq_zero_of_not_dvd hndvd_pq
    rw [Nat.padicValNat_def]
    rcases (hpart1 q hq).1 with ⟨_, hqOp, hqOnorm, _⟩ |
        ⟨_, Q₀, hQ₀p, hQ₀eq, hQ₀norm, _, _⟩ |
        ⟨_, Q₀, hQ₀p, hQ₀'p, _, hQ₀eq, hQ₀norm, hQ₀'norm⟩
    · have hQeq : Q = Ideal.span {(q : quadInt D₀)} :=
        ((hqOp.isMaximal hqO0).eq_of_le hQp.ne_top hqO_le).symm
      rw [hQeq, hqOnorm, Nat.multiplicity_pow, hvpq, mul_zero]
    · have hQ₀0 : Q₀ ≠ ⊥ := fun h0 => hqO0 (by rw [hQ₀eq, h0, sq, Ideal.mul_bot])
      have hQeq : Q = Q₀ := (prime_eq_of_pow_le hQ₀0 hQ₀p hQp (hQ₀eq ▸ hqO_le)).symm
      rw [hQeq, hQ₀norm, hvpq]
    · have hQ₀0 : Q₀ ≠ ⊥ := fun h0 => hqO0 (by rw [hQ₀eq, h0, Ideal.bot_mul])
      have hQ₀'0 : Ideal.map (maxOrderConj D₀).toRingHom Q₀ ≠ ⊥ :=
        fun h0 => hqO0 (by rw [hQ₀eq, h0, Ideal.mul_bot])
      rcases hQp.mul_le.mp (hQ₀eq ▸ hqO_le) with h | h
      · have hQeq : Q = Q₀ := ((hQ₀p.isMaximal hQ₀0).eq_of_le hQp.ne_top h).symm
        rw [hQeq, hQ₀norm, hvpq]
      · have hQeq : Q = Ideal.map (maxOrderConj D₀).toRingHom Q₀ :=
          ((hQ₀'p.isMaximal hQ₀'0).eq_of_le hQp.ne_top h).symm
        rw [hQeq, hQ₀'norm, hvpq]
  have hpO0 : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := span_prime_ne_bot D₀ p hp
  have hpO_norm : maxIdealNorm D₀ (Ideal.span {(p : quadInt D₀)}) = p ^ 2 := by
    rcases (hpart1 p hp).1 with ⟨_, _, hn, _⟩ |
        ⟨_, P₀, _, heq, hn, _, _⟩ |
        ⟨_, P₀, _, _, _, heq, hn, hn'⟩
    · exact hn
    · rw [heq, sq, maxIdealNorm_mul, hn, sq]
    · rw [heq, maxIdealNorm_mul, hn, hn', sq]
  refine ⟨?_, ?_, ?_⟩
  · intro hpOp
    rw [hval_sum, multiplicity_eq_count_of_prime_multiset hpO0 hpOp s hs_prime hs_prod]
    have hcongr : s.map (fun Q => padicValNat p (maxIdealNorm D₀ Q)) =
        s.map (fun Q => if Q = Ideal.span {(p : quadInt D₀)} then 2 else 0) := by
      apply Multiset.map_congr rfl
      intro Q hQs
      by_cases hQ : Q = Ideal.span {(p : quadInt D₀)}
      · rw [if_pos hQ, hQ, hpO_norm, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
      · rw [if_neg hQ]
        apply hval_zero_of_not_le Q (hs_prime Q hQs).1 (hs_prime Q hQs).2
        intro hle
        exact hQ ((hpOp.isMaximal hpO0).eq_of_le (hs_prime Q hQs).2.ne_top hle).symm
    rw [hcongr, multiset_sum_ite_eq]
  · intro P hPp hpO_eq
    have hP0 : P ≠ ⊥ := fun h0 => hpO0 (by rw [hpO_eq, h0, sq, Ideal.mul_bot])
    have hP_norm : maxIdealNorm D₀ P = p := by
      have hsq : maxIdealNorm D₀ P * maxIdealNorm D₀ P = p * p := by
        rw [← maxIdealNorm_mul, ← sq, ← hpO_eq, hpO_norm, sq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    rw [hval_sum, multiplicity_eq_count_of_prime_multiset hP0 hPp s hs_prime hs_prod]
    have hcongr : s.map (fun Q => padicValNat p (maxIdealNorm D₀ Q)) =
        s.map (fun Q => if Q = P then 1 else 0) := by
      apply Multiset.map_congr rfl
      intro Q hQs
      by_cases hQ : Q = P
      · rw [if_pos hQ, hQ, hP_norm, Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt]
      · rw [if_neg hQ]
        apply hval_zero_of_not_le Q (hs_prime Q hQs).1 (hs_prime Q hQs).2
        intro hle
        exact hQ (prime_eq_of_pow_le hP0 hPp (hs_prime Q hQs).2 (hpO_eq ▸ hle)).symm
    rw [hcongr, multiset_sum_ite_eq, one_mul]
  · intro P hPp hPne hpO_eq
    set P' := Ideal.map (maxOrderConj D₀).toRingHom P
    have hP0 : P ≠ ⊥ := fun h0 => hpO0 (by rw [hpO_eq, h0, Ideal.bot_mul])
    have hP'0 : P' ≠ ⊥ := fun h0 => hpO0 (by rw [hpO_eq, h0, Ideal.mul_bot])
    have hP'p : P'.IsPrime := conjIdeal_isPrime D₀ hPp
    have hP_norm : maxIdealNorm D₀ P = p := by
      have hsq : maxIdealNorm D₀ P * maxIdealNorm D₀ P = p * p := by
        calc maxIdealNorm D₀ P * maxIdealNorm D₀ P
            = maxIdealNorm D₀ P * maxIdealNorm D₀ P' := by rw [maxIdealNorm_conjIdeal]
          _ = maxIdealNorm D₀ (P * P') := (maxIdealNorm_mul D₀ P P').symm
          _ = p * p := by rw [← hpO_eq, hpO_norm, sq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have hP'_norm : maxIdealNorm D₀ P' = p := by
      rw [maxIdealNorm_conjIdeal, hP_norm]
    rw [hval_sum,
      multiplicity_eq_count_of_prime_multiset hP0 hPp s hs_prime hs_prod,
      multiplicity_eq_count_of_prime_multiset hP'0 hP'p s hs_prime hs_prod]
    have hcongr : s.map (fun Q => padicValNat p (maxIdealNorm D₀ Q)) =
        s.map (fun Q => (if Q = P then 1 else 0) + (if Q = P' then 1 else 0)) := by
      apply Multiset.map_congr rfl
      intro Q hQs
      by_cases hQP : Q = P
      · have hQP' : Q ≠ P' := hQP ▸ hPne
        rw [if_pos hQP, if_neg hQP', add_zero, hQP, hP_norm,
          Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt]
      · by_cases hQP' : Q = P'
        · rw [if_neg hQP, if_pos hQP', zero_add, hQP', hP'_norm,
            Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt]
        · rw [if_neg hQP, if_neg hQP', add_zero]
          apply hval_zero_of_not_le Q (hs_prime Q hQs).1 (hs_prime Q hQs).2
          intro hle
          rcases (hs_prime Q hQs).2.mul_le.mp (hpO_eq ▸ hle) with h | h
          · exact hQP ((hPp.isMaximal hP0).eq_of_le (hs_prime Q hQs).2.ne_top h).symm
          · exact hQP' ((hP'p.isMaximal hP'0).eq_of_le (hs_prime Q hQs).2.ne_top h).symm
    rw [hcongr, multiset_sum_add, multiset_sum_ite_eq, multiset_sum_ite_eq, one_mul, one_mul]
  )

end Cl3DhN2Lattice
end
