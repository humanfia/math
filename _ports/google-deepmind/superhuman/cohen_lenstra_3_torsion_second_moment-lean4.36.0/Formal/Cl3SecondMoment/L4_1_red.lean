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
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_prime_splitting
import Formal.Cl3SecondMoment.L3_2_exists
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma fin3_eq_or (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma fin3_mul_perm {M : Type*} [CommMonoid M] (f : Fin 3 → M)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f j * f k * f l = f 0 * f 1 * f 2 := by
  rcases fin3_eq_or j with rfl | rfl | rfl <;>
  rcases fin3_eq_or k with rfl | rfl | rfl <;>
  rcases fin3_eq_or l with rfl | rfl | rfl <;>
    first | exact absurd rfl hjk | exact absurd rfl hjl | exact absurd rfl hkl | ac_rfl

private lemma fin3_le_one_of_sum_le_one (f : Fin 3 → ℕ)
    (h : f 0 + f 1 + f 2 ≤ 1) (j : Fin 3) : f j ≤ 1 := by
  rcases fin3_eq_or j with rfl | rfl | rfl <;> omega

private lemma fin3_not_both_ge_one (f : Fin 3 → ℕ)
    (h : f 0 + f 1 + f 2 ≤ 1) {j k : Fin 3} (hjk : j ≠ k)
    (hj : 1 ≤ f j) (hk : 1 ≤ f k) : False := by
  rcases fin3_eq_or j with rfl | rfl | rfl <;>
  rcases fin3_eq_or k with rfl | rfl | rfl <;>
    first | exact absurd rfl hjk | omega

private lemma exists_fin3_others (j : Fin 3) :
    ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  rcases fin3_eq_or j with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma iq_natCast {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma roi_coe_natCast {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (n : ImagQuadField D) := by
  simp

private lemma ideal_span_singleton_le_iff {D : ℕ} [Fact (IsNegFundDisc D)]
    {x : NumberField.RingOfIntegers (ImagQuadField D)}
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} :
    Ideal.span {x} ≤ I ↔ x ∈ I := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  rfl

private lemma idealNorm_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm (I * J) = idealNorm I * idealNorm J :=
  map_mul Ideal.absNorm I J

private lemma idealNorm_pow {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) (n : ℕ) :
    idealNorm (I ^ n) = idealNorm I ^ n :=
  map_pow Ideal.absNorm I n

private lemma idealNorm_eq_natCard {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm I = Nat.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I) := by
  unfold idealNorm
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  rfl

private lemma finite_quotient_of_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hI : I ≠ ⊥) :
    Finite (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I) := by
  have hx_ex : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    apply hI
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => Classical.byContradiction fun hx0 => h ⟨x, hx, hx0⟩,
           fun hx0 => hx0 ▸ I.zero_mem⟩
  obtain ⟨x, hxI, hx0⟩ := hx_ex
  have hmem := (mem_ringOfIntegers_iff (Fact.out : IsNegFundDisc D)).2.1
    (x : ImagQuadField D) (2 * (x : ImagQuadField D).re) (2 * (x : ImagQuadField D).im)
    (by ext <;> simp [ImagQuadField.mkHalf]) x.2
  obtain ⟨n, hn⟩ := hmem.2.2.2.2.1
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn
    have : (x : ImagQuadField D) = 0 := hmem.2.2.2.2.2.mp hn
    exact hx0 (Subtype.ext this)
  have hn_eq : (n : NumberField.RingOfIntegers (ImagQuadField D)) = x * conjAut D x := by
    refine Subtype.ext ?_
    change ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (x : ImagQuadField D) * ImagQuadField.conj (x : ImagQuadField D)
    rw [roi_coe_natCast, iq_natCast, ← hn]
    ext
    · simp [ImagQuadField.quadNorm, ImagQuadField.conj, sq]; ring
    · simp [ImagQuadField.conj]; ring
  have hn_mem : (n : NumberField.RingOfIntegers (ImagQuadField D)) ∈ I := by
    rw [hn_eq]
    exact Ideal.mul_mem_right _ _ hxI
  let b := Module.Free.chooseBasis ℤ (NumberField.RingOfIntegers (ImagQuadField D))
  let ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers (ImagQuadField D))
  have : Fintype ι := inferInstance
  let f : (ι → Fin n) → (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I) :=
    fun g => ∑ i : ι, (g i : ℕ) • Ideal.Quotient.mk I (b i)
  refine Finite.of_surjective f ?_
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hn_zpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn_pos
  refine ⟨fun i => ⟨((b.repr y i) % (n : ℤ)).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_nonneg (b.repr y i) hn_zpos.ne'
    have h2 := Int.emod_lt_of_pos (b.repr y i) hn_zpos
    omega
  · dsimp only [f]
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set c : ℤ := b.repr y i
    set r : ℤ := c % (n : ℤ)
    set k : ℤ := c / (n : ℤ)
    have hcr : c = (n : ℤ) * k + r := (Int.mul_ediv_add_emod c (n : ℤ)).symm
    have hr_nn : 0 ≤ r := Int.emod_nonneg c hn_zpos.ne'
    have hr_eq : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
    rw [map_zsmul, hcr, add_zsmul]
    have hzero : ((n : ℤ) * k) • Ideal.Quotient.mk I (b i) = 0 := by
      rw [mul_comm, mul_zsmul]
      have hnb : (n : ℤ) • Ideal.Quotient.mk I (b i) = 0 := by
        rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hn_mem
      rw [hnb, smul_zero]
    rw [hzero, zero_add]
    conv_rhs => rw [← hr_eq, natCast_zsmul]

private lemma idealNorm_pos_of_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hI : I ≠ ⊥) :
    0 < idealNorm I := by
  rw [idealNorm_eq_natCard]
  have : Finite (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I) :=
    finite_quotient_of_ne_bot hI
  exact Nat.card_pos

private lemma one_lt_idealNorm_of_ne_top {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    1 < idealNorm I := by
  have hpos := idealNorm_pos_of_ne_bot hI0
  have hne1 : idealNorm I ≠ 1 := by
    unfold idealNorm
    rwa [ne_eq, Ideal.absNorm_eq_one_iff]
  omega

private lemma finiteMultiplicity_ideal {D : ℕ} [Fact (IsNegFundDisc D)]
    {P I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP0 : P ≠ ⊥) (hP1 : P ≠ ⊤) (hI0 : I ≠ ⊥) :
    FiniteMultiplicity P I := by
  refine ⟨idealNorm I, fun hdvd => ?_⟩
  rcases hdvd with ⟨K, hK⟩
  have hnorm : idealNorm I = idealNorm P ^ (idealNorm I + 1) * idealNorm K := by
    conv_lhs => rw [hK]
    rw [idealNorm_mul, idealNorm_pow]
  have hIpos : 0 < idealNorm I := idealNorm_pos_of_ne_bot hI0
  have hKpos : 0 < idealNorm K := by
    by_contra h
    have h0 : idealNorm K = 0 := by omega
    rw [h0, mul_zero] at hnorm
    omega
  have hPge2 : 2 ≤ idealNorm P := one_lt_idealNorm_of_ne_top hP0 hP1
  have h1 : idealNorm I + 1 < 2 ^ (idealNorm I + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (idealNorm I + 1) ≤ idealNorm P ^ (idealNorm I + 1) :=
    Nat.pow_le_pow_left hPge2 _
  have h3 : idealNorm P ^ (idealNorm I + 1) ≤ idealNorm P ^ (idealNorm I + 1) * idealNorm K :=
    Nat.le_mul_of_pos_right _ hKpos
  omega

private lemma ideal_mul_left_cancel {D : ℕ} [Fact (IsNegFundDisc D)]
    {A B C : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hA : A ≠ ⊥) (h : A * B = A * C) : B = C := by
  have hA0 : A ≠ 0 := by rwa [Submodule.zero_eq_bot]
  exact mul_left_cancel₀ hA0 h

private lemma ideal_dvd_cancel_left {D : ℕ} [Fact (IsNegFundDisc D)]
    {A B C : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hA : A ≠ ⊥) (h : A * B ∣ A * C) : B ∣ C := by
  rcases h with ⟨K, hK⟩
  refine ⟨K, ideal_mul_left_cancel hA ?_⟩
  rw [← mul_assoc]
  exact hK

private lemma ideal_eq_of_pow_three_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : I ^ 3 = J ^ 3) : I = J := by
  have hmain : ∀ n : ℕ,
      ∀ I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        idealNorm I = n → I ≠ ⊥ → J ≠ ⊥ → I ^ 3 = J ^ 3 → I = J := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I J hn hI hJ h3
      by_cases hItop : I = ⊤
      · subst hItop
        have hJ3 : J ^ 3 = ⊤ := by
          rw [← h3, ← Ideal.one_eq_top, one_pow]
        have hJn : idealNorm J ^ 3 = 1 := by
          rw [← idealNorm_pow, hJ3]
          exact Ideal.absNorm_top
        have hJn1 : idealNorm J = 1 := by
          by_contra hne
          rcases (by omega : idealNorm J = 0 ∨ 2 ≤ idealNorm J) with h0 | h2
          · rw [h0] at hJn; norm_num at hJn
          · have : 2 ^ 3 ≤ idealNorm J ^ 3 := Nat.pow_le_pow_left h2 3
            omega
        have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJn1
        exact hJtop.symm
      · obtain ⟨Q, hQmax, hIQ⟩ := Ideal.exists_le_maximal I hItop
        have hQprime : Q.IsPrime := hQmax.isPrime
        have hQ0 : Q ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hIQ))
        have hJ3Q : J ^ 3 ≤ Q := by
          rw [← h3]
          calc I ^ 3 = I * I ^ 2 := by ring
            _ ≤ I := Ideal.mul_le_left
            _ ≤ Q := hIQ
        have hJQ : J ≤ Q := by
          rw [pow_three] at hJ3Q
          rcases hQprime.mul_le.mp hJ3Q with h1 | h23
          · exact h1
          · exact (hQprime.mul_le.mp h23).elim id id
        rcases Ideal.dvd_iff_le.mpr hIQ with ⟨I', hI'⟩
        rcases Ideal.dvd_iff_le.mpr hJQ with ⟨J', hJ'⟩
        have hI'0 : I' ≠ ⊥ := fun h0 => hI (by rw [hI', h0, Ideal.mul_bot])
        have hJ'0 : J' ≠ ⊥ := fun h0 => hJ (by rw [hJ', h0, Ideal.mul_bot])
        have hQ30 : Q ^ 3 ≠ ⊥ := pow_ne_zero 3 (by rwa [Submodule.zero_eq_bot])
        have h3' : I' ^ 3 = J' ^ 3 := by
          apply ideal_mul_left_cancel hQ30
          rw [← mul_pow, ← mul_pow, ← hI', ← hJ', h3]
        have hQn : 1 < idealNorm Q := one_lt_idealNorm_of_ne_top hQ0 hQmax.ne_top
        have hI'n_pos : 0 < idealNorm I' := idealNorm_pos_of_ne_bot hI'0
        have hI'lt : idealNorm I' < n := by
          rw [← hn]
          have : idealNorm I = idealNorm Q * idealNorm I' := by
            rw [hI', idealNorm_mul]
          nlinarith
        have hI'eq : I' = J' := ih (idealNorm I') hI'lt I' J' rfl hI'0 hJ'0 h3'
        rw [hI', hJ', hI'eq]
  exact hmain (idealNorm I) I J rfl hI hJ h

private lemma exists_prime_ideal_above_of_dvd_idealNorm {D : ℕ} [Fact (IsNegFundDisc D)]
    {J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (hJ : J ≠ ⊥)
    {q : ℕ} (hq : Nat.Prime q) (hqJ : q ∣ idealNorm J) :
    ∃ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      Q.IsPrime ∧ J ≤ Q ∧ Ideal.span {(q : NumberField.RingOfIntegers (ImagQuadField D))} ≤ Q := by
  have hfind : ∀ n : ℕ,
      ∀ J : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
        idealNorm J = n → J ≠ ⊥ → q ∣ idealNorm J →
        ∃ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
          Q.IsPrime ∧ J ≤ Q ∧ q ∣ idealNorm Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hn hJ hqJ
      by_cases hJtop : J = ⊤
      · subst hJtop
        have : idealNorm (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = 1 :=
          Ideal.absNorm_top
        rw [this] at hqJ
        exact absurd (Nat.dvd_one.mp hqJ) hq.ne_one
      · obtain ⟨Q, hQmax, hJQ⟩ := Ideal.exists_le_maximal J hJtop
        have hQ0 : Q ≠ ⊥ := fun h0 => hJ (le_bot_iff.mp (h0 ▸ hJQ))
        rcases Ideal.dvd_iff_le.mpr hJQ with ⟨J', hJ'⟩
        have hJ'0 : J' ≠ ⊥ := fun h0 => hJ (by rw [hJ', h0, Ideal.mul_bot])
        have hmul : idealNorm J = idealNorm Q * idealNorm J' := by
          rw [hJ', idealNorm_mul]
        rw [hmul] at hqJ
        rcases hq.dvd_mul.mp hqJ with hqQ | hqJ'
        · exact ⟨Q, hQmax.isPrime, hJQ, hqQ⟩
        · have hQn : 1 < idealNorm Q := one_lt_idealNorm_of_ne_top hQ0 hQmax.ne_top
          have hJ'pos : 0 < idealNorm J' := idealNorm_pos_of_ne_bot hJ'0
          have hlt : idealNorm J' < n := by nlinarith
          obtain ⟨Q', hQ'p, hJ'Q', hqQ'⟩ := ih (idealNorm J') hlt J' rfl hJ'0 hqJ'
          exact ⟨Q', hQ'p, (by rw [hJ']; exact Ideal.mul_le_right.trans hJ'Q'), hqQ'⟩
  obtain ⟨Q, hQp, hJQ, hqQ⟩ := hfind (idealNorm J) J rfl hJ hqJ
  refine ⟨Q, hQp, hJQ, ?_⟩
  have hQ0 : Q ≠ ⊥ := fun h0 => hJ (le_bot_iff.mp (h0 ▸ hJQ))
  have : Finite (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) :=
    finite_quotient_of_ne_bot hQ0
  let : Fintype (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) := Fintype.ofFinite _
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have : Q.IsPrime := hQp
  have hqQ' : q ∣ Fintype.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) := by
    rwa [← Nat.card_eq_fintype_card, ← idealNorm_eq_natCard]
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hqQ'
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hx
    exact hq.ne_one hx.symm
  have hqx : ((q : NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q)) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have hqzero : (q : NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) = 0 :=
    (mul_eq_zero.mp hqx).resolve_right hx0
  have hqmem : (q : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
    rwa [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ideal_span_singleton_le_iff.mpr hqmem

private lemma ideal_le_of_pow_le_prime {D : ℕ} [Fact (IsNegFundDisc D)]
    {n : ℕ} {Q R : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hQp : Q.IsPrime) (hR : R ^ n ≤ Q) : R ≤ Q := by
  induction n with
  | zero =>
    exfalso
    rw [pow_zero, Ideal.one_eq_top] at hR
    exact hQp.ne_top (top_le_iff.mp hR)
  | succ n ihn =>
    rw [pow_succ] at hR
    rcases hQp.mul_le.mp hR with h1 | h2
    · exact ihn h1
    · exact h2

private lemma split_prime_factorization_le {D : ℕ} [Fact (IsNegFundDisc D)]
    {q k0 : ℕ} (hq : Nat.Prime q) (hk0_ne : k0 ≠ 0)
    {P a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hqP : Ideal.span {(q : NumberField.RingOfIntegers (ImagQuadField D))} = P * conjIdeal P)
    (hPprime : P.IsPrime) (hPbar_prime : (conjIdeal P).IsPrime)
    (hPne : P ≠ conjIdeal P)
    (hPnorm : idealNorm P = q) (hPbar_norm : idealNorm (conjIdeal P) = q)
    (ha_prim : IsPrimitiveIdeal a)
    (ha_dvd : a ∣ Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField D))})
    (hmin : min (multiplicity P a) (multiplicity (conjIdeal P) a) = 0) :
    (idealNorm a).factorization q ≤ k0.factorization q := by
  have hP0 : P ≠ ⊥ := by
    intro h0; rw [h0] at hPnorm; unfold idealNorm at hPnorm
    simp at hPnorm; exact hq.ne_zero hPnorm.symm
  have hPbar0 : conjIdeal P ≠ ⊥ := by
    intro h0; rw [h0] at hPbar_norm; unfold idealNorm at hPbar_norm
    simp at hPbar_norm; exact hq.ne_zero hPbar_norm.symm
  have hPmax : P.IsMaximal := hPprime.isMaximal hP0
  have hPbar_max : (conjIdeal P).IsMaximal := hPbar_prime.isMaximal hPbar0
  let e := k0.factorization q
  let k0' := k0 / q ^ e
  have hk0_fac : k0 = q ^ e * k0' := (Nat.mul_div_cancel' (Nat.ordProj_dvd k0 q)).symm
  have hqk0' : ¬ q ∣ k0' := by
    intro hd
    rcases hd with ⟨c, hc⟩
    have hdvd : q ^ (e + 1) ∣ k0 := ⟨c, by rw [hk0_fac, hc]; ring⟩
    have := (hq.pow_dvd_iff_le_factorization hk0_ne).mp hdvd
    omega
  have hk0_id :
      Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField D))} =
        P ^ e * (conjIdeal P) ^ e *
          Ideal.span {(k0' : NumberField.RingOfIntegers (ImagQuadField D))} := by
    conv_lhs => rw [hk0_fac]
    push_cast
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, hqP, mul_pow]
  have hcop_not_mem : ∀ Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      Q.IsPrime →
      Ideal.span {(q : NumberField.RingOfIntegers (ImagQuadField D))} ≤ Q →
      ¬ Ideal.span {(k0' : NumberField.RingOfIntegers (ImagQuadField D))} ≤ Q := by
    intro Q hQp hqQ hk'Q
    have hq_mem : (q : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q :=
      ideal_span_singleton_le_iff.mp hqQ
    have hk'_mem : (k0' : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q :=
      ideal_span_singleton_le_iff.mp hk'Q
    have hcop : Nat.Coprime q k0' := hq.coprime_iff_not_dvd.mpr hqk0'
    have hbez : ((q : ℤ) * Nat.gcdA q k0' + (k0' : ℤ) * Nat.gcdB q k0') = 1 := by
      have := Nat.gcd_eq_gcd_ab q k0'
      rw [hcop.gcd_eq_one] at this
      omega
    have h1mem : (1 : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
      have heq : (1 : NumberField.RingOfIntegers (ImagQuadField D)) =
          (q : NumberField.RingOfIntegers (ImagQuadField D)) *
            (Nat.gcdA q k0' : NumberField.RingOfIntegers (ImagQuadField D)) +
          (k0' : NumberField.RingOfIntegers (ImagQuadField D)) *
            (Nat.gcdB q k0' : NumberField.RingOfIntegers (ImagQuadField D)) := by
        have hcast := congrArg (Int.cast : ℤ →
          NumberField.RingOfIntegers (ImagQuadField D)) hbez
        simpa using hcast.symm
      rw [heq]
      exact Q.add_mem (Ideal.mul_mem_right _ _ hq_mem) (Ideal.mul_mem_right _ _ hk'_mem)
    exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1mem isUnit_one)
  have hP_le_e : multiplicity P a ≤ e := by
    by_contra hgt
    have h1 : e + 1 ≤ multiplicity P a := by omega
    have hdvd : P ^ (e + 1) ∣
        Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField D))} :=
      ((pow_dvd_pow P h1).trans (pow_multiplicity_dvd P a)).trans ha_dvd
    rw [hk0_id, pow_succ, mul_assoc] at hdvd
    have hPe0 : P ^ e ≠ ⊥ := pow_ne_zero e (by rwa [Submodule.zero_eq_bot])
    have hdvd' : P ∣ (conjIdeal P) ^ e *
        Ideal.span {(k0' : NumberField.RingOfIntegers (ImagQuadField D))} :=
      ideal_dvd_cancel_left hPe0 hdvd
    rcases hPprime.mul_le.mp (Ideal.dvd_iff_le.mp hdvd') with hbar | hk'
    · exact hPne (hPbar_max.eq_of_le hPprime.ne_top (ideal_le_of_pow_le_prime hPprime hbar)).symm
    · exact hcop_not_mem P hPprime (hqP ▸ Ideal.mul_le_left) hk'
  have hPbar_le_e : multiplicity (conjIdeal P) a ≤ e := by
    by_contra hgt
    have h1 : e + 1 ≤ multiplicity (conjIdeal P) a := by omega
    have hdvd : (conjIdeal P) ^ (e + 1) ∣
        Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField D))} :=
      ((pow_dvd_pow (conjIdeal P) h1).trans (pow_multiplicity_dvd (conjIdeal P) a)).trans ha_dvd
    rw [hk0_id, pow_succ] at hdvd
    have hdvd2 : (conjIdeal P) ^ e * conjIdeal P ∣
        (conjIdeal P) ^ e * (P ^ e *
          Ideal.span {(k0' : NumberField.RingOfIntegers (ImagQuadField D))}) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdvd
    have hPbare0 : (conjIdeal P) ^ e ≠ ⊥ := pow_ne_zero e (by rwa [Submodule.zero_eq_bot])
    have hdvd' : conjIdeal P ∣ P ^ e *
        Ideal.span {(k0' : NumberField.RingOfIntegers (ImagQuadField D))} :=
      ideal_dvd_cancel_left hPbare0 hdvd2
    rcases hPbar_prime.mul_le.mp (Ideal.dvd_iff_le.mp hdvd') with hp' | hk'
    · exact hPne (hPmax.eq_of_le hPbar_prime.ne_top (ideal_le_of_pow_le_prime hPbar_prime hp'))
    · exact hcop_not_mem (conjIdeal P) hPbar_prime (hqP ▸ Ideal.mul_le_right) hk'
  let r := multiplicity P a
  let s := multiplicity (conjIdeal P) a
  have hrs0 : r = 0 ∨ s = 0 := by omega
  have ha_le_mul : a ≤ P ^ r * (conjIdeal P) ^ s := by
    rcases hrs0 with hr0 | hs0
    · rw [hr0, pow_zero, one_mul]
      exact Ideal.dvd_iff_le.mp (pow_multiplicity_dvd (conjIdeal P) a)
    · rw [hs0, pow_zero, mul_one]
      exact Ideal.dvd_iff_le.mp (pow_multiplicity_dvd P a)
  rcases Ideal.dvd_iff_le.mpr ha_le_mul with ⟨J, hJeq⟩
  have hJ0 : J ≠ ⊥ := fun h0 => ha_prim.1 (by rw [hJeq, h0, Ideal.mul_bot])
  have hnotPJ : ¬ J ≤ P := by
    intro hJP
    rcases Ideal.dvd_iff_le.mpr hJP with ⟨J', hJ'⟩
    have hdvd : P ^ (r + 1) ∣ a :=
      ⟨(conjIdeal P) ^ s * J', by rw [hJeq, hJ', pow_succ]; ring⟩
    have hfin := finiteMultiplicity_ideal hP0 hPprime.ne_top ha_prim.1
    have := hfin.pow_dvd_iff_le_multiplicity.mp hdvd
    omega
  have hnotPbarJ : ¬ J ≤ conjIdeal P := by
    intro hJP
    rcases Ideal.dvd_iff_le.mpr hJP with ⟨J', hJ'⟩
    have hdvd : (conjIdeal P) ^ (s + 1) ∣ a :=
      ⟨P ^ r * J', by rw [hJeq, hJ', pow_succ]; ring⟩
    have hfin := finiteMultiplicity_ideal hPbar0 hPbar_prime.ne_top ha_prim.1
    have := hfin.pow_dvd_iff_le_multiplicity.mp hdvd
    omega
  have hq_not_dvd_J : ¬ q ∣ idealNorm J := by
    intro hqJ
    obtain ⟨Q, hQp, hJQ, hqQ⟩ := exists_prime_ideal_above_of_dvd_idealNorm hJ0 hq hqJ
    rw [hqP] at hqQ
    rcases hQp.mul_le.mp hqQ with hPQ | hPbarQ
    · exact hnotPJ (hPmax.eq_of_le hQp.ne_top hPQ ▸ hJQ)
    · exact hnotPbarJ (hPbar_max.eq_of_le hQp.ne_top hPbarQ ▸ hJQ)
  have hy_fac : idealNorm a = q ^ (r + s) * idealNorm J := by
    rw [hJeq, idealNorm_mul, idealNorm_mul, idealNorm_pow, idealNorm_pow,
      hPnorm, hPbar_norm, pow_add]
  have hy_val : (idealNorm a).factorization q = r + s := by
    rw [hy_fac,
      Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (idealNorm_pos_of_ne_bot hJ0).ne',
      Finsupp.add_apply, Nat.factorization_pow, hq.factorization, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_J, add_zero]
  omega

private lemma v1_zero_k0_props {p : Rank2Pair} (d : Rank2Datum p) (hv1 : d.v1 = 0) :
    let k0 : ℕ := (d.u1 / 2).toNat
    1 ≤ k0 ∧
    d.u1 = 2 * (k0 : ℤ) ∧
    k0 ^ 2 = d.y2 * d.y3 * d.y4 ∧
    d.beta1 = (k0 : NumberField.RingOfIntegers (ImagQuadField p.D)) ∧
    Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField p.D))} = d.a2 * d.a3 * d.a4 := by
  have hu1_pos : 0 < d.u1 := by
    rcases d.hbeta1_sign with h | ⟨_, h⟩
    · omega
    · exact h
  have hnorm : d.u1 ^ 2 = 4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) := by
    have h := (datum_syzygy_and_norms d).2.1.1.1
    rw [hv1] at h
    linarith
  have heven : d.u1 % 2 = 0 := by
    have h4 : (4 : ℤ) ∣ d.u1 ^ 2 := ⟨(d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ), by linarith⟩
    have hmod : d.u1 ^ 2 % 4 = 0 := Int.emod_eq_zero_of_dvd h4
    have h01 : d.u1 % 2 = 0 ∨ d.u1 % 2 = 1 := by omega
    rcases h01 with h | h
    · exact h
    · exfalso
      have : d.u1 = 2 * (d.u1 / 2) + 1 := by omega
      rw [this] at hmod
      have : (2 * (d.u1 / 2) + 1) ^ 2 = 4 * ((d.u1 / 2) ^ 2 + d.u1 / 2) + 1 := by ring
      omega
  set k0 : ℕ := (d.u1 / 2).toNat
  have hu1_eq : d.u1 = 2 * (k0 : ℤ) := by omega
  have hk0_pos : 1 ≤ k0 := by omega
  have hk0_sq : k0 ^ 2 = d.y2 * d.y3 * d.y4 := by
    have hz : ((k0 ^ 2 : ℕ) : ℤ) = ((d.y2 * d.y3 * d.y4 : ℕ) : ℤ) := by
      push_cast
      nlinarith
    exact Int.ofNat.inj hz
  have hbeta1 : d.beta1 = (k0 : NumberField.RingOfIntegers (ImagQuadField p.D)) := by
    refine Subtype.ext ?_
    change (d.beta1 : ImagQuadField p.D) =
      ((k0 : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D)
    rw [d.hbeta1_eq, roi_coe_natCast, iq_natCast, hu1_eq, hv1]
    ext <;> simp [ImagQuadField.mkHalf]
  have hspan :
      Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField p.D))} = d.a2 * d.a3 * d.a4 := by
    rw [← hbeta1, d.hbeta1_span]
  exact ⟨hk0_pos, hu1_eq, hk0_sq, hbeta1, hspan⟩

private lemma v1_zero_prime_factorization {p : Rank2Pair} (d : Rank2Datum p) (hv1 : d.v1 = 0) :
    let k0 : ℕ := (d.u1 / 2).toNat
    (∀ j : Fin 3, d.yF j ∣ k0) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ p.D → q ∣ k0 →
      k0.factorization q = 1 ∧
      (∀ j : Fin 3, (d.yF j).factorization q = 0 ∨ (d.yF j).factorization q = 1) ∧
      (d.yF 0).factorization q + (d.yF 1).factorization q + (d.yF 2).factorization q = 2) := by
  obtain ⟨hk0_pos, _, hk0_sq, _, hk0_span⟩ := v1_zero_k0_props d hv1
  set k0 : ℕ := (d.u1 / 2).toNat
  have hk0_ne : k0 ≠ 0 := by omega
  have hy_ne : ∀ j : Fin 3, d.yF j ≠ 0 := by
    intro j
    rcases fin3_eq_or j with rfl | rfl | rfl
    · have := d.hy2_gt; simp; omega
    · have := d.hy3_gt; simp; omega
    · have := d.hy4_gt; simp; omega
  have hy_def : ∀ j : Fin 3, d.yF j = idealNorm (d.aF j) := by
    intro j
    rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [d.hy2_def, d.hy3_def, d.hy4_def]
  have ha_prim : ∀ j : Fin 3, IsPrimitiveIdeal (d.aF j) := by
    intro j
    rcases fin3_eq_or j with rfl | rfl | rfl <;> simp [d.ha2_prim, d.ha3_prim, d.ha4_prim]
  have ha_dvd : ∀ j : Fin 3,
      d.aF j ∣ Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField p.D))} := by
    intro j
    rw [hk0_span]
    rcases fin3_eq_or j with rfl | rfl | rfl
    · exact ⟨d.a3 * d.a4, by simp [mul_assoc]⟩
    · exact ⟨d.a2 * d.a4, by simp [mul_comm, mul_left_comm]⟩
    · exact ⟨d.a2 * d.a3, by simp [mul_comm]⟩
  have hsum_eq : ∀ q : ℕ, Nat.Prime q →
      (d.yF 0).factorization q + (d.yF 1).factorization q + (d.yF 2).factorization q =
        2 * k0.factorization q := by
    intro q hq
    have h1 : (k0 ^ 2).factorization q = (d.yF 0 * d.yF 1 * d.yF 2).factorization q := by
      simp [hk0_sq]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (mul_ne_zero (hy_ne 0) (hy_ne 1)) (hy_ne 2),
      Nat.factorization_mul (hy_ne 0) (hy_ne 1)] at h1
    simpa [add_assoc] using h1.symm
  have hram : ∀ q : ℕ, Nat.Prime q → q ∣ p.D → q ∣ k0 →
      k0.factorization q = 1 ∧
      (∀ j : Fin 3, (d.yF j).factorization q = 0 ∨ (d.yF j).factorization q = 1) ∧
      (d.yF 0).factorization q + (d.yF 1).factorization q + (d.yF 2).factorization q = 2 := by
    intro q hq hqD hqk0
    have he_pos : 1 ≤ k0.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization, Nat.mem_primeFactors]
        exact ⟨hq, hqk0, hk0_ne⟩))
    have haj : ∀ j : Fin 3, (d.yF j).factorization q = 0 ∨ (d.yF j).factorization q = 1 := by
      intro j
      by_cases hqy : q ∣ d.yF j
      · right
        exact ((datum_q_ne_zero_and_gcd d j).2.2.2.2.2.2 q hq hqy).2 hqD |>.1
      · left
        exact Nat.factorization_eq_zero_of_not_dvd hqy
    have hsum := hsum_eq q hq
    have ha0 := haj 0
    have ha1 := haj 1
    have ha2 := haj 2
    have he1 : k0.factorization q = 1 := by omega
    exact ⟨he1, haj, by omega⟩
  refine ⟨?_, hram⟩
  intro j
  rw [← Nat.factorization_le_iff_dvd (hy_ne j) hk0_ne]
  intro q
  by_cases hq : Nat.Prime q
  · by_cases hqk0 : q ∣ k0
    · rcases (prime_splitting_imag_quad p.D q hq).1 with
        ⟨P, hqP, hPprime, hPnorm, _, hPinert⟩ |
        ⟨_, _, _, _, _, _, hqD, _⟩ |
        ⟨P, hqP, hPprime, hPbar_prime, hPne, hPnorm, hPbar_norm, _, _, hPsplit⟩
      · exfalso
        have hP0 : P ≠ ⊥ := by
          intro h0; rw [h0] at hPnorm; unfold idealNorm at hPnorm
          simp at hPnorm; exact pow_ne_zero 2 hq.ne_zero hPnorm.symm
        have hspan_le :
            Ideal.span {(k0 : NumberField.RingOfIntegers (ImagQuadField p.D))} ≤ P := by
          rw [← hqP]
          rcases hqk0 with ⟨c, hc⟩
          rw [hc, ideal_span_singleton_le_iff]
          push_cast
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        rw [hk0_span] at hspan_le
        have hex : ∃ i : Fin 3, d.aF i ≤ P := by
          rcases hPprime.mul_le.mp hspan_le with h23 | h4
          · rcases hPprime.mul_le.mp h23 with h2 | h3
            · exact ⟨0, h2⟩
            · exact ⟨1, h3⟩
          · exact ⟨2, h4⟩
        obtain ⟨i, hi⟩ := hex
        have hfin := finiteMultiplicity_ideal hP0 hPprime.ne_top (ha_prim i).1
        have h1le : 1 ≤ multiplicity P (d.aF i) :=
          (hfin.pow_dvd_iff_le_multiplicity).mp (by simpa using Ideal.dvd_iff_le.mpr hi)
        have h0eq : multiplicity P (d.aF i) = 0 := hPinert (d.aF i) (ha_prim i)
        omega
      · obtain ⟨he1, haj, _⟩ := hram q hq hqD hqk0
        rcases haj j with h0 | h1 <;> omega
      · rw [hy_def j]
        exact split_prime_factorization_le hq hk0_ne hqP hPprime hPbar_prime hPne hPnorm
          hPbar_norm (ha_prim j) (ha_dvd j) (hPsplit (d.aF j) (ha_prim j))
    · have hqy : ¬ q ∣ d.yF j := by
        intro hqy
        have : q ∣ k0 ^ 2 := by
          rw [hk0_sq]
          rcases fin3_eq_or j with rfl | rfl | rfl
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqy _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqy _) _
          · exact dvd_mul_of_dvd_right hqy _
        exact hqk0 (hq.dvd_of_dvd_pow this)
      rw [Nat.factorization_eq_zero_of_not_dvd hqy]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

private lemma v1_zero_syzygy_formulas {p : Rank2Pair} (d : Rank2Datum p) (hv1 : d.v1 = 0) :
    let k0 : ℕ := (d.u1 / 2).toNat
    let m : Fin 3 → ℕ := fun j => k0 / d.yF j
    let X : Fin 3 → ℤ := fun j => (m j : ℤ) ^ 3 * (d.qF j) ^ 2
    (∀ j : Fin 3, 1 ≤ m j ∧ d.yF j * m j = k0) ∧
    (∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
      d.yF j = m k * m l ∧
      d.qF k * d.qF l * d.wF j = X j - X k - X l ∧
      (p.D : ℤ) * (d.q2 * d.q3 * d.q4) ^ 2 = 4 * X k * X l - (X j - X k - X l) ^ 2) := by
  obtain ⟨hk0_pos, _, hk0_sq, hbeta1, _⟩ := v1_zero_k0_props d hv1
  obtain ⟨hdvd, _⟩ := v1_zero_prime_factorization d hv1
  set k0 : ℕ := (d.u1 / 2).toNat
  set m : Fin 3 → ℕ := fun j => k0 / d.yF j
  set X : Fin 3 → ℤ := fun j => (m j : ℤ) ^ 3 * (d.qF j) ^ 2
  have hm_mul : ∀ j : Fin 3, d.yF j * m j = k0 := fun j => Nat.mul_div_cancel' (hdvd j)
  have hm_pos : ∀ j : Fin 3, 1 ≤ m j := by
    intro j
    by_contra h
    have h0 : m j = 0 := by omega
    have := hm_mul j
    rw [h0, mul_zero] at this
    omega
  have hm_prod : m 0 * m 1 * m 2 = k0 := by
    have h1 : (d.y2 * d.y3 * d.y4) * (m 0 * m 1 * m 2) = (d.y2 * d.y3 * d.y4) * k0 := by
      calc (d.y2 * d.y3 * d.y4) * (m 0 * m 1 * m 2)
          = (d.yF 0 * m 0) * (d.yF 1 * m 1) * (d.yF 2 * m 2) := by simp; ring
        _ = k0 ^ 2 * k0 := by rw [hm_mul 0, hm_mul 1, hm_mul 2]; ring
        _ = (d.y2 * d.y3 * d.y4) * k0 := by rw [hk0_sq]
    have hypos : 0 < d.y2 * d.y3 * d.y4 := by
      have := d.hy2_gt; have := d.hy3_gt; have := d.hy4_gt; positivity
    exact Nat.eq_of_mul_eq_mul_left hypos h1
  have hy_eq_mm : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l → d.yF j = m k * m l := by
    intro j k l hjk hjl hkl
    have hprod : m j * m k * m l = k0 := (fin3_mul_perm m hjk hjl hkl).trans hm_prod
    have : m j * d.yF j = m j * (m k * m l) := by
      rw [mul_comm (m j) (d.yF j), hm_mul j, ← hprod, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (hm_pos j) this
  have halpha_eq : ∀ j : Fin 3,
      (d.alphaF j : ImagQuadField p.D) =
        ImagQuadField.mkHalf p.D (d.wF j : ℚ) (d.qF j : ℚ) := by
    intro j
    rcases fin3_eq_or j with rfl | rfl | rfl <;>
      simp [d.halpha2_eq, d.halpha3_eq, d.halpha4_eq]
  have hwq_norm : ∀ j : Fin 3,
      (d.wF j) ^ 2 + (p.D : ℤ) * (d.qF j) ^ 2 = 4 * (d.yF j : ℤ) ^ 3 := by
    intro j
    rcases fin3_eq_or j with rfl | rfl | rfl
    · exact (datum_syzygy_and_norms d).2.1.2.1.1
    · exact (datum_syzygy_and_norms d).2.1.2.1.2.1
    · exact (datum_syzygy_and_norms d).2.1.2.1.2.2
  have halpha_syz : (d.alpha2 : ImagQuadField p.D) * (d.alpha3 : ImagQuadField p.D) *
      (d.alpha4 : ImagQuadField p.D) = (k0 : ImagQuadField p.D) ^ 3 := by
    have h := (datum_syzygy_and_norms d).1
    rw [hbeta1] at h
    have hc := congrArg (algebraMap (NumberField.RingOfIntegers (ImagQuadField p.D))
      (ImagQuadField p.D)) h
    simpa [map_mul, map_pow, map_natCast] using hc
  have hsum_A : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
      d.qF j * d.qF l * d.wF k + d.qF j * d.qF k * d.wF l = -2 * X j := by
    intro j k l hjk hjl hkl
    have hsyz_perm : (d.alphaF j : ImagQuadField p.D) * (d.alphaF k : ImagQuadField p.D) *
        (d.alphaF l : ImagQuadField p.D) = (k0 : ImagQuadField p.D) ^ 3 :=
      (fin3_mul_perm (fun i => (d.alphaF i : ImagQuadField p.D)) hjk hjl hkl).trans halpha_syz
    have hmul_conj : (d.alphaF j : ImagQuadField p.D) *
        ImagQuadField.conj (d.alphaF j : ImagQuadField p.D) =
        (d.yF j : ImagQuadField p.D) ^ 3 := by
      rw [halpha_eq j, iq_natCast]
      have hnq : ((d.wF j : ℚ) ^ 2 + (p.D : ℚ) * (d.qF j : ℚ) ^ 2) = 4 * (d.yF j : ℚ) ^ 3 := by
        exact_mod_cast hwq_norm j
      ext
      · simp [ImagQuadField.mkHalf, ImagQuadField.conj, pow_three]
        linarith
      · simp [ImagQuadField.mkHalf, ImagQuadField.conj, pow_three]
        ring
    have heq_K : (d.yF j : ImagQuadField p.D) ^ 3 *
        ((d.alphaF k : ImagQuadField p.D) * (d.alphaF l : ImagQuadField p.D)) =
        (d.yF j : ImagQuadField p.D) ^ 3 *
        ((m j : ImagQuadField p.D) ^ 3 *
          ImagQuadField.conj (d.alphaF j : ImagQuadField p.D)) := by
      calc (d.yF j : ImagQuadField p.D) ^ 3 *
            ((d.alphaF k : ImagQuadField p.D) * (d.alphaF l : ImagQuadField p.D))
          = ((d.alphaF j : ImagQuadField p.D) * (d.alphaF k : ImagQuadField p.D) *
              (d.alphaF l : ImagQuadField p.D)) *
              ImagQuadField.conj (d.alphaF j : ImagQuadField p.D) := by
            rw [← hmul_conj]; ring
        _ = (k0 : ImagQuadField p.D) ^ 3 *
              ImagQuadField.conj (d.alphaF j : ImagQuadField p.D) := by
            rw [hsyz_perm]
        _ = (d.yF j : ImagQuadField p.D) ^ 3 *
            ((m j : ImagQuadField p.D) ^ 3 *
              ImagQuadField.conj (d.alphaF j : ImagQuadField p.D)) := by
            rw [← hm_mul j]; push_cast; ring
    have hyj_ne : (d.yF j : ImagQuadField p.D) ^ 3 ≠ 0 := by
      apply pow_ne_zero
      intro h0
      rw [iq_natCast] at h0
      have hre : (d.yF j : ℚ) = 0 := congrArg QuadraticAlgebra.re h0
      have hnat : d.yF j = 0 := Nat.cast_eq_zero.mp hre
      have hgt : 1 < d.yF j := by
        rcases fin3_eq_or j with rfl | rfl | rfl
        · exact d.hy2_gt
        · exact d.hy3_gt
        · exact d.hy4_gt
      omega
    have hcancel := mul_left_cancel₀ hyj_ne heq_K
    have him := congrArg QuadraticAlgebra.im hcancel
    rw [halpha_eq k, halpha_eq l, halpha_eq j, iq_natCast] at him
    simp [ImagQuadField.mkHalf, ImagQuadField.conj, pow_three] at him
    have hq_rel : (d.wF k : ℚ) * (d.qF l : ℚ) + (d.qF k : ℚ) * (d.wF l : ℚ) =
        -2 * (m j : ℚ) ^ 3 * (d.qF j : ℚ) := by
      linarith
    have hz_rel : d.wF k * d.qF l + d.qF k * d.wF l = -2 * (m j : ℤ) ^ 3 * d.qF j := by
      exact_mod_cast hq_rel
    change d.qF j * d.qF l * d.wF k + d.qF j * d.qF k * d.wF l =
      -2 * ((m j : ℤ) ^ 3 * (d.qF j) ^ 2)
    calc d.qF j * d.qF l * d.wF k + d.qF j * d.qF k * d.wF l
        = d.qF j * (d.wF k * d.qF l + d.qF k * d.wF l) := by ring
      _ = d.qF j * (-2 * (m j : ℤ) ^ 3 * d.qF j) := by rw [hz_rel]
      _ = -2 * ((m j : ℤ) ^ 3 * (d.qF j) ^ 2) := by ring
  refine ⟨fun j => ⟨hm_pos j, hm_mul j⟩, ?_⟩
  intro j k l hjk hjl hkl
  have h1 := hsum_A j k l hjk hjl hkl
  have h2 := hsum_A k j l hjk.symm hkl hjl
  have h3 := hsum_A l j k hjl.symm hkl.symm hjk
  have hAj : d.qF k * d.qF l * d.wF j = X j - X k - X l := by
    linarith
  have hyj := hy_eq_mm j k l hjk hjl hkl
  have hqprod : (d.qF j * d.qF k * d.qF l) ^ 2 = (d.q2 * d.q3 * d.q4) ^ 2 :=
    congrArg (· ^ 2) (fin3_mul_perm (fun i => d.qF i) hjk hjl hkl)
  have hD_eq : (p.D : ℤ) * (d.q2 * d.q3 * d.q4) ^ 2 = 4 * X k * X l - (X j - X k - X l) ^ 2 := by
    have hnorm := hwq_norm j
    have hyz : (d.yF j : ℤ) = (m k : ℤ) * (m l : ℤ) := by exact_mod_cast hyj
    rw [← hqprod, ← hAj]
    have hmul : (d.qF k * d.qF l) ^ 2 * ((d.wF j) ^ 2 + (p.D : ℤ) * (d.qF j) ^ 2) =
        (d.qF k * d.qF l) ^ 2 * (4 * (d.yF j : ℤ) ^ 3) := by rw [hnorm]
    rw [hyz] at hmul
    change (p.D : ℤ) * (d.qF j * d.qF k * d.qF l) ^ 2 =
      4 * ((m k : ℤ) ^ 3 * (d.qF k) ^ 2) * ((m l : ℤ) ^ 3 * (d.qF l) ^ 2) -
        (d.qF k * d.qF l * d.wF j) ^ 2
    linarith
  exact ⟨hyj, hAj, hD_eq⟩

set_option maxHeartbeats 400000 in
theorem v1_zero_reduction {B : ℝ} (hB : 2 ≤ B) :
    (∀ (p : Rank2Pair) (d : Rank2Datum p),
      B ^ 4 ≤ (p.D : ℝ) → (p.D : ℝ) < 2 * B ^ 4 → d.v1 = 0 →
      ∃ (t : V1ZeroTuple) (w' : Fin 3 → ℤ),
        IsV1ZeroTuple B t ∧
        ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
          d.yF j = t.d k * t.d l * t.m k * t.m l ∧
          (d.yF j : ℝ) < B ^ 2 ∧
          d.qF j = (t.d k : ℤ) * (t.d l : ℤ) * t.q j ∧
          |(d.qF j : ℝ)| < 2 * B ∧
          t.q k * t.q l * w' j = t.X j - t.X k - t.X l ∧
          t.q j ∣ t.X k - t.X l ∧
          (p.D : ℤ) * (t.q2 * t.q3 * t.q4) ^ 2 =
            4 * t.X k * t.X l - (t.X j - t.X k - t.X l) ^ 2) ∧
    (∀ (p₁ p₂ : Rank2Pair) (d₁ : Rank2Datum p₁) (d₂ : Rank2Datum p₂)
      (t : V1ZeroTuple) (w₁' w₂' : Fin 3 → ℤ),
      B ^ 4 ≤ (p₁.D : ℝ) → (p₁.D : ℝ) < 2 * B ^ 4 → d₁.v1 = 0 →
      B ^ 4 ≤ (p₂.D : ℝ) → (p₂.D : ℝ) < 2 * B ^ 4 → d₂.v1 = 0 →
      IsV1ZeroTuple B t →
      (∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        d₁.yF j = t.d k * t.d l * t.m k * t.m l ∧
        (d₁.yF j : ℝ) < B ^ 2 ∧
        d₁.qF j = (t.d k : ℤ) * (t.d l : ℤ) * t.q j ∧
        |(d₁.qF j : ℝ)| < 2 * B ∧
        t.q k * t.q l * w₁' j = t.X j - t.X k - t.X l ∧
        t.q j ∣ t.X k - t.X l ∧
        (p₁.D : ℤ) * (t.q2 * t.q3 * t.q4) ^ 2 =
          4 * t.X k * t.X l - (t.X j - t.X k - t.X l) ^ 2) →
      (∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        d₂.yF j = t.d k * t.d l * t.m k * t.m l ∧
        (d₂.yF j : ℝ) < B ^ 2 ∧
        d₂.qF j = (t.d k : ℤ) * (t.d l : ℤ) * t.q j ∧
        |(d₂.qF j : ℝ)| < 2 * B ∧
        t.q k * t.q l * w₂' j = t.X j - t.X k - t.X l ∧
        t.q j ∣ t.X k - t.X l ∧
        (p₂.D : ℤ) * (t.q2 * t.q3 * t.q4) ^ 2 =
          4 * t.X k * t.X l - (t.X j - t.X k - t.X l) ^ 2) →
      p₁ = p₂) := by
  constructor
  · intro p d hD_lo hD_hi hv1
    obtain ⟨hk0_pos, _, hk0_sq, _, _⟩ := v1_zero_k0_props d hv1
    obtain ⟨hy_dvd_k0, hram⟩ := v1_zero_prime_factorization d hv1
    obtain ⟨hm_info, hsyz⟩ := v1_zero_syzygy_formulas d hv1
    set k0 : ℕ := (d.u1 / 2).toNat
    set m : Fin 3 → ℕ := fun j => k0 / d.yF j
    set X : Fin 3 → ℤ := fun j => (m j : ℤ) ^ 3 * (d.qF j) ^ 2
    have hD_pos : 0 < p.D := p.hD.1
    have hD_ne : p.D ≠ 0 := hD_pos.ne'
    have hk0_ne : k0 ≠ 0 := by omega
    have hm_ne : ∀ j : Fin 3, m j ≠ 0 := fun j => by have := (hm_info j).1; omega
    have hy_ne : ∀ j : Fin 3, d.yF j ≠ 0 := by
      intro j
      rcases fin3_eq_or j with rfl | rfl | rfl
      · have := d.hy2_gt; simp; omega
      · have := d.hy3_gt; simp; omega
      · have := d.hy4_gt; simp; omega
    have hwq_norm : ∀ j : Fin 3,
        (d.wF j) ^ 2 + (p.D : ℤ) * (d.qF j) ^ 2 = 4 * (d.yF j : ℤ) ^ 3 := by
      intro j
      rcases fin3_eq_or j with rfl | rfl | rfl
      · exact (datum_syzygy_and_norms d).2.1.2.1.1
      · exact (datum_syzygy_and_norms d).2.1.2.1.2.1
      · exact (datum_syzygy_and_norms d).2.1.2.1.2.2
    have hm_ram : ∀ q : ℕ, Nat.Prime q → q ∣ p.D →
        (∀ j : Fin 3, (m j).factorization q ≤ 1) ∧
        (m 0).factorization q + (m 1).factorization q + (m 2).factorization q ≤ 1 := by
      intro q hq hqD
      have hsub : ∀ j : Fin 3,
          (m j).factorization q = k0.factorization q - (d.yF j).factorization q := by
        intro j
        have h := (hm_info j).2
        have hfac : (d.yF j * m j).factorization q = k0.factorization q := by rw [h]
        rw [Nat.factorization_mul (hy_ne j) (hm_ne j), Finsupp.add_apply] at hfac
        omega
      have hsum_le : (m 0).factorization q + (m 1).factorization q + (m 2).factorization q ≤ 1 := by
        by_cases hqk0 : q ∣ k0
        · obtain ⟨he1, haj, hsum2⟩ := hram q hq hqD hqk0
          have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2
          have ha0 := haj 0; have ha1 := haj 1; have ha2 := haj 2
          omega
        · have he0 : k0.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqk0
          have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2
          omega
      exact ⟨fin3_le_one_of_sum_le_one (fun i => (m i).factorization q) hsum_le, hsum_le⟩
    set d_ : Fin 3 → ℕ := fun j => ∏ q ∈ (Nat.gcd (m j) p.D).primeFactors, q
    have hd_pos : ∀ j : Fin 3, 1 ≤ d_ j := by
      intro j
      exact Finset.one_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le
    have hd_ne : ∀ j : Fin 3, d_ j ≠ 0 := fun j => by have := hd_pos j; omega
    have hd_fac : ∀ (j : Fin 3) (q : ℕ), Nat.Prime q →
        (d_ j).factorization q = if q ∣ m j ∧ q ∣ p.D then 1 else 0 := by
      intro j q hq
      have hprod_fac : (∏ r ∈ (Nat.gcd (m j) p.D).primeFactors, r).factorization q =
          ∑ r ∈ (Nat.gcd (m j) p.D).primeFactors, r.factorization q := by
        rw [Nat.factorization_prod (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero)]
        simp
      change (∏ r ∈ (Nat.gcd (m j) p.D).primeFactors, r).factorization q = _
      rw [hprod_fac]
      have hterm : ∀ r ∈ (Nat.gcd (m j) p.D).primeFactors,
          r.factorization q = if r = q then 1 else 0 := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        rw [hrp.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : q ∈ (Nat.gcd (m j) p.D).primeFactors ↔ q ∣ m j ∧ q ∣ p.D := by
        rw [Nat.mem_primeFactors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨hq, h, Nat.gcd_ne_zero_right hD_ne⟩⟩
      simp [hmem]
    have hd_dvd_m : ∀ j : Fin 3, d_ j ∣ m j := by
      intro j
      rw [← Nat.factorization_le_iff_dvd (hd_ne j) (hm_ne j)]
      intro q
      by_cases hq : Nat.Prime q
      · rw [hd_fac j q hq]
        split_ifs with h
        · exact (hq.pow_dvd_iff_le_factorization (hm_ne j)).mp (by simpa using h.1)
        · exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact Nat.zero_le _
    have hd_dvd_D : ∀ j : Fin 3, d_ j ∣ p.D := by
      intro j
      rw [← Nat.factorization_le_iff_dvd (hd_ne j) hD_ne]
      intro q
      by_cases hq : Nat.Prime q
      · rw [hd_fac j q hq]
        split_ifs with h
        · exact (hq.pow_dvd_iff_le_factorization hD_ne).mp (by simpa using h.2)
        · exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact Nat.zero_le _
    have hd_sqf : ∀ j : Fin 3, Squarefree (d_ j) := by
      intro j
      rw [Nat.squarefree_iff_factorization_le_one (hd_ne j)]
      intro q
      by_cases hq : Nat.Prime q
      · rw [hd_fac j q hq]; split_ifs <;> omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; omega
    have hd_cop : ∀ j k : Fin 3, j ≠ k → Nat.Coprime (d_ j) (d_ k) := by
      intro j k hjk
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
      have hqj : q ∣ d_ j := hqg.trans (Nat.gcd_dvd_left _ _)
      have hqk : q ∣ d_ k := hqg.trans (Nat.gcd_dvd_right _ _)
      have hqD : q ∣ p.D := hqj.trans (hd_dvd_D j)
      have hvj : 1 ≤ (m j).factorization q :=
        (hq.pow_dvd_iff_le_factorization (hm_ne j)).mp (by simpa using hqj.trans (hd_dvd_m j))
      have hvk : 1 ≤ (m k).factorization q :=
        (hq.pow_dvd_iff_le_factorization (hm_ne k)).mp (by simpa using hqk.trans (hd_dvd_m k))
      exact fin3_not_both_ge_one (fun i => (m i).factorization q) (hm_ram q hq hqD).2 hjk hvj hvk
    set m' : Fin 3 → ℕ := fun j => m j / d_ j
    have hm'_mul : ∀ j : Fin 3, d_ j * m' j = m j := fun j => Nat.mul_div_cancel' (hd_dvd_m j)
    have hm'_pos : ∀ j : Fin 3, 1 ≤ m' j := by
      intro j
      by_contra h
      have h0 : m' j = 0 := by omega
      have := hm'_mul j
      rw [h0, mul_zero] at this
      exact hm_ne j this.symm
    have hm'_ne : ∀ j : Fin 3, m' j ≠ 0 := fun j => by have := hm'_pos j; omega
    have hm'_cop_D : ∀ k : Fin 3, Nat.Coprime p.D (m' k) := by
      intro k
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
      have hqD : q ∣ p.D := hqg.trans (Nat.gcd_dvd_left _ _)
      have hqmk' : q ∣ m' k := hqg.trans (Nat.gcd_dvd_right _ _)
      have hqmk : q ∣ m k := hqmk'.trans ⟨d_ k, by rw [mul_comm, hm'_mul k]⟩
      have hfac_eq : (d_ k).factorization q + (m' k).factorization q = (m k).factorization q := by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul (hd_ne k) (hm'_ne k), hm'_mul k]
      have hdk1 : (d_ k).factorization q = 1 := by
        rw [hd_fac k q hq]; simp [hqmk, hqD]
      have hmk'1 : 1 ≤ (m' k).factorization q :=
        (hq.pow_dvd_iff_le_factorization (hm'_ne k)).mp (by simpa using hqmk')
      have hmkle1 : (m k).factorization q ≤ 1 := (hm_ram q hq hqD).1 k
      omega
    have hd_m'_cop : ∀ j k : Fin 3, Nat.Coprime (d_ j) (m' k) :=
      fun j k => (hm'_cop_D k).coprime_dvd_left (hd_dvd_D j)
    have hgcd_yq : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        Nat.gcd (d.yF j) (d.qF j).natAbs = d_ k * d_ l := by
      intro j k l hjk hjl hkl
      have hL33 := datum_q_ne_zero_and_gcd d j
      have hne_g : Nat.gcd (d.yF j) (d.qF j).natAbs ≠ 0 := Nat.gcd_ne_zero_left (hy_ne j)
      have hne_dd : d_ k * d_ l ≠ 0 := mul_ne_zero (hd_ne k) (hd_ne l)
      apply Nat.eq_of_factorization_eq hne_g hne_dd
      intro q
      by_cases hq : Nat.Prime q
      · rw [Nat.factorization_mul (hd_ne k) (hd_ne l), Finsupp.add_apply,
          hd_fac k q hq, hd_fac l q hq]
        rw [hL33.2.1]
        have hprod_fac : (∏ r ∈ (Nat.gcd (d.yF j) p.D).primeFactors, r).factorization q =
            if q ∣ d.yF j ∧ q ∣ p.D then 1 else 0 := by
          rw [Nat.factorization_prod (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero)]
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
          have hterm : ∀ r ∈ (Nat.gcd (d.yF j) p.D).primeFactors,
              r.factorization q = if r = q then 1 else 0 := by
            intro r hr
            rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          have hmem : q ∈ (Nat.gcd (d.yF j) p.D).primeFactors ↔ q ∣ d.yF j ∧ q ∣ p.D := by
            rw [Nat.mem_primeFactors, Nat.dvd_gcd_iff]
            exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨hq, h, Nat.gcd_ne_zero_right hD_ne⟩⟩
          simp [hmem]
        rw [hprod_fac]
        have hy_mm := (hsyz j k l hjk hjl hkl).1
        have hq_y_iff : q ∣ d.yF j ↔ q ∣ m k ∨ q ∣ m l := by
          rw [hy_mm, hq.dvd_mul]
        by_cases hqD : q ∣ p.D
        · have hnotboth : ¬ (q ∣ m k ∧ q ∣ m l) := by
            rintro ⟨h1, h2⟩
            have hv1' : 1 ≤ (m k).factorization q :=
              (hq.pow_dvd_iff_le_factorization (hm_ne k)).mp (by simpa using h1)
            have hv2' : 1 ≤ (m l).factorization q :=
              (hq.pow_dvd_iff_le_factorization (hm_ne l)).mp (by simpa using h2)
            exact fin3_not_both_ge_one (fun i => (m i).factorization q)
              (hm_ram q hq hqD).2 hkl hv1' hv2'
          by_cases hqk : q ∣ m k <;> by_cases hql : q ∣ m l <;> simp_all
        · simp [hqD]
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq,
          Nat.factorization_eq_zero_of_not_prime _ hq]
    have hdd_dvd_q : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d_ k : ℤ) * (d_ l : ℤ) ∣ d.qF j := by
      intro j k l hjk hjl hkl
      have hnat : d_ k * d_ l ∣ (d.qF j).natAbs := by
        rw [← hgcd_yq j k l hjk hjl hkl]
        exact Nat.gcd_dvd_right _ _
      exact Int.natCast_dvd.mpr hnat
    have hdd_dvd_w : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d_ k : ℤ) * (d_ l : ℤ) ∣ d.wF j := by
      intro j k l hjk hjl hkl
      have hgn : d_ k * d_ l ∣ d.yF j := by
        rw [← hgcd_yq j k l hjk hjl hkl]
        exact Nat.gcd_dvd_left _ _
      have hgq : (d_ k : ℤ) * (d_ l : ℤ) ∣ d.qF j := hdd_dvd_q j k l hjk hjl hkl
      have hgy : (d_ k : ℤ) * (d_ l : ℤ) ∣ (d.yF j : ℤ) := by exact_mod_cast hgn
      have hw2 : (d.wF j) ^ 2 = 4 * (d.yF j : ℤ) ^ 3 - (p.D : ℤ) * (d.qF j) ^ 2 := by
        linarith [hwq_norm j]
      have hdvd_sq : ((d_ k : ℤ) * (d_ l : ℤ)) ^ 2 ∣ (d.wF j) ^ 2 := by
        rw [hw2]
        refine dvd_sub ?_ ?_
        · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hgy 2).trans ⟨(d.yF j : ℤ), by ring⟩) 4
        · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgq 2) (p.D : ℤ)
      have hnat_sq : (d_ k * d_ l) ^ 2 ∣ (d.wF j).natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        simpa [Int.natAbs_sq] using hdvd_sq
      have hnat : d_ k * d_ l ∣ (d.wF j).natAbs :=
        (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat_sq
      exact Int.natCast_dvd.mpr hnat
    let other_d : Fin 3 → ℤ := fun j =>
      if j = 0 then (d_ 1 : ℤ) * (d_ 2 : ℤ)
      else if j = 1 then (d_ 0 : ℤ) * (d_ 2 : ℤ)
      else (d_ 0 : ℤ) * (d_ 1 : ℤ)
    have hother_d : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d_ k : ℤ) * (d_ l : ℤ) = other_d j := by
      intro j k l hjk hjl hkl
      rcases fin3_eq_or j with rfl | rfl | rfl <;>
      rcases fin3_eq_or k with rfl | rfl | rfl <;>
      rcases fin3_eq_or l with rfl | rfl | rfl <;>
        first | exact absurd rfl hjk | exact absurd rfl hjl | exact absurd rfl hkl
              | (simp [other_d] <;> ring)
    let q' : Fin 3 → ℤ := fun j => d.qF j / other_d j
    let w' : Fin 3 → ℤ := fun j => d.wF j / other_d j
    have hq_eq : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        d.qF j = (d_ k : ℤ) * (d_ l : ℤ) * q' j := by
      intro j k l hjk hjl hkl
      dsimp [q']
      rw [← hother_d j k l hjk hjl hkl, Int.mul_ediv_cancel' (hdd_dvd_q j k l hjk hjl hkl)]
    have hw_eq : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        d.wF j = (d_ k : ℤ) * (d_ l : ℤ) * w' j := by
      intro j k l hjk hjl hkl
      dsimp [w']
      rw [← hother_d j k l hjk hjl hkl, Int.mul_ediv_cancel' (hdd_dvd_w j k l hjk hjl hkl)]
    let t : V1ZeroTuple :=
      { d2 := d_ 0, d3 := d_ 1, d4 := d_ 2,
        m2 := m' 0, m3 := m' 1, m4 := m' 2,
        q2 := q' 0, q3 := q' 1, q4 := q' 2 }
    have htd : ∀ j : Fin 3, t.d j = d_ j := by
      intro j; rcases fin3_eq_or j with rfl | rfl | rfl <;> rfl
    have htm : ∀ j : Fin 3, t.m j = m' j := by
      intro j; rcases fin3_eq_or j with rfl | rfl | rfl <;> rfl
    have htq : ∀ j : Fin 3, t.q j = q' j := by
      intro j; rcases fin3_eq_or j with rfl | rfl | rfl <;> rfl
    have htX : ∀ j : Fin 3, t.X j = (d_ j : ℤ) * (m' j : ℤ) ^ 3 * (q' j) ^ 2 := by
      intro j; rcases fin3_eq_or j with rfl | rfl | rfl <;> rfl
    set Pd : ℤ := (d_ 0 : ℤ) * (d_ 1 : ℤ) * (d_ 2 : ℤ)
    have hPd_ne : Pd ≠ 0 := by
      have h0 := hd_pos 0; have h1 := hd_pos 1; have h2 := hd_pos 2
      positivity
    have hdd_mul : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (d_ j : ℤ) * (d_ k : ℤ) * (d_ l : ℤ) = Pd :=
      fun j k l hjk hjl hkl => fin3_mul_perm (fun i => (d_ i : ℤ)) hjk hjl hkl
    have hX_scale : ∀ j : Fin 3, X j = Pd ^ 2 * t.X j := by
      intro j
      obtain ⟨k, l, hjk, hjl, hkl⟩ := exists_fin3_others j
      have hmj : (m j : ℤ) = (d_ j : ℤ) * (m' j : ℤ) := by exact_mod_cast (hm'_mul j).symm
      change (m j : ℤ) ^ 3 * (d.qF j) ^ 2 = Pd ^ 2 * t.X j
      rw [hmj, hq_eq j k l hjk hjl hkl, htX j, ← hdd_mul j k l hjk hjl hkl]
      ring
    have hqprod_scale : d.q2 * d.q3 * d.q4 = Pd ^ 2 * (t.q2 * t.q3 * t.q4) := by
      have hq0 := hq_eq 0 1 2 (by decide) (by decide) (by decide)
      have hq1 := hq_eq 1 0 2 (by decide) (by decide) (by decide)
      have hq2 := hq_eq 2 0 1 (by decide) (by decide) (by decide)
      simp only [Rank2Datum.qF_zero, Rank2Datum.qF_one, Rank2Datum.qF_two] at hq0 hq1 hq2
      rw [hq0, hq1, hq2]; dsimp [t, Pd]; ring
    have hy_formula : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        d.yF j = t.d k * t.d l * t.m k * t.m l := by
      intro j k l hjk hjl hkl
      rw [(hsyz j k l hjk hjl hkl).1, ← hm'_mul k, ← hm'_mul l, htd, htd, htm, htm]
      ring
    have hy_lt : ∀ j : Fin 3, (d.yF j : ℝ) < B ^ 2 := by
      intro j
      have hsq : 3 * (d.yF j) ^ 2 ≤ p.D := by
        rcases fin3_eq_or j with rfl | rfl | rfl
        · exact d.hy2_sq
        · exact d.hy3_sq
        · exact d.hy4_sq
      have hsqR : 3 * (d.yF j : ℝ) ^ 2 ≤ (p.D : ℝ) := by exact_mod_cast hsq
      have hy_nn : 0 ≤ (d.yF j : ℝ) := Nat.cast_nonneg _
      have hB_pos : 0 < B := by linarith
      have hB4_pos : 0 < B ^ 4 := by positivity
      have hlt_sq : (d.yF j : ℝ) ^ 2 < (B ^ 2) ^ 2 := by nlinarith
      nlinarith
    have hq_lt : ∀ j : Fin 3, |(d.qF j : ℝ)| < 2 * B := by
      intro j
      have hwqR : (d.wF j : ℝ) ^ 2 + (p.D : ℝ) * (d.qF j : ℝ) ^ 2 = 4 * (d.yF j : ℝ) ^ 3 := by
        exact_mod_cast hwq_norm j
      have hyj_lt : (d.yF j : ℝ) < B ^ 2 := hy_lt j
      have hyj_nn : 0 ≤ (d.yF j : ℝ) := Nat.cast_nonneg _
      have hyj_cube : (d.yF j : ℝ) ^ 3 < (B ^ 2) ^ 3 :=
        pow_lt_pow_left₀ hyj_lt hyj_nn (by norm_num : 3 ≠ 0)
      have hDq2 : B ^ 4 * (d.qF j : ℝ) ^ 2 < B ^ 4 * (2 * B) ^ 2 := by
        have h1 : B ^ 4 * (d.qF j : ℝ) ^ 2 ≤ (p.D : ℝ) * (d.qF j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hD_lo (sq_nonneg _)
        have h2 : (p.D : ℝ) * (d.qF j : ℝ) ^ 2 ≤ 4 * (d.yF j : ℝ) ^ 3 := by
          nlinarith [sq_nonneg (d.wF j : ℝ)]
        have h3 : 4 * (d.yF j : ℝ) ^ 3 < 4 * (B ^ 2) ^ 3 := by linarith
        have h4 : 4 * (B ^ 2) ^ 3 = B ^ 4 * (2 * B) ^ 2 := by ring
        linarith
      have hB4_pos : 0 < B ^ 4 := by positivity
      have hq2_lt : (d.qF j : ℝ) ^ 2 < (2 * B) ^ 2 := lt_of_mul_lt_mul_left hDq2 hB4_pos.le
      rw [abs_lt]
      constructor <;> nlinarith
    have hqqw_eq : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        t.q k * t.q l * w' j = t.X j - t.X k - t.X l := by
      intro j k l hjk hjl hkl
      apply mul_left_cancel₀ (pow_ne_zero 2 hPd_ne)
      have horig := (hsyz j k l hjk hjl hkl).2.1
      rw [hX_scale j, hX_scale k, hX_scale l] at horig
      have hlhs : d.qF k * d.qF l * d.wF j = Pd ^ 2 * (t.q k * t.q l * w' j) := by
        rw [hq_eq k j l hjk.symm hkl hjl, hq_eq l j k hjl.symm hkl.symm hjk,
          hw_eq j k l hjk hjl hkl, htq k, htq l, ← hdd_mul j k l hjk hjl hkl]
        ring
      linarith
    have hq_dvd_Xdiff : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        t.q j ∣ t.X k - t.X l := by
      intro j k l hjk hjl hkl
      have hk := hqqw_eq k j l hjk.symm hkl hjl
      refine ⟨t.q l * w' k + (d_ j : ℤ) * (m' j : ℤ) ^ 3 * q' j, ?_⟩
      have hXj := htX j
      rw [htq j] at hk ⊢
      linarith
    have hD_red : ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (p.D : ℤ) * (t.q2 * t.q3 * t.q4) ^ 2 =
          4 * t.X k * t.X l - (t.X j - t.X k - t.X l) ^ 2 := by
      intro j k l hjk hjl hkl
      apply mul_left_cancel₀ (pow_ne_zero 4 hPd_ne)
      have horig := (hsyz j k l hjk hjl hkl).2.2
      rw [hqprod_scale, hX_scale j, hX_scale k, hX_scale l] at horig
      linarith
    have hq'_ne : ∀ j : Fin 3, t.q j ≠ 0 := by
      intro j h0
      obtain ⟨k, l, hjk, hjl, hkl⟩ := exists_fin3_others j
      have hqne := (datum_q_ne_zero_and_gcd d j).1
      rw [htq j] at h0
      have := hq_eq j k l hjk hjl hkl
      rw [h0, mul_zero] at this
      exact hqne this
    have hvalid : IsV1ZeroTuple B t :=
      { d_pos := fun j => by rw [htd]; exact hd_pos j
        m_pos := fun j => by rw [htm]; exact hm'_pos j
        q_ne_zero := hq'_ne
        d_squarefree := fun j => by rw [htd]; exact hd_sqf j
        d_coprime := fun j k hjk => by rw [htd, htd]; exact hd_cop j k hjk
        d_m_coprime := fun j k => by rw [htd, htm]; exact hd_m'_cop j k
        q_dm_coprime := by
          intro j k l hjk hjl hkl
          have hdm_eq : t.d k * t.m k * t.d l * t.m l = d.yF j := by
            rw [hy_formula j k l hjk hjl hkl]; ring
          rw [hdm_eq, htq j, Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
          have hqq' : q ∣ (q' j).natAbs := hqg.trans (Nat.gcd_dvd_left _ _)
          have hqy : q ∣ d.yF j := hqg.trans (Nat.gcd_dvd_right _ _)
          have hqabs : (d.qF j).natAbs = (d_ k * d_ l) * (q' j).natAbs := by
            have := congrArg Int.natAbs (hq_eq j k l hjk hjl hkl)
            simpa [Int.natAbs_mul] using this
          have hq_dvd_q : q ∣ (d.qF j).natAbs := hqq'.trans ⟨d_ k * d_ l, by rw [mul_comm, hqabs]⟩
          have hL33 := (datum_q_ne_zero_and_gcd d j).2.2.2.2.2.2 q hq hqy
          have hqne0 : (d.qF j).natAbs ≠ 0 :=
            Int.natAbs_ne_zero.mpr (datum_q_ne_zero_and_gcd d j).1
          by_cases hqD : q ∣ p.D
          · have hqfac1 : (d.qF j).natAbs.factorization q = 1 := (hL33.2 hqD).2
            have hqdd : q ∣ d_ k * d_ l := by
              rw [← hgcd_yq j k l hjk hjl hkl]
              exact Nat.dvd_gcd hqy hq_dvd_q
            have hq2 : q ^ 2 ∣ (d.qF j).natAbs := by
              rw [hqabs, sq]
              exact mul_dvd_mul hqdd hqq'
            have : 2 ≤ (d.qF j).natAbs.factorization q :=
              (hq.pow_dvd_iff_le_factorization hqne0).mp hq2
            omega
          · have hqfac0 : (d.qF j).natAbs.factorization q = 0 := hL33.1 hqD
            have : 1 ≤ (d.qF j).natAbs.factorization q :=
              (hq.pow_dvd_iff_le_factorization hqne0).mp (by simpa using hq_dvd_q)
            omega
        ddmm_lt := by
          intro j k l hjk hjl hkl
          have h := hy_formula j k l hjk hjl hkl
          have hR : (d.yF j : ℝ) = (t.d k : ℝ) * (t.d l : ℝ) * (t.m k : ℝ) * (t.m l : ℝ) := by
            exact_mod_cast h
          rw [← hR]
          exact hy_lt j
        ddq_lt := by
          intro j k l hjk hjl hkl
          have hqabs : (d.qF j).natAbs = t.d k * t.d l * (t.q j).natAbs := by
            have := congrArg Int.natAbs (hq_eq j k l hjk hjl hkl)
            rw [htd, htd, htq]
            simpa [Int.natAbs_mul] using this
          have hR : |(d.qF j : ℝ)| = (t.d k : ℝ) * (t.d l : ℝ) * ((t.q j).natAbs : ℝ) := by
            have h1 : |(d.qF j : ℝ)| = ((d.qF j).natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [h1, hqabs]
            push_cast
            rfl
          rw [← hR]
          exact hq_lt j
        qq_dvd := fun j k l hjk hjl hkl => ⟨w' j, (hqqw_eq j k l hjk hjl hkl).symm⟩
        qprod_sq_dvd := fun j k l hjk hjl hkl =>
          ⟨(p.D : ℤ), by rw [← hD_red j k l hjk hjl hkl, mul_comm]⟩ }
    refine ⟨t, w', hvalid, ?_⟩
    intro j k l hjk hjl hkl
    exact ⟨hy_formula j k l hjk hjl hkl, hy_lt j,
      by rw [htd, htd, htq]; exact hq_eq j k l hjk hjl hkl,
      hq_lt j, hqqw_eq j k l hjk hjl hkl, hq_dvd_Xdiff j k l hjk hjl hkl,
      hD_red j k l hjk hjl hkl⟩
  · intro p₁ p₂ d₁ d₂ t w₁' w₂' _ _ hv1₁ _ _ hv1₂ ht h1 h2
    have hD_eq : p₁.D = p₂.D := by
      have h1_0 := (h1 0 1 2 (by decide) (by decide) (by decide)).2.2.2.2.2.2
      have h2_0 := (h2 0 1 2 (by decide) (by decide) (by decide)).2.2.2.2.2.2
      have hqne : (t.q2 * t.q3 * t.q4) ^ 2 ≠ 0 := by
        apply pow_ne_zero
        exact mul_ne_zero (mul_ne_zero (ht.q_ne_zero 0) (ht.q_ne_zero 1)) (ht.q_ne_zero 2)
      have hz : (p₁.D : ℤ) = (p₂.D : ℤ) := mul_right_cancel₀ hqne (h1_0.trans h2_0.symm)
      exact Int.ofNat.inj hz
    have hy_eq : ∀ j : Fin 3, d₁.yF j = d₂.yF j := by
      intro j
      obtain ⟨k, l, hjk, hjl, hkl⟩ := exists_fin3_others j
      exact (h1 j k l hjk hjl hkl).1.trans (h2 j k l hjk hjl hkl).1.symm
    have hq_eq : ∀ j : Fin 3, d₁.qF j = d₂.qF j := by
      intro j
      obtain ⟨k, l, hjk, hjl, hkl⟩ := exists_fin3_others j
      exact (h1 j k l hjk hjl hkl).2.2.1.trans (h2 j k l hjk hjl hkl).2.2.1.symm
    have hk0_eq : (d₁.u1 / 2).toNat = (d₂.u1 / 2).toNat := by
      have hs1 := (v1_zero_k0_props d₁ hv1₁).2.2.1
      have hs2 := (v1_zero_k0_props d₂ hv1₂).2.2.1
      have hsq : (d₁.u1 / 2).toNat ^ 2 = (d₂.u1 / 2).toNat ^ 2 := by
        rw [hs1, hs2, show d₁.y2 = d₂.y2 from hy_eq 0, show d₁.y3 = d₂.y3 from hy_eq 1,
          show d₁.y4 = d₂.y4 from hy_eq 2]
      nlinarith
    have hm_eq : ∀ j : Fin 3, (d₁.u1 / 2).toNat / d₁.yF j = (d₂.u1 / 2).toNat / d₂.yF j :=
      fun j => by rw [hk0_eq, hy_eq j]
    have hw_eq : ∀ j : Fin 3, d₁.wF j = d₂.wF j := by
      have hsyz1 := (v1_zero_syzygy_formulas d₁ hv1₁).2
      have hsyz2 := (v1_zero_syzygy_formulas d₂ hv1₂).2
      intro j
      obtain ⟨k, l, hjk, hjl, hkl⟩ := exists_fin3_others j
      have hs1 := (hsyz1 j k l hjk hjl hkl).2.1
      have hs2 := (hsyz2 j k l hjk hjl hkl).2.1
      dsimp only at hs1 hs2
      rw [hm_eq j, hm_eq k, hm_eq l, hq_eq j, hq_eq k, hq_eq l] at hs1
      have hqkl_ne : d₂.qF k * d₂.qF l ≠ 0 :=
        mul_ne_zero (datum_q_ne_zero_and_gcd d₂ k).1 (datum_q_ne_zero_and_gcd d₂ l).1
      exact mul_left_cancel₀ hqkl_ne (hs1.trans hs2.symm)
    have hw2 : d₁.w2 = d₂.w2 := hw_eq 0
    have hq2 : d₁.q2 = d₂.q2 := hq_eq 0
    have hw3 : d₁.w3 = d₂.w3 := hw_eq 1
    have hq3 : d₁.q3 = d₂.q3 := hq_eq 1
    cases p₁ with
    | @mk D₁ hgt₁ hfact₁ H₁ hH₁ =>
      cases p₂ with
      | @mk D₂ hgt₂ hfact₂ H₂ hH₂ =>
        dsimp only at hD_eq
        subst hD_eq
        obtain rfl : hfact₁ = hfact₂ := Subsingleton.elim _ _
        have halpha2 : d₁.alpha2 = d₂.alpha2 :=
          Subtype.ext (show (d₁.alpha2 : ImagQuadField D₁) = (d₂.alpha2 : ImagQuadField D₁) by
            rw [d₁.halpha2_eq, d₂.halpha2_eq, hw2, hq2])
        have halpha3 : d₁.alpha3 = d₂.alpha3 :=
          Subtype.ext (show (d₁.alpha3 : ImagQuadField D₁) = (d₂.alpha3 : ImagQuadField D₁) by
            rw [d₁.halpha3_eq, d₂.halpha3_eq, hw3, hq3])
        have ha2 : d₁.a2 = d₂.a2 :=
          ideal_eq_of_pow_three_eq d₁.ha2_prim.1 d₂.ha2_prim.1
            (by rw [← d₁.halpha2_span, ← d₂.halpha2_span, halpha2])
        have ha3 : d₁.a3 = d₂.a3 :=
          ideal_eq_of_pow_three_eq d₁.ha3_prim.1 d₂.ha3_prim.1
            (by rw [← d₁.halpha3_span, ← d₂.halpha3_span, halpha3])
        have hc2 : d₁.c2 = d₂.c2 := by
          rw [← d₁.ha2_class, ← d₂.ha2_class]
          exact congrArg ClassGroup.mk0 (Subtype.ext ha2)
        have hc1c2 : d₁.c1 * d₁.c2 = d₂.c1 * d₂.c2 := by
          rw [← d₁.ha3_class, ← d₂.ha3_class]
          exact congrArg ClassGroup.mk0 (Subtype.ext ha3)
        have hc1 : d₁.c1 = d₂.c1 := by
          rw [hc2] at hc1c2
          exact mul_right_cancel hc1c2
        have hH : H₁ = H₂ := by
          have hg1 : H₁ = Subgroup.closure ({d₁.c1, d₁.c2} :
              Set (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D₁)))) := d₁.hH_gen
          have hg2 : H₂ = Subgroup.closure ({d₂.c1, d₂.c2} :
              Set (ClassGroup (NumberField.RingOfIntegers (ImagQuadField D₁)))) := d₂.hH_gen
          rw [hg1, hg2, hc1, hc2]
        subst hH
        rfl

end Cl3SecondMoment
end
