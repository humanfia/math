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
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_prime_splitting
import Formal.Cl3SecondMoment.L3_2_exists
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma imagQuad_natCast_eq {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma imagQuad_intCast_eq {D : ℕ} (n : ℤ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  cases n with
  | ofNat k =>
    change ((k : ℕ) : ImagQuadField D) = ⟨((k : ℕ) : ℚ), 0⟩
    exact imagQuad_natCast_eq k
  | negSucc k =>
    have h : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      imagQuad_natCast_eq (k + 1)]
    ext <;> simp <;> rfl

private lemma ideal_span_nat_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)] {p : ℕ} (hp : p ≠ 0) :
    Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ := by
  intro hbot
  have hmem : (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈
      (⊥ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := by
    rw [← hbot]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Submodule.mem_bot] at hmem
  have h0 : ((p : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) = 0 :=
    congrArg Subtype.val hmem
  have h1 : (p : ImagQuadField D) = 0 := by
    simpa using h0
  rw [imagQuad_natCast_eq p] at h1
  have hre : (p : ℚ) = 0 := congrArg QuadraticAlgebra.re h1
  exact hp (Nat.cast_eq_zero.mp hre)

private lemma unramified_not_cube_le_span_prime {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha_prim : IsPrimitiveIdeal a) {p : ℕ} (hp : p.Prime) (hpD : ¬ p ∣ D) :
    ¬ (a ^ 3 ≤ Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))}) := by
  intro hsub
  have hsplit := (prime_splitting_imag_quad D p hp).1
  rcases hsplit with
    ⟨P, hP_span, hP_prime, _, _, _⟩ |
    ⟨P, _, _, _, _, _, hdiv, _⟩ |
    ⟨P, hP_span, hP_prime, hPc_prime, hP_ne, _, _, _, _, _⟩
  · have haP : a ≤ P := by
      intro x hx
      have hx3 : x ^ 3 ∈ a ^ 3 := Ideal.pow_mem_pow hx 3
      rw [hP_span] at hsub
      exact hP_prime.mem_of_pow_mem 3 (hsub hx3)
    rw [← hP_span] at haP
    exact ha_prim.2 p hp.one_lt haP
  · exact hpD hdiv
  · have haP : a ≤ P := by
      intro x hx
      have hx3 : x ^ 3 ∈ a ^ 3 := Ideal.pow_mem_pow hx 3
      have hle : a ^ 3 ≤ P := le_trans hsub (by rw [hP_span]; exact Ideal.mul_le_left)
      exact hP_prime.mem_of_pow_mem 3 (hle hx3)
    have haPc : a ≤ conjIdeal P := by
      intro x hx
      have hx3 : x ^ 3 ∈ a ^ 3 := Ideal.pow_mem_pow hx 3
      have hle : a ^ 3 ≤ conjIdeal P :=
        le_trans hsub (by rw [hP_span, mul_comm]; exact Ideal.mul_le_left)
      exact hPc_prime.mem_of_pow_mem 3 (hle hx3)
    have hsp_ne : Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ :=
      ideal_span_nat_ne_bot hp.ne_zero
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      apply hsp_ne
      rw [hP_span, hbot, Submodule.bot_mul]
    have hPc_ne_bot : conjIdeal P ≠ ⊥ := by
      intro hbot
      apply hsp_ne
      rw [hP_span, hbot, Submodule.mul_bot]
    have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
    have hPc_max : (conjIdeal P).IsMaximal := hPc_prime.isMaximal hPc_ne_bot
    have hsup : P ⊔ conjIdeal P = ⊤ := by
      by_contra hntop
      have heq1 : P = P ⊔ conjIdeal P := hP_max.eq_of_le hntop le_sup_left
      have hle : conjIdeal P ≤ P := le_sup_right.trans heq1.symm.le
      have heq2 : conjIdeal P = P := hPc_max.eq_of_le hP_max.ne_top hle
      exact hP_ne heq2.symm
    have h1mem : (1 : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P ⊔ conjIdeal P := by
      rw [hsup]
      trivial
    rw [Submodule.mem_sup] at h1mem
    rcases h1mem with ⟨u, huP, v, hvPc, huv⟩
    have ha_le : a ≤ P * conjIdeal P := by
      intro x hx
      have hxeq : x = u * x + x * v := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * (u + v) := by rw [huv]
          _ = u * x + x * v := by ring
      rw [hxeq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul huP (haPc hx))
        (Ideal.mul_mem_mul (haP hx) hvPc)
    rw [← hP_span] at ha_le
    exact ha_prim.2 p hp.one_lt ha_le

private lemma prime_mem_of_dvd_idealNorm {D : ℕ} [Fact (IsNegFundDisc D)]
    {Q : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hQ_prime : Q.IsPrime) (hQ_ne : idealNorm Q ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpQ : p ∣ idealNorm Q) :
    (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
  have hcard_eq : idealNorm Q = Nat.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) := by
    unfold idealNorm
    exact Ideal.absNorm_apply Q
  rw [hcard_eq] at hQ_ne hpQ
  have : _root_.Finite (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) :=
    Nat.finite_of_card_ne_zero hQ_ne
  let : Fintype (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) := Fintype.ofFinite _
  have hp_fcard : p ∣ Fintype.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) := by
    rwa [← Nat.card_eq_fintype_card]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_fcard
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, addOrderOf_zero] at hx_ord
    exact hp.ne_one hx_ord.symm
  have hpx : p • x = 0 := by
    rw [← hx_ord]
    exact addOrderOf_nsmul_eq_zero x
  have hmul : (p : NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) * x = 0 := by
    rwa [nsmul_eq_mul] at hpx
  have : IsDomain (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) :=
    Ideal.Quotient.isDomain Q
  have hp0 : (p : NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hx_ne
  have hmk : Ideal.Quotient.mk Q (p : NumberField.RingOfIntegers (ImagQuadField D)) = 0 := by
    simpa using hp0
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk

private lemma ramified_prime_dvd_of_dvd_idealNorm {D : ℕ} [Fact (IsNegFundDisc D)]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP_span : Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} = P ^ 2)
    (hP_prime : P.IsPrime) :
    ∀ n : ℕ, ∀ I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)),
      idealNorm I = n → idealNorm I ≠ 0 → p ∣ idealNorm I → P ∣ I := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hn hI_ne hpI
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      rw [htop] at hpI
      have h1 : idealNorm (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = 1 := by
        unfold idealNorm
        exact Ideal.absNorm_top
      rw [h1] at hpI
      exact hp.not_dvd_one hpI
    obtain ⟨Q, hQ_max, hIQ⟩ := Ideal.exists_le_maximal I hI_ne_top
    have hQ_dvd : Q ∣ I := Ideal.dvd_iff_le.mpr hIQ
    rcases hQ_dvd with ⟨J, rfl⟩
    have hnorm_mul : idealNorm (Q * J) = idealNorm Q * idealNorm J := by
      unfold idealNorm
      exact map_mul Ideal.absNorm Q J
    rw [hnorm_mul] at hI_ne hpI hn
    have hQ_ne : idealNorm Q ≠ 0 := left_ne_zero_of_mul hI_ne
    have hJ_ne : idealNorm J ≠ 0 := right_ne_zero_of_mul hI_ne
    rcases hp.dvd_mul.mp hpI with hpQ | hpJ
    · have hp_mem : (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q :=
        prime_mem_of_dvd_idealNorm hQ_max.isPrime hQ_ne hp hpQ
      have hP2_le : P ^ 2 ≤ Q := by
        rw [← hP_span]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
      have hP_le : P ≤ Q := by
        intro x hx
        exact hQ_max.isPrime.mem_of_pow_mem 2 (hP2_le (Ideal.pow_mem_pow hx 2))
      have hP_ne_bot : P ≠ ⊥ := by
        intro hbot
        apply ideal_span_nat_ne_bot (D := D) hp.ne_zero
        rw [hP_span, hbot, sq, Submodule.bot_mul]
      have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
      have hPQ : P = Q := hP_max.eq_of_le hQ_max.ne_top hP_le
      exact ⟨J, by rw [hPQ]⟩
    · have hQ_ne_one : idealNorm Q ≠ 1 := by
        intro h1
        have hcard : Nat.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) = 1 := by
          unfold idealNorm at h1
          rwa [Ideal.absNorm_apply] at h1
        have : _root_.Finite (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) :=
          Nat.finite_of_card_ne_zero (by omega)
        have : Subsingleton (NumberField.RingOfIntegers (ImagQuadField D) ⧸ Q) :=
          (Nat.card_eq_one_iff_unique.mp hcard).1
        have h10 : Ideal.Quotient.mk Q (1 : NumberField.RingOfIntegers (ImagQuadField D)) = 0 :=
          Subsingleton.elim _ _
        have h1Q : (1 : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q :=
          Ideal.Quotient.eq_zero_iff_mem.mp h10
        exact hQ_max.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)
      have hQ_gt : 1 < idealNorm Q := by omega
      have hJ_lt : idealNorm J < n := by
        rw [← hn]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hJ_ne) hQ_gt
      have hPJ : P ∣ J := ih (idealNorm J) hJ_lt J rfl hJ_ne hpJ
      exact dvd_mul_of_dvd_right hPJ Q

private lemma ramified_norm_factorization_eq_one {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha_prim : IsPrimitiveIdeal a) (ha_norm_ne : idealNorm a ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpD : p ∣ D) (hpa : p ∣ idealNorm a) :
    (idealNorm a).factorization p = 1 := by
  obtain ⟨P, hP_span, hP_prime, _, hP_norm⟩ := (prime_splitting_imag_quad D p hp).2.2.2.2.mpr hpD
  have hPa : P ∣ a := ramified_prime_dvd_of_dvd_idealNorm hp hP_span hP_prime
    (idealNorm a) a rfl ha_norm_ne hpa
  rcases hPa with ⟨b, rfl⟩
  have hnorm_eq : idealNorm (P * b) = p * idealNorm b := by
    rw [show idealNorm (P * b) = idealNorm P * idealNorm b from map_mul Ideal.absNorm P b, hP_norm]
  rw [hnorm_eq] at ha_norm_ne ⊢
  have hb_ne : idealNorm b ≠ 0 := right_ne_zero_of_mul ha_norm_ne
  have hnpb : ¬ p ∣ idealNorm b := by
    intro hpb
    have hPb : P ∣ b := ramified_prime_dvd_of_dvd_idealNorm hp hP_span hP_prime
      (idealNorm b) b rfl hb_ne hpb
    rcases hPb with ⟨c, rfl⟩
    have hle : P * (P * c) ≤ Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} := by
      rw [hP_span, sq, ← mul_assoc]
      exact Ideal.mul_le_left
    exact ha_prim.2 p hp.one_lt hle
  rw [Nat.factorization_mul hp.ne_zero hb_ne, Finsupp.add_apply,
    hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnpb]

private lemma factorization_add_eq_min_of_ne {a b p : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a.factorization p ≠ b.factorization p) :
    (a + b).factorization p = min (a.factorization p) (b.factorization p) := by
  have aux : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → x.factorization p < y.factorization p →
      (x + y).factorization p = x.factorization p := by
    intro x y hx hy hlt
    set k := x.factorization p
    have hxy : x + y ≠ 0 := by omega
    have hkx : p ^ k ∣ x := Nat.ordProj_dvd x p
    have hk1y : p ^ (k + 1) ∣ y :=
      (Nat.pow_dvd_pow p (Nat.succ_le_of_lt hlt)).trans (Nat.ordProj_dvd y p)
    have hky : p ^ k ∣ y := (Nat.pow_dvd_pow p (Nat.le_succ k)).trans hk1y
    have hkxy : p ^ k ∣ x + y := dvd_add hkx hky
    have hle : k ≤ (x + y).factorization p := (hp.pow_dvd_iff_le_factorization hxy).mp hkxy
    have hnot : ¬ k + 1 ≤ (x + y).factorization p := by
      intro hge
      have hk1xy : p ^ (k + 1) ∣ x + y := (hp.pow_dvd_iff_le_factorization hxy).mpr hge
      have hk1x : p ^ (k + 1) ∣ x := (Nat.dvd_add_left hk1y).mp hk1xy
      have hbad : k + 1 ≤ x.factorization p := (hp.pow_dvd_iff_le_factorization hx).mp hk1x
      omega
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]
    exact aux a b ha hb hlt
  · rw [min_eq_right hgt.le, add_comm]
    exact aux b a hb ha hgt

private lemma odd_prime_factorization_D_eq_one {D : ℕ} (hD : IsNegFundDisc D)
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hpD : p ∣ D) :
    D.factorization p = 1 := by
  have hle : multiplicity p D ≤ 1 := by
    simpa only [Nat.padicValNat_def] using
      (mem_ringOfIntegers_iff hD).2.2.1 p hp hp_odd
  rw [Nat.factorization_def D hp]
  have hge : 1 ≤ multiplicity p D := by
    rw [← Nat.factorization_def D hp]
    exact (hp.pow_dvd_iff_le_factorization hD.1.ne').mp (by simpa using hpD)
  omega

private lemma datum_component_q_ne_zero_and_gcd {D : ℕ} [hD_fact : Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
    (y : ℕ) (α : NumberField.RingOfIntegers (ImagQuadField D)) (w q : ℤ)
    (ha_prim : IsPrimitiveIdeal a)
    (hy_def : y = idealNorm a)
    (hy_gt : 1 < y)
    (hα_eq : (α : ImagQuadField D) = ImagQuadField.mkHalf D (w : ℚ) (q : ℚ))
    (hα_span : Ideal.span {α} = a ^ 3)
    (hnorm : w ^ 2 + (D : ℤ) * q ^ 2 = 4 * (y : ℤ) ^ 3) :
    q ≠ 0 ∧
    Nat.gcd y q.natAbs = (∏ p ∈ (Nat.gcd y D).primeFactors, p) ∧
    Squarefree (Nat.gcd y q.natAbs) ∧
    Nat.gcd y q.natAbs ∣ D ∧
    Nat.gcd (Nat.gcd y q.natAbs) (y / Nat.gcd y q.natAbs) = 1 ∧
    Nat.gcd (Nat.gcd y q.natAbs) (q.natAbs / Nat.gcd y q.natAbs) = 1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ y →
      (¬ p ∣ D → q.natAbs.factorization p = 0) ∧
      (p ∣ D → y.factorization p = 1 ∧ q.natAbs.factorization p = 1)) := by
  have hD : IsNegFundDisc D := hD_fact.out
  have hD_ne : D ≠ 0 := hD.1.ne'
  have hy_ne : y ≠ 0 := by omega
  have ha_norm_ne : idealNorm a ≠ 0 := by omega
  -- Helper: if p ∣ D and p ∣ y, then y.factorization p = 1
  have hy_ram : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ D → y.factorization p = 1 := by
    intro p hp hpy hpD
    rw [hy_def] at hpy ⊢
    exact ramified_norm_factorization_eq_one ha_prim ha_norm_ne hp hpD hpy
  -- Step 1: Prove q ≠ 0
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0] at hnorm hα_eq
    have hw2 : w ^ 2 = 4 * (y : ℤ) ^ 3 := by linarith
    have hw_even : 2 ∣ w := by
      have h2w2 : (2 : ℤ) ∣ w ^ 2 := ⟨2 * (y : ℤ) ^ 3, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow h2w2
    rcases hw_even with ⟨w', rfl⟩
    set m : ℕ := w'.natAbs
    have hm2_int : (m : ℤ) ^ 2 = (y : ℤ) ^ 3 := by
      have h1 : (w'.natAbs : ℤ) ^ 2 = w' ^ 2 := Int.natAbs_sq w'
      linarith
    have hm2 : m ^ 2 = y ^ 3 := by exact_mod_cast hm2_int
    have hm_gt : 1 < m := by
      by_contra hle
      have hm1 : m ≤ 1 := Nat.le_of_not_lt hle
      have hm2_le : m ^ 2 ≤ 1 := by nlinarith
      have hy3_gt : 1 < y ^ 3 := by
        have hy2 : 2 ≤ y := hy_gt
        have hysq : 4 ≤ y ^ 2 := by nlinarith
        nlinarith
      omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hpy : p ∣ y := hp.dvd_of_dvd_pow (by rw [← hm2]; exact dvd_pow hpm (by norm_num))
    by_cases hpD : p ∣ D
    · have hyv : y.factorization p = 1 := hy_ram p hp hpy hpD
      have h1 : (m ^ 2).factorization p = (y ^ 3).factorization p := by rw [hm2]
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hyv] at h1
      omega
    · have hα_eq_w' : α = (w' : NumberField.RingOfIntegers (ImagQuadField D)) := by
        apply Subtype.ext
        change (α : ImagQuadField D) =
          ((w' : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D)
        rw [hα_eq]
        have hcoe : ((w' : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
            (w' : ImagQuadField D) := by simp
        rw [hcoe, imagQuad_intCast_eq w']
        ext
        · simp [ImagQuadField.mkHalf]
        · simp [ImagQuadField.mkHalf]
      have hpw' : (p : ℤ) ∣ w' := Int.natCast_dvd.mpr hpm
      rcases hpw' with ⟨k, hk⟩
      have hα_mem : α ∈ Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} := by
        rw [Ideal.mem_span_singleton]
        refine ⟨(k : NumberField.RingOfIntegers (ImagQuadField D)), ?_⟩
        rw [hα_eq_w', hk]
        push_cast
        rfl
      have hle : a ^ 3 ≤ Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} := by
        rw [← hα_span]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem)
      exact unramified_not_cube_le_span_prime ha_prim hp hpD hle
  -- Step 2: Natural-number norm equation W^2 + D * Q^2 = 4 * y^3
  set Q : ℕ := q.natAbs
  set W : ℕ := w.natAbs
  have hQ_ne : Q ≠ 0 := Int.natAbs_ne_zero.mpr hq_ne
  have hnorm_nat : W ^ 2 + D * Q ^ 2 = 4 * y ^ 3 := by
    have h1 : ((W ^ 2 + D * Q ^ 2 : ℕ) : ℤ) = ((4 * y ^ 3 : ℕ) : ℤ) := by
      push_cast
      rw [Int.natAbs_sq, Int.natAbs_sq]
      exact hnorm
    exact_mod_cast h1
  -- Step 3: Primewise factorization characterization for p ∣ y
  have hprimewise : ∀ p : ℕ, Nat.Prime p → p ∣ y →
      (¬ p ∣ D → Q.factorization p = 0) ∧
      (p ∣ D → y.factorization p = 1 ∧ Q.factorization p = 1) := by
    intro p hp hpy
    constructor
    · -- Unramified case: ¬ p ∣ D → Q.factorization p = 0
      intro hpD
      by_contra hQfac_ne
      have hpQ : p ∣ Q := hp.dvd_iff_one_le_factorization hQ_ne |>.mpr (Nat.pos_of_ne_zero hQfac_ne)
      have hpq : (p : ℤ) ∣ q := Int.natCast_dvd.mpr hpQ
      rcases hpq with ⟨q', hq'⟩
      -- Show (p : ℤ) ∣ w
      have hpw : (p : ℤ) ∣ w := by
        have hpW : p ∣ W := by
          have hpW2 : p ∣ W ^ 2 := by
            have h1 : p ∣ 4 * y ^ 3 := dvd_mul_of_dvd_right (dvd_pow hpy (by norm_num)) 4
            have h2 : p ∣ D * Q ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpQ (by norm_num)) D
            exact (Nat.dvd_add_left h2).mp (hnorm_nat ▸ h1)
          exact hp.dvd_of_dvd_pow hpW2
        exact Int.natCast_dvd.mpr hpW
      rcases hpw with ⟨w', hw'⟩
      -- Show w' ≡ D * q' [ZMOD 2]
      have hcong : w' ≡ (D : ℤ) * q' [ZMOD 2] := by
        by_cases hp2 : p = 2
        · subst hp2
          have hDmod4 : D % 4 = 3 := by
            rcases hD.2 with ⟨_, h3⟩ | ⟨h4D, _, _⟩
            · exact h3
            · exfalso
              exact hpD (dvd_trans (by norm_num : 2 ∣ 4) h4D)
          have heq4 : w' ^ 2 + (D : ℤ) * q' ^ 2 = (y : ℤ) ^ 3 := by
            rw [hw', hq'] at hnorm
            have hnorm' : 4 * (w' ^ 2 + (D : ℤ) * q' ^ 2) = 4 * (y : ℤ) ^ 3 := by
              push_cast at hnorm
              linarith
            omega
          have hy2 : (2 : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hpy
          rcases hy2 with ⟨y', hy'⟩
          rw [hy'] at heq4
          rw [Int.ModEq]
          have hDmod2 : (D : ℤ) % 2 = 1 := by omega
          have h1 : (w' ^ 2 + (D : ℤ) * q' ^ 2) % 2 = 0 := by
            rw [heq4]
            have hpow : (2 * y') ^ 3 = 2 * (4 * y' ^ 3) := by ring
            rw [hpow]
            omega
          have hw'sq : w' ^ 2 % 2 = w' % 2 := by
            have := Int.emod_nonneg w' (by norm_num : (2 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos w' (by norm_num : (0 : ℤ) < 2)
            rw [sq, Int.mul_emod]
            rcases (by omega : w' % 2 = 0 ∨ w' % 2 = 1) with h | h <;> simp [h]
          have hq'sq : q' ^ 2 % 2 = q' % 2 := by
            have := Int.emod_nonneg q' (by norm_num : (2 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos q' (by norm_num : (0 : ℤ) < 2)
            rw [sq, Int.mul_emod]
            rcases (by omega : q' % 2 = 0 ∨ q' % 2 = 1) with h | h <;> simp [h]
          rw [Int.add_emod, Int.mul_emod, hw'sq, hq'sq, hDmod2] at h1
          rw [Int.mul_emod, hDmod2]
          omega
        · -- p odd: use integrality of α directly
          have hα_int : ImagQuadField.mkHalf D (w : ℚ) (q : ℚ) ∈
              integralClosure ℤ (ImagQuadField D) := by
            rw [← hα_eq]
            exact α.2
          obtain ⟨a₀, b₀, ha₀, hb₀, hab⟩ := (mem_ringOfIntegers_iff hD).1 (w : ℚ) (q : ℚ) |>.mp hα_int
          have hwa : w = a₀ := Int.cast_injective ha₀
          have hqb : q = b₀ := Int.cast_injective hb₀
          rw [← hwa, ← hqb, hw', hq'] at hab
          have hp_odd : (p : ℤ) % 2 = 1 := by
            have h := hp.eq_two_or_odd.resolve_left hp2
            omega
          rw [Int.ModEq] at hab ⊢
          rw [Int.mul_emod, ← mul_assoc, mul_comm (D : ℤ) (p : ℤ), mul_assoc, Int.mul_emod] at hab
          rw [hp_odd] at hab
          have hsub : ((p : ℤ) * w' - (D : ℤ) * ((p : ℤ) * q')) % 2 = 0 := by
            have h1 := Int.ModEq.sub_right ((D : ℤ) * ((p : ℤ) * q'))
              (show (p : ℤ) * w' ≡ (D : ℤ) * ((p : ℤ) * q') [ZMOD 2] from by
                rw [Int.ModEq, Int.mul_emod, ← mul_assoc, mul_comm (D : ℤ) (p : ℤ), mul_assoc,
                  Int.mul_emod, hp_odd]
                exact hab)
            simpa [Int.ModEq] using h1
          have hfac : (p : ℤ) * (w' - (D : ℤ) * q') = (p : ℤ) * w' - (D : ℤ) * ((p : ℤ) * q') := by
            ring
          rw [← hfac, Int.mul_emod, hp_odd] at hsub
          omega
      -- Construct β = α / p ∈ 𝓞_{K_{-D}}
      have hβ_mem : ImagQuadField.mkHalf D (w' : ℚ) (q' : ℚ) ∈
          integralClosure ℤ (ImagQuadField D) :=
        (mem_ringOfIntegers_iff hD).1 (w' : ℚ) (q' : ℚ) |>.mpr ⟨w', q', rfl, rfl, hcong⟩
      let β : NumberField.RingOfIntegers (ImagQuadField D) :=
        ⟨ImagQuadField.mkHalf D (w' : ℚ) (q' : ℚ), hβ_mem⟩
      have hα_mul : α = (p : NumberField.RingOfIntegers (ImagQuadField D)) * β := by
        apply Subtype.ext
        change (α : ImagQuadField D) =
          ((p : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) *
            ImagQuadField.mkHalf D (w' : ℚ) (q' : ℚ)
        rw [hα_eq, hw', hq']
        have hcoe : ((p : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
            (p : ImagQuadField D) := by simp
        rw [hcoe, imagQuad_natCast_eq p]
        ext
        · simp [ImagQuadField.mkHalf]; ring
        · simp [ImagQuadField.mkHalf]; ring
      have hα_mem : α ∈ Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} :=
        Ideal.mem_span_singleton.mpr ⟨β, hα_mul⟩
      have hle : a ^ 3 ≤ Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} := by
        rw [← hα_span]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem)
      exact unramified_not_cube_le_span_prime ha_prim hp hpD hle
    · -- Ramified case: p ∣ D → y.factorization p = 1 ∧ Q.factorization p = 1
      intro hpD
      have hyv : y.factorization p = 1 := hy_ram p hp hpy hpD
      refine ⟨hyv, ?_⟩
      by_cases hp2 : p = 2
      · -- p = 2, 2 ∣ D
        subst hp2
        have h4D : 4 ∣ D ∧ Squarefree (D / 4) ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2) := by
          rcases hD.2 with ⟨_, h3⟩ | h
          · omega
          · exact h
        set d₀ : ℕ := D / 4
        have hDd0 : D = 4 * d₀ := (Nat.mul_div_cancel' h4D.1).symm
        have hd0_ne : d₀ ≠ 0 := by omega
        have hW_even : 2 ∣ W := by
          have h2W2 : 2 ∣ W ^ 2 := by
            have h1 : 2 ∣ 4 * y ^ 3 := ⟨2 * y ^ 3, by ring⟩
            have h2 : 2 ∣ D * Q ^ 2 := dvd_mul_of_dvd_left hpD (Q ^ 2)
            exact (Nat.dvd_add_left h2).mp (hnorm_nat ▸ h1)
          exact Nat.prime_two.dvd_of_dvd_pow h2W2
        rcases hW_even with ⟨W', hW'⟩
        have heq_d0 : W' ^ 2 + d₀ * Q ^ 2 = y ^ 3 := by
          rw [hW', hDd0] at hnorm_nat
          linarith
        have hy3_v2 : (y ^ 3).factorization 2 = 3 := by
          simp [Nat.factorization_pow, hyv]
        rcases h4D.2.2 with hd1 | hd2
        · -- d₀ % 4 = 1
          have hd0_v2 : d₀.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by omega)
          by_contra hQne1
          have hQ0_or_ge2 : Q.factorization 2 = 0 ∨ 2 ≤ Q.factorization 2 := by omega
          rcases hQ0_or_ge2 with hQ0 | hQge2
          · -- Q.factorization 2 = 0 → Q odd → W'^2 + d₀ Q^2 ≡ W'^2 + 1 (mod 4), contradicts 4 ∣ y^3
            have hQ_odd : ¬ 2 ∣ Q := by
              intro h2Q
              have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hQ_ne).mp h2Q
              omega
            have h4y3 : 4 ∣ y ^ 3 := by
              have h2y : 2 ∣ y := hpy
              rcases h2y with ⟨y', hy'⟩
              exact ⟨2 * y' ^ 3, by rw [hy']; ring⟩
            have hmod4 : (W' ^ 2 + d₀ * Q ^ 2) % 4 = 0 := by
              rw [heq_d0]
              exact Nat.mod_eq_zero_of_dvd h4y3
            have hW'sq : W' ^ 2 % 4 = 0 ∨ W' ^ 2 % 4 = 1 := by
              have h := Nat.mod_lt W' (by norm_num : 0 < 4)
              rw [sq, Nat.mul_mod]
              rcases (by omega : W' % 4 = 0 ∨ W' % 4 = 1 ∨ W' % 4 = 2 ∨ W' % 4 = 3) with
                h | h | h | h <;> simp [h]
            have hQsq : Q ^ 2 % 4 = 1 := by
              have h := Nat.mod_lt Q (by norm_num : 0 < 4)
              have hodd : Q % 2 = 1 := by omega
              rw [sq, Nat.mul_mod]
              rcases (by omega : Q % 4 = 1 ∨ Q % 4 = 3) with h | h <;> simp [h]
            rw [Nat.add_mod, Nat.mul_mod, hd1, hQsq] at hmod4
            rcases hW'sq with h0 | h1 <;> omega
          · -- 2 ≤ Q.factorization 2 → 16 ∣ d₀ * Q ^ 2
            have h16Q : 2 ^ 4 ∣ d₀ * Q ^ 2 := by
              have h4Q : 2 ^ 2 ∣ Q := (Nat.prime_two.pow_dvd_iff_le_factorization hQ_ne).mpr hQge2
              have h16Q2 : 2 ^ 4 ∣ Q ^ 2 := by
                have := pow_dvd_pow_of_dvd h4Q 2
                simpa [← pow_mul] using this
              exact dvd_mul_of_dvd_right h16Q2 d₀
            have h8y3 : 2 ^ 3 ∣ y ^ 3 :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 3 hy_ne)).mpr (by omega)
            have hnot16y3 : ¬ 2 ^ 4 ∣ y ^ 3 := by
              intro h16
              have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 3 hy_ne)).mp h16
              omega
            have hW'_ne : W' ≠ 0 := by
              intro h0
              rw [h0] at heq_d0
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at heq_d0
              exact hnot16y3 (heq_d0 ▸ h16Q)
            have h8W'2 : 2 ^ 3 ∣ W' ^ 2 := by
              have h8dQ : 2 ^ 3 ∣ d₀ * Q ^ 2 := (Nat.pow_dvd_pow 2 (by norm_num)).trans h16Q
              exact (Nat.dvd_add_left h8dQ).mp (heq_d0.symm ▸ h8y3)
            have hnot16W'2 : ¬ 2 ^ 4 ∣ W' ^ 2 := by
              intro h16W'2
              exact hnot16y3 (heq_d0 ▸ dvd_add h16W'2 h16Q)
            have hge3 : 3 ≤ (W' ^ 2).factorization 2 :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 2 hW'_ne)).mp h8W'2
            have hlt4 : ¬ 4 ≤ (W' ^ 2).factorization 2 := fun h =>
              hnot16W'2 ((Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero 2 hW'_ne)).mpr h)
            simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hge3 hlt4
            omega
        · -- d₀ % 4 = 2 → d₀.factorization 2 = 1
          have hd0_v2 : d₀.factorization 2 = 1 := by
            have h2D : padicValNat 2 D = 3 := (mem_ringOfIntegers_iff hD).2.2.2.2.2.2 d₀ hDd0 hd2
            have hDfac : D.factorization 2 = 3 := by
              rw [Nat.factorization_def D Nat.prime_two]
              simpa only [Nat.padicValNat_def] using h2D
            rw [hDd0, Nat.factorization_mul (by norm_num) hd0_ne, Finsupp.add_apply] at hDfac
            have h4fac : (4 : ℕ).factorization 2 = 2 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                smul_eq_mul, Nat.prime_two.factorization_self]
            omega
          have hdQ_ne : d₀ * Q ^ 2 ≠ 0 := mul_ne_zero hd0_ne (pow_ne_zero 2 hQ_ne)
          have hdQ_v2 : (d₀ * Q ^ 2).factorization 2 = 1 + 2 * Q.factorization 2 := by
            rw [Nat.factorization_mul hd0_ne (pow_ne_zero 2 hQ_ne), Finsupp.add_apply, hd0_v2,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          by_cases hW'0 : W' = 0
          · rw [hW'0] at heq_d0
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at heq_d0
            have h := congrArg (fun n => n.factorization 2) heq_d0
            rw [hdQ_v2, hy3_v2] at h
            omega
          · have hW'2_ne : W' ^ 2 ≠ 0 := pow_ne_zero 2 hW'0
            have hW'2_v2 : (W' ^ 2).factorization 2 = 2 * W'.factorization 2 := by
              simp [Nat.factorization_pow]
            have hne : (W' ^ 2).factorization 2 ≠ (d₀ * Q ^ 2).factorization 2 := by
              rw [hW'2_v2, hdQ_v2]
              omega
            have hmin := factorization_add_eq_min_of_ne Nat.prime_two hW'2_ne hdQ_ne hne
            rw [heq_d0, hy3_v2, hW'2_v2, hdQ_v2] at hmin
            omega
      · -- Odd prime p ∣ D
        have hp_odd : Odd p := hp.odd_of_ne_two hp2
        have hD_vp : D.factorization p = 1 := odd_prime_factorization_D_eq_one hD hp hp_odd hpD
        have h4_vp : (4 : ℕ).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by
            intro h4
            have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
            have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
            exact hp2 this)
        have h4y3_vp : (4 * y ^ 3).factorization p = 3 := by
          rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 3 hy_ne), Finsupp.add_apply,
            h4_vp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hyv]
        have hDQ_ne : D * Q ^ 2 ≠ 0 := mul_ne_zero hD_ne (pow_ne_zero 2 hQ_ne)
        have hDQ_vp : (D * Q ^ 2).factorization p = 1 + 2 * Q.factorization p := by
          rw [Nat.factorization_mul hD_ne (pow_ne_zero 2 hQ_ne), Finsupp.add_apply, hD_vp,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hW0 : W = 0
        · rw [hW0] at hnorm_nat
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hnorm_nat
          have h := congrArg (fun n => n.factorization p) hnorm_nat
          rw [hDQ_vp, h4y3_vp] at h
          omega
        · have hW2_ne : W ^ 2 ≠ 0 := pow_ne_zero 2 hW0
          have hW2_vp : (W ^ 2).factorization p = 2 * W.factorization p := by
            simp [Nat.factorization_pow]
          have hne : (W ^ 2).factorization p ≠ (D * Q ^ 2).factorization p := by
            rw [hW2_vp, hDQ_vp]
            omega
          have hmin := factorization_add_eq_min_of_ne hp hW2_ne hDQ_ne hne
          rw [hnorm_nat, h4y3_vp, hW2_vp, hDQ_vp] at hmin
          omega
  -- Step 4: Deduce all gcd consequences from hq_ne and hprimewise
  set g : ℕ := Nat.gcd y Q
  have hg_ne : g ≠ 0 := Nat.gcd_ne_zero_left hy_ne
  have hgyD_ne : Nat.gcd y D ≠ 0 := Nat.gcd_ne_zero_left hy_ne
  have hg_fac : ∀ p : ℕ, g.factorization p = if p.Prime ∧ p ∣ y ∧ p ∣ D then 1 else 0 := by
    intro p
    rw [Nat.factorization_gcd hy_ne hQ_ne, Finsupp.inf_apply]
    by_cases hp : p.Prime
    · by_cases hpy : p ∣ y
      · by_cases hpD : p ∣ D
        · have ⟨h1, h2⟩ := (hprimewise p hp hpy).2 hpD
          simp [hp, hpy, hpD, h1, h2]
        · have h0 := (hprimewise p hp hpy).1 hpD
          simp [hp, hpy, hpD, h0]
      · have h0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
        simp [hp, hpy, h0]
    · have h0 : y.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime y hp
      simp [hp, h0]
  have hg_pf : g.primeFactors = (Nat.gcd y D).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hg_ne, Nat.mem_primeFactors_of_ne_zero hgyD_ne,
      Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hp, hpy, hpQ⟩
      refine ⟨hp, hpy, ?_⟩
      by_contra hpD
      have h0 := (hprimewise p hp hpy).1 hpD
      have h1 := (hp.dvd_iff_one_le_factorization hQ_ne).mp hpQ
      omega
    · rintro ⟨hp, hpy, hpD⟩
      refine ⟨hp, hpy, (hp.dvd_iff_one_le_factorization hQ_ne).mpr ?_⟩
      have h1 := ((hprimewise p hp hpy).2 hpD).2
      omega
  have hg_eq_prod : g = ∏ p ∈ (Nat.gcd y D).primeFactors, p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hg_ne]
    rw [Finsupp.prod, Nat.support_factorization, hg_pf]
    refine Finset.prod_congr rfl ?_
    intro p hp_mem
    rw [Nat.mem_primeFactors_of_ne_zero hgyD_ne, Nat.dvd_gcd_iff] at hp_mem
    rw [hg_fac p, if_pos hp_mem, pow_one]
  have hg_sqfree : Squarefree g := by
    rw [Nat.squarefree_iff_factorization_le_one hg_ne]
    intro p
    rw [hg_fac p]
    split_ifs <;> omega
  have hg_dvd_D : g ∣ D := by
    rw [← Nat.factorization_le_iff_dvd hg_ne hD_ne]
    intro p
    rw [hg_fac p]
    split_ifs with h
    · exact (h.1.dvd_iff_one_le_factorization hD_ne).mp h.2.2
    · exact Nat.zero_le _
  have hgcd_y : Nat.gcd g (y / g) = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpg : p ∣ g := dvd_trans hpdvd (Nat.gcd_dvd_left g (y / g))
    have hpyg : p ∣ y / g := dvd_trans hpdvd (Nat.gcd_dvd_right g (y / g))
    have hpy : p ∣ y := dvd_trans hpg (Nat.gcd_dvd_left y Q)
    have hpD : p ∣ D := dvd_trans hpg hg_dvd_D
    have hp2y : p ^ 2 ∣ y := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left y Q), sq]
      exact mul_dvd_mul hpg hpyg
    have h2le : 2 ≤ y.factorization p := (hp.pow_dvd_iff_le_factorization hy_ne).mp hp2y
    have h1 := (hprimewise p hp hpy).2 hpD |>.1
    omega
  have hgcd_Q : Nat.gcd g (Q / g) = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpg : p ∣ g := dvd_trans hpdvd (Nat.gcd_dvd_left g (Q / g))
    have hpQg : p ∣ Q / g := dvd_trans hpdvd (Nat.gcd_dvd_right g (Q / g))
    have hpy : p ∣ y := dvd_trans hpg (Nat.gcd_dvd_left y Q)
    have hpD : p ∣ D := dvd_trans hpg hg_dvd_D
    have hp2Q : p ^ 2 ∣ Q := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right y Q), sq]
      exact mul_dvd_mul hpg hpQg
    have h2le : 2 ≤ Q.factorization p := (hp.pow_dvd_iff_le_factorization hQ_ne).mp hp2Q
    have h1 := (hprimewise p hp hpy).2 hpD |>.2
    omega
  exact ⟨hq_ne, hg_eq_prod, hg_sqfree, hg_dvd_D, hgcd_y, hgcd_Q, hprimewise⟩

theorem datum_q_ne_zero_and_gcd {pair : Rank2Pair} (d : Rank2Datum pair) (i : Fin 3) :
    d.qF i ≠ 0 ∧
    Nat.gcd (d.yF i) (d.qF i).natAbs =
      (∏ p ∈ (Nat.gcd (d.yF i) pair.D).primeFactors, p) ∧
    Squarefree (Nat.gcd (d.yF i) (d.qF i).natAbs) ∧
    Nat.gcd (d.yF i) (d.qF i).natAbs ∣ pair.D ∧
    Nat.gcd (Nat.gcd (d.yF i) (d.qF i).natAbs)
      (d.yF i / Nat.gcd (d.yF i) (d.qF i).natAbs) = 1 ∧
    Nat.gcd (Nat.gcd (d.yF i) (d.qF i).natAbs)
      ((d.qF i).natAbs / Nat.gcd (d.yF i) (d.qF i).natAbs) = 1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ d.yF i →
      (¬ p ∣ pair.D → (d.qF i).natAbs.factorization p = 0) ∧
      (p ∣ pair.D →
        (d.yF i).factorization p = 1 ∧ (d.qF i).natAbs.factorization p = 1)) := by
  have hnorms := (datum_syzygy_and_norms d).2.1.2.1
  fin_cases i
  · exact datum_component_q_ne_zero_and_gcd d.a2 d.y2 d.alpha2 d.w2 d.q2
      d.ha2_prim d.hy2_def d.hy2_gt d.halpha2_eq d.halpha2_span hnorms.1
  · exact datum_component_q_ne_zero_and_gcd d.a3 d.y3 d.alpha3 d.w3 d.q3
      d.ha3_prim d.hy3_def d.hy3_gt d.halpha3_eq d.halpha3_span hnorms.2.1
  · exact datum_component_q_ne_zero_and_gcd d.a4 d.y4 d.alpha4 d.w4 d.q4
      d.ha4_prim d.hy4_def d.hy4_gt d.halpha4_eq d.halpha4_span hnorms.2.2

end Cl3SecondMoment
end
