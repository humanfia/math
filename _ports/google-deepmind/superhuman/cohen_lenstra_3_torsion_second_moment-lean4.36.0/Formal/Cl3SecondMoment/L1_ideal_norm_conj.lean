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
import Formal.Cl3SecondMoment.L1_ring_of_integers

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma imagQuadNatCast_eq' {D : ℕ} (n : ℕ) :
    (n : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp <;> rfl

private lemma ringOfIntegers_val_natCast {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D))).1 = (n : ImagQuadField D) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact congrArg (· + 1) ih

private lemma conjIdeal_conjIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (conjIdeal a) = a := by
  unfold conjIdeal
  rw [Ideal.map_map]
  have h : (conjAut D).toRingHom.comp (conjAut D).toRingHom = RingHom.id _ := by
    refine RingHom.ext fun x => Subtype.ext ?_
    exact star_star x.1
  rw [h, Ideal.map_id]

private lemma conjIdeal_span_nat {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    conjIdeal (Ideal.span {(n : NumberField.RingOfIntegers (ImagQuadField D))}) =
      Ideal.span {(n : NumberField.RingOfIntegers (ImagQuadField D))} := by
  unfold conjIdeal
  rw [Ideal.map_span, Set.image_singleton]
  simp [map_natCast]

private lemma conjIdeal_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (a * b) = conjIdeal a * conjIdeal b :=
  Ideal.map_mul (conjAut D).toRingHom a b

private lemma idealNorm_conjIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm (conjIdeal a) = idealNorm a := by
  unfold idealNorm
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  have e := Ideal.quotientEquiv a (conjIdeal a) (conjAut D) rfl
  exact (Nat.card_congr e.toEquiv).symm

private lemma algebra_norm_imagQuad {D : ℕ} [Fact (IsNegFundDisc D)] (z : ImagQuadField D) :
    Algebra.norm ℚ z = ImagQuadField.quadNorm z := by
  let e : ImagQuadField D ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun w => ![w.re, w.im]
      invFun := fun v => ⟨v 0, v 1⟩
      left_inv := fun w => by ext <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let b : Module.Basis (Fin 2) ℚ (ImagQuadField D) := (Pi.basisFun ℚ (Fin 2)).map e.symm
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = ⟨1, 0⟩ := by
    simp [b, e]
  have hb1 : b 1 = ⟨0, 1⟩ := by
    simp [b, e]
  have hrepr : ∀ w i, b.repr w i = e w i := by
    intro w i
    simp [b]
  have hlmul : ∀ w, (Algebra.lmul ℚ (ImagQuadField D) z) w = z * w := fun _ => rfl
  simp only [LinearMap.toMatrix_apply, hlmul, hb0, hb1, hrepr]
  change (z * ⟨1, 0⟩).re * (z * ⟨0, 1⟩).im - (z * ⟨0, 1⟩).re * (z * ⟨1, 0⟩).im =
    ImagQuadField.quadNorm z
  simp [ImagQuadField.quadNorm]
  ring

private lemma idealNorm_span_singleton {D : ℕ} [Fact (IsNegFundDisc D)]
    (α : NumberField.RingOfIntegers (ImagQuadField D)) :
    (idealNorm (Ideal.span {α}) : ℚ) = ImagQuadField.quadNorm α.1 := by
  have h1 : idealNorm (Ideal.span {α}) = Int.natAbs (Algebra.norm ℤ α) :=
    Ideal.absNorm_span_singleton α
  have h2 : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ α.1 :=
    Algebra.coe_norm_int α
  have h3 : Algebra.norm ℚ α.1 = ImagQuadField.quadNorm α.1 :=
    algebra_norm_imagQuad α.1
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Fact.out : IsNegFundDisc D).1
  have hnonneg : (0 : ℚ) ≤ ImagQuadField.quadNorm α.1 := by
    unfold ImagQuadField.quadNorm
    positivity
  have hznonneg : (0 : ℤ) ≤ Algebra.norm ℤ α := by
    have : (0 : ℚ) ≤ (Algebra.norm ℤ α : ℚ) := by rw [h2, h3]; exact hnonneg
    exact_mod_cast this
  rw [h1, ← h3, ← h2, ← Int.cast_natCast, Int.natAbs_of_nonneg hznonneg]

private lemma mul_conjAut_eq_idealNorm {D : ℕ} [Fact (IsNegFundDisc D)]
    (α : NumberField.RingOfIntegers (ImagQuadField D)) :
    α * conjAut D α = (idealNorm (Ideal.span {α}) : NumberField.RingOfIntegers (ImagQuadField D)) := by
  apply Subtype.ext
  change α.1 * (conjAut D α).1 =
    ((idealNorm (Ideal.span {α}) : NumberField.RingOfIntegers (ImagQuadField D))).1
  rw [ringOfIntegers_val_natCast, imagQuadNatCast_eq', idealNorm_span_singleton]
  ext
  · change (α.1 * ImagQuadField.conj α.1).re = ImagQuadField.quadNorm α.1
    simp [ImagQuadField.conj, ImagQuadField.quadNorm]
    ring
  · change (α.1 * ImagQuadField.conj α.1).im = 0
    simp [ImagQuadField.conj]
    ring

private lemma idealNorm_span_nat {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    idealNorm (Ideal.span {(n : NumberField.RingOfIntegers (ImagQuadField D))}) = n ^ 2 := by
  have h := idealNorm_span_singleton (n : NumberField.RingOfIntegers (ImagQuadField D))
  rw [ringOfIntegers_val_natCast, imagQuadNatCast_eq'] at h
  simp only [ImagQuadField.quadNorm, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
  exact_mod_cast h

private lemma isMaximal_of_idealNorm_prime {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} {p : ℕ}
    (hp : Nat.Prime p) (hI : idealNorm I = p) : I.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I h1 isUnit_one
    rw [htop] at hI
    have h1' : idealNorm (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = 1 :=
      Ideal.absNorm_top
    have : p = 1 := hI.symm.trans h1'
    exact hp.ne_one this
  · intro J x hIJ hxI hxJ
    have hJ_dvd : J ∣ I := Ideal.dvd_iff_le.mpr hIJ
    rcases hJ_dvd with ⟨K, hIJK⟩
    have hnorm : idealNorm I = idealNorm J * idealNorm K := by
      rw [hIJK]
      exact map_mul Ideal.absNorm J K
    rw [hI] at hnorm
    have hdvd : idealNorm J ∣ p := ⟨idealNorm K, hnorm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hJ1 | hJp
    · have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJ1
      rw [hJtop]
      trivial
    · have hK1 : idealNorm K = 1 := by
        rw [hJp] at hnorm
        exact mul_left_cancel₀ hp.ne_zero (by linarith)
      have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hK1
      rw [hKtop, Ideal.mul_top] at hIJK
      rw [hIJK] at hxI
      exact absurd hxJ hxI

private lemma exists_prime_mem_of_isPrime {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP_ne : P ≠ ⊥) (hP : P.IsPrime) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P := by
  have hmem : (idealNorm P : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P :=
    Ideal.absNorm_mem P
  have hne0 : idealNorm P ≠ 0 := by
    intro h0
    exact hP_ne (Ideal.absNorm_eq_zero_iff.mp h0)
  have hne1 : idealNorm P ≠ 1 := by
    intro h1
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hgt1 : 1 < idealNorm P := by omega
  suffices ∀ n : ℕ, 1 < n → (n : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P →
      ∃ p : ℕ, Nat.Prime p ∧ (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ P from
    this (idealNorm P) hgt1 hmem
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hmemn
    by_cases hnp : Nat.Prime n
    · exact ⟨n, hnp, hmemn⟩
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      rcases hqn with ⟨m, rfl⟩
      have hm_gt1 : 1 < m := by
        by_contra hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl
        · simp at hn
        · simp at hnp; exact hnp hq
      have hm_lt : m < q * m := by nlinarith [hq.one_lt]
      rw [Nat.cast_mul] at hmemn
      rcases hP.mem_or_mem hmemn with hqP | hmP
      · exact ⟨q, hq, hqP⟩
      · exact ih m hm_lt hm_gt1 hmP

private lemma prime_mul_conj_eq_norm {D : ℕ} [Fact (IsNegFundDisc D)]
    {P : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hP_ne : P ≠ ⊥) (hP : P.IsPrime) :
    P * conjIdeal P =
      Ideal.span {(idealNorm P : NumberField.RingOfIntegers (ImagQuadField D))} := by
  obtain ⟨p, hp, hpP⟩ := exists_prime_mem_of_isPrime hP_ne hP
  set pO : Ideal (NumberField.RingOfIntegers (ImagQuadField D)) :=
    Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))}
  have hpO_le : pO ≤ P := by rw [Ideal.span_singleton_le_iff_mem]; exact hpP
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hpO_le
  have hnorm_pO : idealNorm pO = p ^ 2 := idealNorm_span_nat p
  have hnorm_mul : p ^ 2 = idealNorm P * idealNorm Q := by
    rw [← hnorm_pO, hQ]
    exact map_mul Ideal.absNorm P Q
  have hdvd : idealNorm P ∣ p ^ 2 := ⟨idealNorm Q, hnorm_mul⟩
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hP_ne1 : idealNorm P ≠ 1 := fun h1 => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hk_cases : k = 1 ∨ k = 2 := by
    have hk_ne0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk_eq
      exact hP_ne1 hk_eq
    omega
  rcases hk_cases with rfl | rfl
  · -- Case N(P) = p
    simp only [pow_one] at hk_eq
    have hQ_norm : idealNorm Q = p := by
      rw [hk_eq, sq] at hnorm_mul
      exact (mul_left_cancel₀ hp.ne_zero hnorm_mul).symm
    have hP_max : P.IsMaximal := isMaximal_of_idealNorm_prime hp hk_eq
    have hQ_max : Q.IsMaximal := isMaximal_of_idealNorm_prime hp hQ_norm
    have hQ_prime : Q.IsPrime := hQ_max.isPrime
    have hcP_max : (conjIdeal P).IsMaximal :=
      isMaximal_of_idealNorm_prime hp (by rw [idealNorm_conjIdeal, hk_eq])
    have hcP_prime : (conjIdeal P).IsPrime := hcP_max.isPrime
    have hconj_pO : conjIdeal pO = pO := conjIdeal_span_nat p
    have hPQ_le : P * Q ≤ conjIdeal P := by
      rw [← hQ, ← hconj_pO, hQ, conjIdeal_mul]
      exact Ideal.mul_le_left
    have hor : P = conjIdeal P ∨ Q = conjIdeal P := by
      rcases hcP_prime.mul_le.mp hPQ_le with hPc | hQc
      · left; exact hP_max.eq_of_le hcP_prime.ne_top hPc
      · right; exact hQ_max.eq_of_le hcP_prime.ne_top hQc
    rcases hor with hPc | hQc
    · by_cases hPQ : P = Q
      · subst hPQ
        rw [← hPc, hk_eq]
        exact hQ.symm
      · exfalso
        have hconjQ : conjIdeal Q = Q := by
          have h1 : P * conjIdeal Q = P * Q := by
            calc P * conjIdeal Q
                = conjIdeal P * conjIdeal Q := by rw [← hPc]
              _ = conjIdeal (P * Q) := (conjIdeal_mul P Q).symm
              _ = conjIdeal pO := by rw [← hQ]
              _ = pO := hconj_pO
              _ = P * Q := hQ
          exact mul_left_cancel₀ hP_ne h1
        have hnotle : ¬ (P ≤ Q) := fun hle => hPQ (hP_max.eq_of_le hQ_prime.ne_top hle)
        obtain ⟨α, hαP, hαQ⟩ := SetLike.not_le_iff_exists.mp hnotle
        have hspan_le : Ideal.span {α} ≤ P := by rw [Ideal.span_singleton_le_iff_mem]; exact hαP
        obtain ⟨R, hR⟩ := Ideal.dvd_iff_le.mpr hspan_le
        have hp_dvd_n : p ∣ idealNorm (Ideal.span {α}) := by
          refine ⟨idealNorm R, ?_⟩
          rw [hR, ← hk_eq]
          exact map_mul Ideal.absNorm P R
        obtain ⟨m, hm⟩ := hp_dvd_n
        have hn_mem_Q : (idealNorm (Ideal.span {α}) :
            NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
          rw [hm, Nat.cast_mul]
          have hp_mem_Q : (p : NumberField.RingOfIntegers (ImagQuadField D)) ∈ Q := by
            have hle : pO ≤ Q := by rw [hQ]; exact Ideal.mul_le_right
            exact hle (Ideal.subset_span (Set.mem_singleton _))
          exact Ideal.mul_mem_right _ Q hp_mem_Q
        rw [← mul_conjAut_eq_idealNorm α] at hn_mem_Q
        rcases hQ_prime.mem_or_mem hn_mem_Q with hαQ' | hcαQ
        · exact hαQ hαQ'
        · have hmem : (conjAut D) (conjAut D α) ∈ conjIdeal Q :=
            Ideal.mem_map_of_mem (conjAut D).toRingHom hcαQ
          have hinv : (conjAut D) (conjAut D α) = α := Subtype.ext (star_star α.1)
          rw [hinv, hconjQ] at hmem
          exact hαQ hmem
    · rw [← hQc, hk_eq]
      exact hQ.symm
  · -- Case N(P) = p^2
    have hQ_norm : idealNorm Q = 1 := by
      rw [hk_eq] at hnorm_mul
      have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
      exact mul_left_cancel₀ hp2_ne (by linarith)
    have hQ_top : Q = ⊤ := Ideal.absNorm_eq_one_iff.mp hQ_norm
    rw [hQ_top, Ideal.mul_top] at hQ
    rw [hk_eq, ← hQ, conjIdeal_span_nat p]
    dsimp only [pO]
    rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_pow, sq]

private lemma ideal_mul_conj_eq_norm_all {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) (ha : a ≠ ⊥) :
    a * conjIdeal a =
      Ideal.span {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D))} := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl ha
  | h₂ u hu =>
    have hutop : u = ⊤ := eq_top_iff.mpr (Ideal.dvd_iff_le.mp hu.dvd)
    subst hutop
    have htop1 : idealNorm (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = 1 :=
      Ideal.absNorm_top
    have hc : conjIdeal (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = ⊤ := by
      unfold conjIdeal
      exact Ideal.map_top (conjAut D).toRingHom
    rw [htop1, hc, Ideal.mul_top, Nat.cast_one, Ideal.span_singleton_one]
  | h₃ a P ha0 hP ih =>
    have hP_ne : P ≠ ⊥ := hP.ne_zero
    have hP_prime : P.IsPrime := by
      refine ⟨fun htop => hP.not_isUnit (by rw [htop, ← Ideal.one_eq_top]; exact isUnit_one), ?_⟩
      intro x y hxy
      have hdvd : P ∣ Ideal.span {x} * Ideal.span {y} := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_le_iff_mem]
        exact hxy
      rcases hP.dvd_or_dvd hdvd with hx | hy
      · left; exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hx)
      · right; exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hy)
    have hih := ih ha0
    have hPp := prime_mul_conj_eq_norm hP_ne hP_prime
    rw [conjIdeal_mul]
    calc (P * a) * (conjIdeal P * conjIdeal a)
        = (P * conjIdeal P) * (a * conjIdeal a) := mul_mul_mul_comm P a (conjIdeal P) (conjIdeal a)
      _ = Ideal.span {(idealNorm P : NumberField.RingOfIntegers (ImagQuadField D))} *
            Ideal.span {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D))} := by
          rw [hPp, hih]
      _ = Ideal.span {((idealNorm P * idealNorm a : ℕ) :
            NumberField.RingOfIntegers (ImagQuadField D))} := by
          rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
      _ = Ideal.span {(idealNorm (P * a) : NumberField.RingOfIntegers (ImagQuadField D))} := by
          rw [show idealNorm (P * a) = idealNorm P * idealNorm a from map_mul Ideal.absNorm P a]

private lemma isPrimitive_conj_of_isPrimitive {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (h : IsPrimitiveIdeal a) :
    IsPrimitiveIdeal (conjIdeal a) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have h1 : a = ⊥ := by
      rw [← conjIdeal_conjIdeal a, hbot]
      exact Ideal.map_bot
    exact h.1 h1
  · intro m hm hle
    have hle' : conjIdeal (conjIdeal a) ≤
        conjIdeal (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) :=
      Ideal.map_mono hle
    rw [conjIdeal_conjIdeal, conjIdeal_span_nat] at hle'
    exact h.2 m hm hle'

theorem ideal_mul_conj_eq_norm {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (ha : a ≠ ⊥) :
    (idealNorm (conjIdeal a) = idealNorm a ∧ 1 ≤ idealNorm a) ∧
    (∀ α : NumberField.RingOfIntegers (ImagQuadField D),
      (idealNorm (Ideal.span {α}) : ℚ) = ImagQuadField.quadNorm α.1) ∧
    (a * conjIdeal a =
        Ideal.span {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D))} ∧
      (∀ (ha₀ : a ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
         (hca₀ : conjIdeal a ∈
           nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
        ClassGroup.mk0 ⟨conjIdeal a, hca₀⟩ = (ClassGroup.mk0 ⟨a, ha₀⟩)⁻¹)) ∧
    ((IsPrimitiveIdeal a ↔ IsPrimitiveIdeal (conjIdeal a)) ∧
      (IsPrimitiveIdeal a ↔
        ∀ p : ℕ, Nat.Prime p →
          ¬ (Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} ∣ a))) := by
  have hpart3a : a * conjIdeal a =
      Ideal.span {(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D))} :=
    ideal_mul_conj_eq_norm_all a ha
  refine ⟨⟨idealNorm_conjIdeal a, ?_⟩, idealNorm_span_singleton, ⟨hpart3a, ?_⟩, ⟨?_, ?_⟩⟩
  · have hne0 : idealNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
    omega
  · intro ha₀ hca₀
    rw [eq_inv_iff_mul_eq_one, mul_comm, ← map_mul, ClassGroup.mk0_eq_one_iff]
    exact ⟨(idealNorm a : NumberField.RingOfIntegers (ImagQuadField D)), hpart3a⟩
  · refine ⟨isPrimitive_conj_of_isPrimitive, fun h => ?_⟩
    simpa [conjIdeal_conjIdeal] using isPrimitive_conj_of_isPrimitive h
  · refine ⟨fun h p hp hdvd => h.2 p hp.one_lt (Ideal.dvd_iff_le.mp hdvd), fun h => ⟨ha, ?_⟩⟩
    intro m hm hle
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hpm with ⟨k, rfl⟩
    have hspan_le : Ideal.span {((p * k : ℕ) : NumberField.RingOfIntegers (ImagQuadField D))} ≤
        Ideal.span {(p : NumberField.RingOfIntegers (ImagQuadField D))} := by
      rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact h p hp (Ideal.dvd_iff_le.mpr (hle.trans hspan_le))

end Cl3SecondMoment
end
