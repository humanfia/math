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
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L1_ideal_norm_conj
import Formal.Cl3SecondMoment.L1_primitive_ideal_basis

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma coe_natCast_ok {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero =>
    change (0 : ImagQuadField D) = ⟨0, 0⟩
    ext <;> simp
  | succ n ih =>
    have h1 : (((n + 1 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
        ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) + 1 := by
      rw [Nat.cast_succ]
      rfl
    rw [h1, ih, Nat.cast_succ]
    ext <;> simp <;> rfl

private lemma coe_intCast_ok {D : ℕ} [Fact (IsNegFundDisc D)] (n : ℤ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) = ⟨(n : ℚ), 0⟩ := by
  cases n with
  | ofNat k =>
    have h : Int.ofNat k = (k : ℤ) := rfl
    rw [h, Int.cast_natCast, Int.cast_natCast]
    exact coe_natCast_ok k
  | negSucc k =>
    have h : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
    have hneg : ((-((k + 1 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D)) :
        NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
        -(((k + 1 : ℕ) : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) := rfl
    rw [hneg, coe_natCast_ok (k + 1)]
    ext <;> simp <;> rfl

private lemma ne_bot_of_mem_nonZeroDivisors {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hI : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) :
    I ≠ ⊥ := by
  intro hbot
  have h1 : (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) * I = 0 := by
    rw [hbot]
    exact mul_zero _
  have htop : (⊤ : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) = 0 :=
    (mem_nonZeroDivisors_iff.mp hI).2 _ h1
  exact top_ne_bot htop

private lemma mem_nonZeroDivisors_of_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hI : I ≠ ⊥) :
    I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases Ideal.mul_eq_bot.mp hx with h | h
    · exact (hI h).elim
    · exact h
  · rcases Ideal.mul_eq_bot.mp hx with h | h
    · exact h
    · exact (hI h).elim

private lemma conjIdeal_ne_bot {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))} (ha : a ≠ ⊥) :
    conjIdeal a ≠ ⊥ := by
  intro hbot
  have h1 := (ideal_mul_conj_eq_norm ha).1
  have h0 : idealNorm (conjIdeal a) = 0 := by
    rw [hbot, idealNorm]
    exact map_zero Ideal.absNorm
  omega

private lemma idealNorm_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    idealNorm (I * J) = idealNorm I * idealNorm J :=
  map_mul Ideal.absNorm I J

private lemma idealNorm_span_singleton_eq_quadNorm {D : ℕ} [Fact (IsNegFundDisc D)]
    (α : NumberField.RingOfIntegers (ImagQuadField D)) :
    (idealNorm (Ideal.span {α}) : ℚ) = ImagQuadField.quadNorm (α : ImagQuadField D) :=
  (ideal_mul_conj_eq_norm (D := D)
    (top_ne_bot (α := Ideal (NumberField.RingOfIntegers (ImagQuadField D))))).2.1 α

private lemma idealNorm_span_natCast {D : ℕ} [Fact (IsNegFundDisc D)] (m : ℕ) :
    idealNorm (Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))}) = m ^ 2 := by
  have hq := idealNorm_span_singleton_eq_quadNorm (D := D)
    (m : NumberField.RingOfIntegers (ImagQuadField D))
  rw [coe_natCast_ok] at hq
  simp only [ImagQuadField.quadNorm, zero_pow two_ne_zero, mul_zero, add_zero] at hq
  exact Nat.cast_injective (R := ℚ) (by simpa [Nat.cast_pow] using hq)

private lemma idealNorm_span_intCast {D : ℕ} [Fact (IsNegFundDisc D)] (y : ℤ) :
    (idealNorm (Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))}) : ℚ) =
      (y : ℚ) ^ 2 := by
  have hq := idealNorm_span_singleton_eq_quadNorm (D := D)
    (y : NumberField.RingOfIntegers (ImagQuadField D))
  rw [hq, coe_intCast_ok]
  simp [ImagQuadField.quadNorm]

private lemma mk0_mul_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {I J K : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hJ₀ : J ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hK₀ : K ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (h : I * J = K) :
    ClassGroup.mk0 ⟨I, hI₀⟩ * ClassGroup.mk0 ⟨J, hJ₀⟩ = ClassGroup.mk0 ⟨K, hK₀⟩ := by
  rw [← map_mul]
  congr 1
  exact Subtype.ext h

private lemma mk0_span_singleton {D : ℕ} [Fact (IsNegFundDisc D)]
    (α : NumberField.RingOfIntegers (ImagQuadField D))
    (hα₀ : Ideal.span {α} ∈
      nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) :
    ClassGroup.mk0 ⟨Ideal.span {α}, hα₀⟩ = 1 := by
  rw [ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨α, rfl⟩⟩

private lemma eq_of_le_of_idealNorm_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {I J : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (hJ : J ≠ ⊥) (hle : I ≤ J) (hnorm : idealNorm I = idealNorm J) :
    I = J := by
  rcases Ideal.dvd_iff_le.mpr hle with ⟨K, hK⟩
  have hmul : idealNorm I = idealNorm J * idealNorm K := by
    rw [hK, idealNorm_mul]
  have hJpos : 1 ≤ idealNorm J := (ideal_mul_conj_eq_norm hJ).1.2
  have hK1 : idealNorm K = 1 := by
    have : idealNorm J * idealNorm K = idealNorm J * 1 := by
      rw [← hmul, hnorm, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hK1
  rw [hK, hKtop, Ideal.mul_top]

private lemma mem_conjIdeal_iff {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
    (x : NumberField.RingOfIntegers (ImagQuadField D)) :
    x ∈ conjIdeal a ↔ conjAut D x ∈ a := by
  have hinv : ∀ u, conjAut D (conjAut D u) = u := (conjAut D).left_inv
  constructor
  · intro hx
    have hle : conjIdeal a ≤ Ideal.comap (conjAut D).toRingHom a := by
      rw [conjIdeal, Ideal.map_le_iff_le_comap]
      intro u hu
      change conjAut D (conjAut D u) ∈ a
      rwa [hinv u]
    exact hle hx
  · intro hx
    have h := Ideal.mem_map_of_mem (conjAut D).toRingHom hx
    change conjAut D (conjAut D x) ∈ conjIdeal a at h
    rwa [hinv x] at h

private lemma set_eq_of_restrictScalars_eq_span {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
    (y : ℤ) (ω : NumberField.RingOfIntegers (ImagQuadField D))
    (hspan : Submodule.restrictScalars ℤ a =
      Submodule.span ℤ {(y : NumberField.RingOfIntegers (ImagQuadField D)), ω}) :
    (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
      {x | ∃ p q : ℤ,
        x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω} := by
  ext x
  change x ∈ a ↔ _
  have hmem : x ∈ a ↔ x ∈ Submodule.span ℤ
      {(y : NumberField.RingOfIntegers (ImagQuadField D)), ω} := by
    rw [← hspan]
    rfl
  rw [hmem, Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, eq_comm]
  rfl

private lemma conjIdeal_zbasis {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    {y b : ℤ} {ω : NumberField.RingOfIntegers (ImagQuadField D)}
    (hω : (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1)
    (ha_set : (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
      {x | ∃ p q : ℤ,
        x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω}) :
    ((-(conjAut D ω) : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
        ImagQuadField.mkHalf D ((-b : ℤ) : ℚ) 1 ∧
      (conjIdeal a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
        {x | ∃ p q : ℤ,
          x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
                (y : NumberField.RingOfIntegers (ImagQuadField D)) +
              (q : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω))} := by
  have hinv : ∀ u, conjAut D (conjAut D u) = u := (conjAut D).left_inv
  constructor
  · change -ImagQuadField.conj (ω : ImagQuadField D) = ImagQuadField.mkHalf D ((-b : ℤ) : ℚ) 1
    rw [hω]
    ext
    · simp [ImagQuadField.conj, ImagQuadField.mkHalf]
      ring
    · simp [ImagQuadField.conj, ImagQuadField.mkHalf]
  · ext x
    change x ∈ conjIdeal a ↔ _
    rw [mem_conjIdeal_iff]
    have hmem : conjAut D x ∈ a ↔
        ∃ p q : ℤ, conjAut D x =
          (p : NumberField.RingOfIntegers (ImagQuadField D)) *
            (y : NumberField.RingOfIntegers (ImagQuadField D)) +
          (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω := by
      change conjAut D x ∈ (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) ↔ _
      rw [ha_set]
      rfl
    rw [hmem]
    constructor
    · rintro ⟨p, q, hpq⟩
      refine ⟨p, -q, ?_⟩
      have h := congrArg (conjAut D) hpq
      rw [hinv x, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast] at h
      rw [h]
      push_cast
      ring
    · rintro ⟨p, q, hpq⟩
      refine ⟨p, -q, ?_⟩
      have h := congrArg (conjAut D) hpq
      rw [map_add, map_mul, map_mul, map_neg, hinv ω,
        map_intCast, map_intCast, map_intCast] at h
      rw [h]
      push_cast
      ring

private lemma quadNorm_ω_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {y b c' : ℤ} {ω : NumberField.RingOfIntegers (ImagQuadField D)}
    (hdisc : b ^ 2 - 4 * y * c' = -(D : ℤ))
    (hω : (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1) :
    ImagQuadField.quadNorm (ω : ImagQuadField D) = (y : ℚ) * (c' : ℚ) := by
  have hdiscQ : (b : ℚ) ^ 2 - 4 * (y : ℚ) * (c' : ℚ) = -(D : ℚ) := by
    exact_mod_cast hdisc
  rw [hω]
  simp only [ImagQuadField.quadNorm, ImagQuadField.mkHalf]
  linarith

private lemma ω_mul_conjAut_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {y b c' : ℤ} {ω : NumberField.RingOfIntegers (ImagQuadField D)}
    (hdisc : b ^ 2 - 4 * y * c' = -(D : ℤ))
    (hω : (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1) :
    ω * conjAut D ω =
      (y : NumberField.RingOfIntegers (ImagQuadField D)) *
        (c' : NumberField.RingOfIntegers (ImagQuadField D)) := by
  have hdiscQ : (b : ℚ) ^ 2 - 4 * (y : ℚ) * (c' : ℚ) = -(D : ℚ) := by
    exact_mod_cast hdisc
  apply Subtype.ext
  change (ω : ImagQuadField D) * ImagQuadField.conj (ω : ImagQuadField D) =
    ((y : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) *
      ((c' : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D)
  rw [hω, coe_intCast_ok, coe_intCast_ok]
  ext
  · simp only [ImagQuadField.conj, ImagQuadField.mkHalf, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    linarith
  · simp only [ImagQuadField.conj, ImagQuadField.mkHalf, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    ring

private lemma ω_ne_zero {D : ℕ} [Fact (IsNegFundDisc D)]
    {b : ℤ} {ω : NumberField.RingOfIntegers (ImagQuadField D)}
    (hω : (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1) :
    ω ≠ 0 := by
  intro h0
  have him := congrArg (fun z : ImagQuadField D => z.im) hω
  have h0' : (ω : ImagQuadField D) = 0 := congrArg Subtype.val h0
  rw [h0'] at him
  norm_num [ImagQuadField.mkHalf] at him

private lemma mk0_conjIdeal_eq_of_y_eq_c' {D : ℕ} [Fact (IsNegFundDisc D)]
    {a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha₀ : a ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hca₀ : conjIdeal a ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    {y b c' : ℤ} {ω : NumberField.RingOfIntegers (ImagQuadField D)}
    (hy : y = (idealNorm a : ℤ))
    (hy1 : 1 ≤ y)
    (hdisc : b ^ 2 - 4 * y * c' = -(D : ℤ))
    (hyc : y = c')
    (hω : (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1)
    (ha_set : (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
      {x | ∃ p q : ℤ,
        x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω}) :
    ClassGroup.mk0 ⟨conjIdeal a, hca₀⟩ = ClassGroup.mk0 ⟨a, ha₀⟩ := by
  have ha_ne : a ≠ ⊥ := ne_bot_of_mem_nonZeroDivisors ha₀
  have hω_ne : ω ≠ 0 := ω_ne_zero hω
  have hy_ne : (y : NumberField.RingOfIntegers (ImagQuadField D)) ≠ 0 := by
    intro h0
    have hre := congrArg (fun z : ImagQuadField D => z.re) (coe_intCast_ok (D := D) y)
    have h0' : ((y : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) = 0 :=
      congrArg Subtype.val h0
    rw [h0'] at hre
    have : (y : ℚ) = 0 := by simpa using hre.symm
    have : y = 0 := by exact_mod_cast this
    omega
  have hspanω_ne : Ideal.span {ω} ≠ ⊥ := by
    intro h
    exact hω_ne (Ideal.span_singleton_eq_bot.mp h)
  have hspany_ne : Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ := by
    intro h
    exact hy_ne (Ideal.span_singleton_eq_bot.mp h)
  have hprod_ne : Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))} * a ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h1 | h2
    · exact hspany_ne h1
    · exact ha_ne h2
  have hωmul : ω * conjAut D ω =
      (y : NumberField.RingOfIntegers (ImagQuadField D)) *
        (y : NumberField.RingOfIntegers (ImagQuadField D)) := by
    simpa [hyc] using ω_mul_conjAut_eq hdisc hω
  have hca_set := (conjIdeal_zbasis hω ha_set).2
  have hle : Ideal.span {ω} * conjIdeal a ≤
      Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))} * a := by
    rw [Ideal.mul_le]
    intro r hr s hs
    rcases Ideal.mem_span_singleton.mp hr with ⟨t, rfl⟩
    have hs' : ∃ p q : ℤ, s =
        (p : NumberField.RingOfIntegers (ImagQuadField D)) *
          (y : NumberField.RingOfIntegers (ImagQuadField D)) +
        (q : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω)) := by
      change s ∈ (conjIdeal a : Set (NumberField.RingOfIntegers (ImagQuadField D))) at hs
      rwa [hca_set] at hs
    rcases hs' with ⟨p, q, rfl⟩
    have hmem_a :
        ((-q : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) *
            (y : NumberField.RingOfIntegers (ImagQuadField D)) +
          (p : NumberField.RingOfIntegers (ImagQuadField D)) * ω ∈ a := by
      show ((-q : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) *
            (y : NumberField.RingOfIntegers (ImagQuadField D)) +
          (p : NumberField.RingOfIntegers (ImagQuadField D)) * ω ∈
            (a : Set (NumberField.RingOfIntegers (ImagQuadField D)))
      rw [ha_set]
      exact ⟨-q, p, rfl⟩
    have hmem_y :
        (y : NumberField.RingOfIntegers (ImagQuadField D)) * t ∈
          Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))} :=
      Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
    have heq : ω * t *
        ((p : NumberField.RingOfIntegers (ImagQuadField D)) *
            (y : NumberField.RingOfIntegers (ImagQuadField D)) +
          (q : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω))) =
        ((y : NumberField.RingOfIntegers (ImagQuadField D)) * t) *
          (((-q : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) +
            (p : NumberField.RingOfIntegers (ImagQuadField D)) * ω) := by
      have h1 : ω * t *
          ((p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω))) =
          t * ((p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) * ω -
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * (ω * conjAut D ω)) := by
        ring
      rw [h1, hωmul]
      push_cast
      ring
    rw [heq]
    exact Ideal.mul_mem_mul hmem_y hmem_a
  have hnorm_eq :
      idealNorm (Ideal.span {ω} * conjIdeal a) =
        idealNorm (Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))} * a) := by
    apply Nat.cast_injective (R := ℚ)
    rw [idealNorm_mul, idealNorm_mul, Nat.cast_mul, Nat.cast_mul]
    rw [idealNorm_span_singleton_eq_quadNorm ω, (ideal_mul_conj_eq_norm ha_ne).1.1]
    rw [quadNorm_ω_eq hdisc hω, idealNorm_span_intCast y, hyc]
    have hyQ : (idealNorm a : ℚ) = (c' : ℚ) := by
      have : (idealNorm a : ℤ) = c' := by linarith
      exact_mod_cast this
    rw [hyQ]
    ring
  have hideal_eq : Ideal.span {ω} * conjIdeal a =
      Ideal.span {(y : NumberField.RingOfIntegers (ImagQuadField D))} * a :=
    eq_of_le_of_idealNorm_eq hprod_ne hle hnorm_eq
  have hspanω₀ := mem_nonZeroDivisors_of_ne_bot hspanω_ne
  have hspany₀ := mem_nonZeroDivisors_of_ne_bot hspany_ne
  have hprod₀ := mem_nonZeroDivisors_of_ne_bot hprod_ne
  have h1 := mk0_mul_eq hspanω₀ hca₀ hprod₀ hideal_eq
  have h2 := mk0_mul_eq hspany₀ ha₀ hprod₀ rfl
  rw [mk0_span_singleton ω hspanω₀, one_mul] at h1
  rw [mk0_span_singleton (y : NumberField.RingOfIntegers (ImagQuadField D)) hspany₀, one_mul] at h2
  exact h1.trans h2.symm

private lemma quadForm_ge_y {y b c' : ℤ} (p q : ℤ)
    (hy : 1 ≤ y) (hb1 : -y ≤ b) (hb2 : b ≤ y) (hyc : y ≤ c')
    (hnz : p ≠ 0 ∨ q ≠ 0) :
    y ≤ y * p ^ 2 - b * p * q + c' * q ^ 2 := by
  have hcq : y * q ^ 2 ≤ c' * q ^ 2 := by nlinarith [sq_nonneg q]
  have hsq_pos : ∀ n : ℤ, n ≠ 0 → 1 ≤ n ^ 2 := by
    intro n hn
    rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
  by_cases hpq : 0 ≤ p * q
  · have hbpq : b * (p * q) ≤ y * (p * q) := by nlinarith
    have hform : 1 ≤ p ^ 2 - p * q + q ^ 2 := by
      by_cases hp : p = 0
      · have hq : q ≠ 0 := hnz.resolve_left (not_not.mpr hp)
        have := hsq_pos q hq
        nlinarith
      · by_cases hq : q = 0
        · have := hsq_pos p hp
          nlinarith
        · have := hsq_pos p hp
          have := hsq_pos q hq
          nlinarith [sq_nonneg (p - q)]
    nlinarith
  · have hpq' : p * q < 0 := lt_of_not_ge hpq
    have hbpq : b * (p * q) ≤ (-y) * (p * q) := by nlinarith
    have hform : 1 ≤ p ^ 2 + p * q + q ^ 2 := by
      by_cases hp : p = 0
      · have hq : q ≠ 0 := hnz.resolve_left (not_not.mpr hp)
        have := hsq_pos q hq
        nlinarith
      · by_cases hq : q = 0
        · have := hsq_pos p hp
          nlinarith
        · have := hsq_pos p hp
          have := hsq_pos q hq
          nlinarith [sq_nonneg (p + q)]
    nlinarith

private lemma quadForm_gt_y {y b c' : ℤ} (p q : ℤ)
    (hy : 1 ≤ y) (hb1 : -y ≤ b) (hb2 : b ≤ y) (hyc : y < c') (hq : q ≠ 0) :
    y < y * p ^ 2 - b * p * q + c' * q ^ 2 := by
  have hge := quadForm_ge_y p q hy hb1 hb2 le_rfl (Or.inr hq)
  have hq2 : 1 ≤ q ^ 2 := by
    rcases lt_or_gt_of_ne hq with h | h <;> nlinarith
  nlinarith

private lemma idealNorm_eq_quadForm_of_same_class {D : ℕ} [Fact (IsNegFundDisc D)]
    {a₀ I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha₀ : a₀ ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    {y₀ b₀ c₀' : ℤ} {ω₀ : NumberField.RingOfIntegers (ImagQuadField D)}
    (hy₀ : y₀ = (idealNorm a₀ : ℤ))
    (hy₁ : 1 ≤ y₀)
    (hdisc : b₀ ^ 2 - 4 * y₀ * c₀' = -(D : ℤ))
    (hω₀ : (ω₀ : ImagQuadField D) = ImagQuadField.mkHalf D (b₀ : ℚ) 1)
    (ha_set : (a₀ : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
      {x | ∃ p q : ℤ,
        x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y₀ : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω₀})
    (hcls : ClassGroup.mk0 ⟨I, hI₀⟩ = ClassGroup.mk0 ⟨a₀, ha₀⟩) :
    ∃ p₀ q₀ : ℤ,
      (p₀ ≠ 0 ∨ q₀ ≠ 0) ∧
      I * conjIdeal a₀ =
        Ideal.span
          {(p₀ : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y₀ : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q₀ : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω₀))} ∧
      (idealNorm I : ℤ) = y₀ * p₀ ^ 2 - b₀ * p₀ * q₀ + c₀' * q₀ ^ 2 := by
  have ha₀_ne : a₀ ≠ ⊥ := ne_bot_of_mem_nonZeroDivisors ha₀
  have hI_ne : I ≠ ⊥ := ne_bot_of_mem_nonZeroDivisors hI₀
  have hca₀_ne : conjIdeal a₀ ≠ ⊥ := conjIdeal_ne_bot ha₀_ne
  have hca₀ := mem_nonZeroDivisors_of_ne_bot hca₀_ne
  have hprod_ne : I * conjIdeal a₀ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h1 | h2
    · exact hI_ne h1
    · exact hca₀_ne h2
  have hprod₀ := mem_nonZeroDivisors_of_ne_bot hprod_ne
  have hprod_cls : ClassGroup.mk0 ⟨I * conjIdeal a₀, hprod₀⟩ = 1 := by
    rw [← mk0_mul_eq hI₀ hca₀ hprod₀ rfl, hcls,
      (ideal_mul_conj_eq_norm ha₀_ne).2.2.1.2 ha₀ hca₀, mul_inv_cancel]
  have hprinc : (I * conjIdeal a₀).IsPrincipal := by
    rwa [ClassGroup.mk0_eq_one_iff] at hprod_cls
  rcases hprinc.principal with ⟨ξ, hξ_eq⟩
  change I * conjIdeal a₀ = Ideal.span {ξ} at hξ_eq
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    apply hprod_ne
    rw [hξ_eq, h0]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hξ_mem : ξ ∈ conjIdeal a₀ := by
    have hle : I * conjIdeal a₀ ≤ conjIdeal a₀ := Ideal.mul_le_right
    exact hle (hξ_eq ▸ Ideal.subset_span (Set.mem_singleton ξ))
  have ⟨hω₀', hca_set⟩ := conjIdeal_zbasis hω₀ ha_set
  have hξ_mem' : ∃ p₀ q₀ : ℤ, ξ =
      (p₀ : NumberField.RingOfIntegers (ImagQuadField D)) *
        (y₀ : NumberField.RingOfIntegers (ImagQuadField D)) +
      (q₀ : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω₀)) := by
    change ξ ∈ (conjIdeal a₀ : Set (NumberField.RingOfIntegers (ImagQuadField D))) at hξ_mem
    rwa [hca_set] at hξ_mem
  rcases hξ_mem' with ⟨p₀, q₀, hξ_form⟩
  have hnz : p₀ ≠ 0 ∨ q₀ ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨hp, hq⟩
    rw [not_not] at hp hq
    subst hp
    subst hq
    apply hξ_ne
    simpa using hξ_form
  have hquad_ξ : ImagQuadField.quadNorm (ξ : ImagQuadField D) =
      (y₀ : ℚ) * ((y₀ : ℚ) * (p₀ : ℚ) ^ 2 - (b₀ : ℚ) * (p₀ : ℚ) * (q₀ : ℚ) +
        (c₀' : ℚ) * (q₀ : ℚ) ^ 2) := by
    have hdiscQ : (b₀ : ℚ) ^ 2 - 4 * (y₀ : ℚ) * (c₀' : ℚ) = -(D : ℚ) := by
      exact_mod_cast hdisc
    have hval : (ξ : ImagQuadField D) =
        ((p₀ : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) *
          ((y₀ : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) +
        ((q₀ : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) *
          ((-(conjAut D ω₀) : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) := by
      rw [hξ_form]
      rfl
    have hξK : (ξ : ImagQuadField D) =
        ⟨(p₀ : ℚ), 0⟩ * ⟨(y₀ : ℚ), 0⟩ +
        ⟨(q₀ : ℚ), 0⟩ * ImagQuadField.mkHalf D ((-b₀ : ℤ) : ℚ) 1 := by
      rw [hval, coe_intCast_ok, coe_intCast_ok, coe_intCast_ok, hω₀']
    rw [hξK]
    simp only [ImagQuadField.quadNorm, ImagQuadField.mkHalf, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_neg]
    have hD : (D : ℚ) = 4 * (y₀ : ℚ) * (c₀' : ℚ) - (b₀ : ℚ) ^ 2 := by linarith
    rw [hD]
    ring
  have hnorm_eq : (idealNorm I : ℤ) = y₀ * p₀ ^ 2 - b₀ * p₀ * q₀ + c₀' * q₀ ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    have h1 : (idealNorm (Ideal.span {ξ}) : ℚ) = ImagQuadField.quadNorm (ξ : ImagQuadField D) :=
      idealNorm_span_singleton_eq_quadNorm ξ
    have h2 : idealNorm (Ideal.span {ξ}) = idealNorm I * idealNorm a₀ := by
      rw [← hξ_eq, idealNorm_mul, (ideal_mul_conj_eq_norm ha₀_ne).1.1]
    have hyQ : (idealNorm a₀ : ℚ) = (y₀ : ℚ) := by exact_mod_cast hy₀.symm
    have hy0_ne : (y₀ : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ (y₀ : ℚ) := by exact_mod_cast hy₁
      linarith
    have hmul : (idealNorm I : ℚ) * (y₀ : ℚ) =
        (y₀ : ℚ) * ((y₀ : ℚ) * (p₀ : ℚ) ^ 2 - (b₀ : ℚ) * (p₀ : ℚ) * (q₀ : ℚ) +
          (c₀' : ℚ) * (q₀ : ℚ) ^ 2) := by
      calc (idealNorm I : ℚ) * (y₀ : ℚ)
          = (idealNorm I : ℚ) * (idealNorm a₀ : ℚ) := by rw [hyQ]
        _ = (idealNorm (Ideal.span {ξ}) : ℚ) := by rw [h2, Nat.cast_mul]
        _ = ImagQuadField.quadNorm (ξ : ImagQuadField D) := h1
        _ = (y₀ : ℚ) * ((y₀ : ℚ) * (p₀ : ℚ) ^ 2 - (b₀ : ℚ) * (p₀ : ℚ) * (q₀ : ℚ) +
              (c₀' : ℚ) * (q₀ : ℚ) ^ 2) := hquad_ξ
    have hcancel := mul_left_cancel₀ hy0_ne (by linarith : (y₀ : ℚ) * (idealNorm I : ℚ) =
      (y₀ : ℚ) * ((y₀ : ℚ) * (p₀ : ℚ) ^ 2 - (b₀ : ℚ) * (p₀ : ℚ) * (q₀ : ℚ) +
        (c₀' : ℚ) * (q₀ : ℚ) ^ 2))
    push_cast
    exact hcancel
  refine ⟨p₀, q₀, hnz, ?_, hnorm_eq⟩
  rw [hξ_eq, hξ_form]

private lemma idealNorm_le_of_isMinkowskiReduced {D : ℕ} [Fact (IsNegFundDisc D)]
    {a₀ I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha₀ : a₀ ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hred : IsMinkowskiReducedIdeal a₀)
    (hcls : ClassGroup.mk0 ⟨I, hI₀⟩ = ClassGroup.mk0 ⟨a₀, ha₀⟩) :
    idealNorm a₀ ≤ idealNorm I := by
  rcases hred with ⟨_, y₀, b₀, c₀', ω₀, hy₀, hy₁, hdisc, hblt, hble, hyc, _, hω₀, ha_set⟩
  rcases idealNorm_eq_quadForm_of_same_class ha₀ hI₀ hy₀ hy₁ hdisc hω₀ ha_set hcls with
    ⟨p₀, q₀, hnz, _, hnorm⟩
  have hge := quadForm_ge_y p₀ q₀ hy₁ (le_of_lt hblt) hble hyc hnz
  have : (idealNorm a₀ : ℤ) ≤ (idealNorm I : ℤ) := by linarith
  exact_mod_cast this

private lemma eq_of_strictly_reduced_of_idealNorm_eq {D : ℕ} [Fact (IsNegFundDisc D)]
    {a₀ I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))}
    (ha₀ : a₀ ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
    {y₀ b₀ c₀' : ℤ} {ω₀ : NumberField.RingOfIntegers (ImagQuadField D)}
    (hy₀ : y₀ = (idealNorm a₀ : ℤ))
    (hy₁ : 1 ≤ y₀)
    (hdisc : b₀ ^ 2 - 4 * y₀ * c₀' = -(D : ℤ))
    (hb1 : -y₀ ≤ b₀) (hb2 : b₀ ≤ y₀) (hyc : y₀ < c₀')
    (hω₀ : (ω₀ : ImagQuadField D) = ImagQuadField.mkHalf D (b₀ : ℚ) 1)
    (ha_set : (a₀ : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
      {x | ∃ p q : ℤ,
        x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y₀ : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω₀})
    (hcls : ClassGroup.mk0 ⟨I, hI₀⟩ = ClassGroup.mk0 ⟨a₀, ha₀⟩)
    (hnorm : idealNorm I = idealNorm a₀) :
    I = a₀ := by
  have ha₀_ne : a₀ ≠ ⊥ := ne_bot_of_mem_nonZeroDivisors ha₀
  have hca₀_ne : conjIdeal a₀ ≠ ⊥ := conjIdeal_ne_bot ha₀_ne
  rcases idealNorm_eq_quadForm_of_same_class ha₀ hI₀ hy₀ hy₁ hdisc hω₀ ha_set hcls with
    ⟨p₀, q₀, hnz, hprod, hqf⟩
  have hq0 : q₀ = 0 := by
    by_contra hq
    have hgt := quadForm_gt_y p₀ q₀ hy₁ hb1 hb2 hyc hq
    have : (idealNorm I : ℤ) = y₀ := by rw [hnorm, ← hy₀]
    linarith
  subst hq0
  have hp2 : p₀ ^ 2 = 1 := by
    have : y₀ * p₀ ^ 2 = y₀ * 1 := by
      have hI : (idealNorm I : ℤ) = y₀ := by rw [hnorm, ← hy₀]
      linarith
    exact mul_left_cancel₀ (by omega) this
  have hspan_eq :
      Ideal.span
          {(p₀ : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y₀ : NumberField.RingOfIntegers (ImagQuadField D)) +
            ((0 : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) * (-(conjAut D ω₀))} =
        Ideal.span {(idealNorm a₀ : NumberField.RingOfIntegers (ImagQuadField D))} := by
    have hy_cast : (y₀ : NumberField.RingOfIntegers (ImagQuadField D)) =
        (idealNorm a₀ : NumberField.RingOfIntegers (ImagQuadField D)) := by
      rw [hy₀]
      push_cast
      rfl
    rcases sq_eq_one_iff.mp hp2 with rfl | rfl
    · simp [hy_cast]
    · simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero, neg_one_mul,
        hy_cast]
      apply le_antisymm
      · rw [Ideal.span_singleton_le_span_singleton]
        exact ⟨-1, by ring⟩
      · rw [Ideal.span_singleton_le_span_singleton]
        exact ⟨-1, by ring⟩
  have hmul_eq : I * conjIdeal a₀ = a₀ * conjIdeal a₀ := by
    rw [hprod, hspan_eq, ← (ideal_mul_conj_eq_norm ha₀_ne).2.2.1.1]
  exact mul_right_cancel₀ hca₀_ne hmul_eq

theorem exists_minkowski_reduced_ideal {D : ℕ} [Fact (IsNegFundDisc D)]
    (c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D))) :
    ∃ (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
      (ha₀ : a ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
      (y b c' : ℤ)
      (ω : NumberField.RingOfIntegers (ImagQuadField D)),
      ClassGroup.mk0
          (⟨a, ha₀⟩ :
            nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = c ∧
      IsMinkowskiReducedIdeal a ∧
      IsPrimitiveIdeal a ∧
      y = (idealNorm a : ℤ) ∧
      1 ≤ y ∧
      b ^ 2 - 4 * y * c' = -(D : ℤ) ∧
      -y < b ∧
      b ≤ y ∧
      y ≤ c' ∧
      (y = c' → 0 ≤ b) ∧
      (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1 ∧
      (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
        {x | ∃ p q : ℤ,
          x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
                (y : NumberField.RingOfIntegers (ImagQuadField D)) +
              (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω} ∧
      (y : ℝ) ≤ Real.sqrt ((D : ℝ) / 3) ∧
      (∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
        (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
        ClassGroup.mk0
            (⟨I, hI₀⟩ :
              nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = c →
          idealNorm a ≤ idealNorm I) ∧
      (c ≠ 1 → c ≠ c⁻¹ →
        1 < y ∧
        y < c' ∧
        0 < |b| ∧
        |b| < y ∧
        (1 : ℝ) < (y : ℝ) ∧
        (y : ℝ) < Real.sqrt ((D : ℝ) / 3) ∧
        (∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
          (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
          ClassGroup.mk0
              (⟨I, hI₀⟩ :
                nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = c →
            IsMinkowskiReducedIdeal I → I = a) ∧
        (∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
          (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
          ClassGroup.mk0
              (⟨I, hI₀⟩ :
                nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = c →
            idealNorm I = idealNorm a → I = a) ∧
        (∃ hca₀ : conjIdeal a ∈
            nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))),
          ClassGroup.mk0
              (⟨conjIdeal a, hca₀⟩ :
                nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = c⁻¹) ∧
        IsMinkowskiReducedIdeal (conjIdeal a) ∧
        IsPrimitiveIdeal (conjIdeal a) ∧
        (∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
          (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
          ClassGroup.mk0
              (⟨I, hI₀⟩ :
                nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = c⁻¹ →
            IsMinkowskiReducedIdeal I → IsPrimitiveIdeal I → I = conjIdeal a) ∧
        y = (idealNorm (conjIdeal a) : ℤ) ∧
        (-b) ^ 2 - 4 * y * c' = -(D : ℤ) ∧
        ∃ ω' : NumberField.RingOfIntegers (ImagQuadField D),
          (ω' : ImagQuadField D) = ImagQuadField.mkHalf D ((-b : ℤ) : ℚ) 1 ∧
          (conjIdeal a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
            {x | ∃ p q : ℤ,
              x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
                    (y : NumberField.RingOfIntegers (ImagQuadField D)) +
                  (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω'}) := by
  classical
  -- Step 1: Pick a nonzero integral ideal `a₁` in class `c` of minimal norm.
  have hex : ∃ n : ℕ, ∃ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
      (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
      ClassGroup.mk0 ⟨I, hI₀⟩ = c ∧ idealNorm I = n := by
    rcases ClassGroup.mk0_surjective c with ⟨⟨I, hI₀⟩, hcls⟩
    exact ⟨idealNorm I, I, hI₀, hcls, rfl⟩
  let n₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨a₁, ha₁₀, ha₁_cls, ha₁_norm⟩
  have ha₁_min : ∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
      (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
      ClassGroup.mk0 ⟨I, hI₀⟩ = c → idealNorm a₁ ≤ idealNorm I := by
    intro I hI₀ hI_cls
    rw [ha₁_norm]
    exact Nat.find_min' hex ⟨I, hI₀, hI_cls, rfl⟩
  have ha₁_ne : a₁ ≠ ⊥ := ne_bot_of_mem_nonZeroDivisors ha₁₀
  -- Step 2: `a₁` is primitive.
  have ha₁_prim : IsPrimitiveIdeal a₁ := by
    refine ⟨ha₁_ne, fun m hm hle => ?_⟩
    rcases Ideal.dvd_iff_le.mpr hle with ⟨J, hJ⟩
    have hm_ne : (m : NumberField.RingOfIntegers (ImagQuadField D)) ≠ 0 := by
      intro h0
      have hre := congrArg (fun z : ImagQuadField D => z.re) (coe_natCast_ok (D := D) m)
      have h0' : ((m : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) = 0 :=
        congrArg Subtype.val h0
      rw [h0'] at hre
      have : (m : ℚ) = 0 := by simpa using hre.symm
      have : m = 0 := by exact_mod_cast this
      omega
    have hspanm_ne : Ideal.span {(m : NumberField.RingOfIntegers (ImagQuadField D))} ≠ ⊥ := by
      intro h
      exact hm_ne (Ideal.span_singleton_eq_bot.mp h)
    have hJ_ne : J ≠ ⊥ := by
      intro h
      apply ha₁_ne
      rw [hJ, h, Ideal.mul_bot]
    have hspanm₀ := mem_nonZeroDivisors_of_ne_bot hspanm_ne
    have hJ₀ := mem_nonZeroDivisors_of_ne_bot hJ_ne
    have hJ_cls : ClassGroup.mk0 ⟨J, hJ₀⟩ = c := by
      have h1 := mk0_mul_eq hspanm₀ hJ₀ ha₁₀ hJ.symm
      rw [mk0_span_singleton _ hspanm₀, one_mul, ha₁_cls] at h1
      exact h1
    have hminJ := ha₁_min J hJ₀ hJ_cls
    have hnormJ_pos : 1 ≤ idealNorm J := (ideal_mul_conj_eq_norm hJ_ne).1.2
    have hnorm_a₁ : idealNorm a₁ = m ^ 2 * idealNorm J := by
      rw [hJ, idealNorm_mul, idealNorm_span_natCast]
    have hm2 : 2 ≤ m ^ 2 := by nlinarith
    nlinarith
  -- Step 3: Apply the standard Z-basis lemma to `a₁`.
  rcases (primitive_ideal_zbasis D).1 a₁ ha₁_prim with
    ⟨hy₁_nat, b₁, ⟨hb₁_lt, hb₁_le, _, hdvd, ω₁, hω₁_raw, hspan₁⟩, _⟩
  have hω₁ : (ω₁ : ImagQuadField D) = ImagQuadField.mkHalf D (b₁ : ℚ) 1 := hω₁_raw
  let y : ℤ := (idealNorm a₁ : ℤ)
  have hy_pos : 1 ≤ y := by
    dsimp [y]
    exact_mod_cast hy₁_nat
  rcases hdvd with ⟨c', hc'⟩
  have hdisc₁ : b₁ ^ 2 - 4 * y * c' = -(D : ℤ) := by
    change b₁ ^ 2 + (D : ℤ) = 4 * y * c' at hc'
    linarith
  have ha₁_set : (a₁ : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
      {x | ∃ p q : ℤ,
        x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
              (y : NumberField.RingOfIntegers (ImagQuadField D)) +
            (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω₁} := by
    apply set_eq_of_restrictScalars_eq_span
    have hy_cast : (y : NumberField.RingOfIntegers (ImagQuadField D)) =
        (idealNorm a₁ : NumberField.RingOfIntegers (ImagQuadField D)) := by
      change ((idealNorm a₁ : ℤ) : NumberField.RingOfIntegers (ImagQuadField D)) = _
      push_cast
      rfl
    rwa [hy_cast]
  -- Step 4: Prove `y ≤ c'` via `(ω₁) = a₁ * b₁_ideal`.
  have hy_le_c' : y ≤ c' := by
    have hω₁_mem : ω₁ ∈ a₁ := by
      show ω₁ ∈ (a₁ : Set (NumberField.RingOfIntegers (ImagQuadField D)))
      rw [ha₁_set]
      exact ⟨0, 1, by simp⟩
    have hle_span : Ideal.span {ω₁} ≤ a₁ :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω₁_mem)
    rcases Ideal.dvd_iff_le.mpr hle_span with ⟨b₁_id, hb₁_id⟩
    have hω₁_ne : ω₁ ≠ 0 := ω_ne_zero hω₁
    have hspanω₁_ne : Ideal.span {ω₁} ≠ ⊥ := by
      intro h
      exact hω₁_ne (Ideal.span_singleton_eq_bot.mp h)
    have hb₁_id_ne : b₁_id ≠ ⊥ := by
      intro h
      apply hspanω₁_ne
      rw [hb₁_id, h, Ideal.mul_bot]
    have hspanω₁₀ := mem_nonZeroDivisors_of_ne_bot hspanω₁_ne
    have hb₁_id₀ := mem_nonZeroDivisors_of_ne_bot hb₁_id_ne
    have hcb₁_ne : conjIdeal b₁_id ≠ ⊥ := conjIdeal_ne_bot hb₁_id_ne
    have hcb₁₀ := mem_nonZeroDivisors_of_ne_bot hcb₁_ne
    have hcb₁_cls : ClassGroup.mk0 ⟨conjIdeal b₁_id, hcb₁₀⟩ = c := by
      have h1 := mk0_mul_eq ha₁₀ hb₁_id₀ hspanω₁₀ hb₁_id.symm
      rw [mk0_span_singleton ω₁ hspanω₁₀, ha₁_cls] at h1
      have hinv : ClassGroup.mk0 ⟨b₁_id, hb₁_id₀⟩ = c⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [(ideal_mul_conj_eq_norm hb₁_id_ne).2.2.1.2 hb₁_id₀ hcb₁₀, hinv, inv_inv]
    have hnorm_b₁ : (idealNorm b₁_id : ℤ) = c' := by
      apply Int.cast_injective (α := ℚ)
      have h1 : (idealNorm (Ideal.span {ω₁}) : ℚ) = (y : ℚ) * (c' : ℚ) := by
        rw [idealNorm_span_singleton_eq_quadNorm ω₁, quadNorm_ω_eq hdisc₁ hω₁]
      have h2 : (idealNorm (Ideal.span {ω₁}) : ℚ) = (y : ℚ) * (idealNorm b₁_id : ℚ) := by
        rw [hb₁_id, idealNorm_mul, Nat.cast_mul]
        simp [y]
      have hyQ_ne : (y : ℚ) ≠ 0 := by
        have : (1 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_pos
        linarith
      have := mul_left_cancel₀ hyQ_ne (h2.symm.trans h1)
      simpa using this
    have hmin_cb₁ := ha₁_min (conjIdeal b₁_id) hcb₁₀ hcb₁_cls
    rw [(ideal_mul_conj_eq_norm hb₁_id_ne).1.1] at hmin_cb₁
    have : y ≤ (idealNorm b₁_id : ℤ) := by
      dsimp [y]
      exact_mod_cast hmin_cb₁
    linarith
  -- Step 5: If `y = c'` and `b₁ < 0`, replace `a₁` by `conjIdeal a₁` so `y = c' → 0 ≤ b`.
  have hex_good :
      ∃ (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
        (ha₀ : a ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D))))
        (b : ℤ) (ω : NumberField.RingOfIntegers (ImagQuadField D)),
        ClassGroup.mk0 ⟨a, ha₀⟩ = c ∧
        IsPrimitiveIdeal a ∧
        y = (idealNorm a : ℤ) ∧
        b ^ 2 - 4 * y * c' = -(D : ℤ) ∧
        -y < b ∧ b ≤ y ∧ (y = c' → 0 ≤ b) ∧
        (ω : ImagQuadField D) = ImagQuadField.mkHalf D (b : ℚ) 1 ∧
        (a : Set (NumberField.RingOfIntegers (ImagQuadField D))) =
          {x | ∃ p q : ℤ,
            x = (p : NumberField.RingOfIntegers (ImagQuadField D)) *
                  (y : NumberField.RingOfIntegers (ImagQuadField D)) +
                (q : NumberField.RingOfIntegers (ImagQuadField D)) * ω} ∧
        (∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
          (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
          ClassGroup.mk0 ⟨I, hI₀⟩ = c → idealNorm a ≤ idealNorm I) := by
    by_cases hswap : y = c' ∧ b₁ < 0
    · rcases hswap with ⟨hyc, hb₁_neg⟩
      have hca₁_ne : conjIdeal a₁ ≠ ⊥ := conjIdeal_ne_bot ha₁_ne
      have hca₁₀ := mem_nonZeroDivisors_of_ne_bot hca₁_ne
      have hca₁_cls : ClassGroup.mk0 ⟨conjIdeal a₁, hca₁₀⟩ = c := by
        rw [mk0_conjIdeal_eq_of_y_eq_c' ha₁₀ hca₁₀ rfl hy_pos hdisc₁ hyc hω₁ ha₁_set, ha₁_cls]
      have hca₁_prim : IsPrimitiveIdeal (conjIdeal a₁) :=
        (ideal_mul_conj_eq_norm ha₁_ne).2.2.2.1.mp ha₁_prim
      have hca₁_norm : idealNorm (conjIdeal a₁) = idealNorm a₁ :=
        (ideal_mul_conj_eq_norm ha₁_ne).1.1
      have ⟨hω₁', hca₁_set⟩ := conjIdeal_zbasis hω₁ ha₁_set
      refine ⟨conjIdeal a₁, hca₁₀, -b₁, -(conjAut D ω₁), hca₁_cls, hca₁_prim, ?_, ?_, ?_, ?_,
        ?_, hω₁', hca₁_set, ?_⟩
      · rw [hca₁_norm]
      · linarith
      · linarith
      · linarith
      · intro _; linarith
      · intro I hI₀ hI_cls
        rw [hca₁_norm]
        exact ha₁_min I hI₀ hI_cls
    · refine ⟨a₁, ha₁₀, b₁, ω₁, ha₁_cls, ha₁_prim, rfl, hdisc₁, hb₁_lt, hb₁_le, ?_, hω₁,
        ha₁_set, ha₁_min⟩
      intro hyc
      exact le_of_not_gt fun hneg => hswap ⟨hyc, hneg⟩
  rcases hex_good with
    ⟨a, ha₀, b, ω, ha_cls, ha_prim, hy_eq, hdisc, hb_lt, hb_le, hyc_nonneg, hω, ha_set, ha_min⟩
  have ha_ne : a ≠ ⊥ := ne_bot_of_mem_nonZeroDivisors ha₀
  have ha_red : IsMinkowskiReducedIdeal a :=
    ⟨ha_ne, y, b, c', ω, hy_eq, hy_pos, hdisc, hb_lt, hb_le, hy_le_c', hyc_nonneg, hω, ha_set⟩
  -- Step 6: Prove `(y : ℝ) ≤ Real.sqrt ((D : ℝ) / 3)`.
  have hy_sqrt : (y : ℝ) ≤ Real.sqrt ((D : ℝ) / 3) := by
    apply Real.le_sqrt_of_sq_le
    have hD_int : 3 * y ^ 2 ≤ (D : ℤ) := by nlinarith
    have hD_real : 3 * (y : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hD_int
    linarith
  refine ⟨a, ha₀, y, b, c', ω, ha_cls, ha_red, ha_prim, hy_eq, hy_pos, hdisc, hb_lt, hb_le,
    hy_le_c', hyc_nonneg, hω, ha_set, hy_sqrt, ha_min, ?_⟩
  -- Step 7: Part (2) assuming `c ≠ 1` and `c ≠ c⁻¹`.
  intro hc1 hccinv
  have hca_ne : conjIdeal a ≠ ⊥ := conjIdeal_ne_bot ha_ne
  have hca₀ := mem_nonZeroDivisors_of_ne_bot hca_ne
  have hca_cls : ClassGroup.mk0 ⟨conjIdeal a, hca₀⟩ = c⁻¹ := by
    rw [(ideal_mul_conj_eq_norm ha_ne).2.2.1.2 ha₀ hca₀, ha_cls]
  have hca_ne_a : conjIdeal a ≠ a := by
    intro heq
    apply hccinv
    have hsub : (⟨conjIdeal a, hca₀⟩ :
        nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = ⟨a, ha₀⟩ :=
      Subtype.ext heq
    have h1 : ClassGroup.mk0 ⟨conjIdeal a, hca₀⟩ = ClassGroup.mk0 ⟨a, ha₀⟩ :=
      congrArg ClassGroup.mk0 hsub
    rw [hca_cls, ha_cls] at h1
    exact h1.symm
  have ⟨hω', hca_set⟩ := conjIdeal_zbasis hω ha_set
  -- `1 < y`
  have h1_lt_y : 1 < y := by
    by_contra hle
    have hy1 : y = 1 := by omega
    have hnorm1 : idealNorm a = 1 := by
      have : (idealNorm a : ℤ) = 1 := by linarith
      exact_mod_cast this
    have hatop : a = ⊤ := Ideal.absNorm_eq_one_iff.mp hnorm1
    apply hc1
    rw [← ha_cls]
    have hsub : (⟨a, ha₀⟩ :
        nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))) = 1 :=
      Subtype.ext (hatop.trans Ideal.one_eq_top.symm)
    rw [hsub, map_one]
  -- `y < c'`
  have hy_lt_c' : y < c' := by
    by_contra hle
    have hyc : y = c' := by omega
    apply hccinv
    have h1 := mk0_conjIdeal_eq_of_y_eq_c' ha₀ hca₀ hy_eq hy_pos hdisc hyc hω ha_set
    rw [hca_cls, ha_cls] at h1
    exact h1.symm
  -- `0 < |b|` (i.e., `b ≠ 0`)
  have hb_ne_zero : b ≠ 0 := by
    intro hb0
    apply hca_ne_a
    have hω'_eq : -(conjAut D ω) = ω := by
      apply Subtype.ext
      change ((-(conjAut D ω) : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
        (ω : ImagQuadField D)
      rw [hω', hω, hb0]
      simp
    ext x
    change x ∈ (conjIdeal a : Set (NumberField.RingOfIntegers (ImagQuadField D))) ↔
      x ∈ (a : Set (NumberField.RingOfIntegers (ImagQuadField D)))
    rw [hca_set, ha_set, hω'_eq]
  have h0_lt_abs_b : 0 < |b| := abs_pos.mpr hb_ne_zero
  -- `|b| < y` (so need `b ≠ y`)
  have hb_lt_y : b < y := by
    by_contra hge
    have hby : b = y := by omega
    apply hca_ne_a
    have hω'_eq : -(conjAut D ω) = ω - (y : NumberField.RingOfIntegers (ImagQuadField D)) := by
      apply Subtype.ext
      change ((-(conjAut D ω) : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
        (ω : ImagQuadField D) -
          ((y : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D)
      rw [hω', hω, coe_intCast_ok, hby]
      ext
      · simp [ImagQuadField.mkHalf]
        ring
      · simp [ImagQuadField.mkHalf]
    ext x
    change x ∈ (conjIdeal a : Set (NumberField.RingOfIntegers (ImagQuadField D))) ↔
      x ∈ (a : Set (NumberField.RingOfIntegers (ImagQuadField D)))
    rw [hca_set, ha_set]
    constructor
    · rintro ⟨p, q, rfl⟩
      refine ⟨p - q, q, ?_⟩
      rw [hω'_eq]
      push_cast
      ring
    · rintro ⟨p, q, rfl⟩
      refine ⟨p + q, q, ?_⟩
      rw [hω'_eq]
      push_cast
      ring
  have habs_b_lt_y : |b| < y := abs_lt.mpr ⟨hb_lt, hb_lt_y⟩
  have h1_lt_y_real : (1 : ℝ) < (y : ℝ) := by exact_mod_cast h1_lt_y
  have hy_lt_sqrt : (y : ℝ) < Real.sqrt ((D : ℝ) / 3) := by
    rw [Real.lt_sqrt (by positivity)]
    have hD_int : 3 * y ^ 2 < (D : ℤ) := by nlinarith
    have hD_real : 3 * (y : ℝ) ^ 2 < (D : ℝ) := by exact_mod_cast hD_int
    linarith
  -- Uniqueness of minimal-norm ideal in `c`
  have huniq_min :
      ∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
        (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
        ClassGroup.mk0 ⟨I, hI₀⟩ = c → idealNorm I = idealNorm a → I = a := by
    intro I hI₀ hI_cls hI_norm
    exact eq_of_strictly_reduced_of_idealNorm_eq ha₀ hI₀ hy_eq hy_pos hdisc
      (le_of_lt hb_lt) hb_le hy_lt_c' hω ha_set (hI_cls.trans ha_cls.symm) hI_norm
  -- Uniqueness of Minkowski-reduced ideal in `c`
  have huniq_red :
      ∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
        (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
        ClassGroup.mk0 ⟨I, hI₀⟩ = c → IsMinkowskiReducedIdeal I → I = a := by
    intro I hI₀ hI_cls hI_red
    have h1 : idealNorm a ≤ idealNorm I := ha_min I hI₀ hI_cls
    have h2 : idealNorm I ≤ idealNorm a :=
      idealNorm_le_of_isMinkowskiReduced hI₀ ha₀ hI_red (ha_cls.trans hI_cls.symm)
    exact huniq_min I hI₀ hI_cls (le_antisymm h2 h1)
  -- Properties of `conjIdeal a`
  have hca_norm : y = (idealNorm (conjIdeal a) : ℤ) := by
    rw [(ideal_mul_conj_eq_norm ha_ne).1.1, hy_eq]
  have hca_disc : (-b) ^ 2 - 4 * y * c' = -(D : ℤ) := by linarith
  have hca_red : IsMinkowskiReducedIdeal (conjIdeal a) :=
    ⟨hca_ne, y, -b, c', -(conjAut D ω), hca_norm, hy_pos, hca_disc, by linarith, by linarith,
      le_of_lt hy_lt_c', fun h => by omega, hω', hca_set⟩
  have hca_prim : IsPrimitiveIdeal (conjIdeal a) :=
    (ideal_mul_conj_eq_norm ha_ne).2.2.2.1.mp ha_prim
  -- Uniqueness of Minkowski-reduced primitive ideal in `c⁻¹`
  have huniq_inv :
      ∀ (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D)))
        (hI₀ : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers (ImagQuadField D)))),
        ClassGroup.mk0 ⟨I, hI₀⟩ = c⁻¹ →
        IsMinkowskiReducedIdeal I → IsPrimitiveIdeal I → I = conjIdeal a := by
    intro I hI₀ hI_cls hI_red _
    have h1 : idealNorm (conjIdeal a) ≤ idealNorm I :=
      idealNorm_le_of_isMinkowskiReduced hca₀ hI₀ hca_red (hI_cls.trans hca_cls.symm)
    have h2 : idealNorm I ≤ idealNorm (conjIdeal a) :=
      idealNorm_le_of_isMinkowskiReduced hI₀ hca₀ hI_red (hca_cls.trans hI_cls.symm)
    exact eq_of_strictly_reduced_of_idealNorm_eq hca₀ hI₀ hca_norm hy_pos hca_disc
      (by linarith) (by linarith) hy_lt_c' hω' hca_set (hI_cls.trans hca_cls.symm)
      (le_antisymm h2 h1)
  exact ⟨h1_lt_y, hy_lt_c', h0_lt_abs_b, habs_b_lt_y, h1_lt_y_real, hy_lt_sqrt,
    huniq_red, huniq_min, ⟨hca₀, hca_cls⟩, hca_red, hca_prim, huniq_inv,
    hca_norm, hca_disc, ⟨-(conjAut D ω), hω', hca_set⟩⟩

end Cl3SecondMoment
end
