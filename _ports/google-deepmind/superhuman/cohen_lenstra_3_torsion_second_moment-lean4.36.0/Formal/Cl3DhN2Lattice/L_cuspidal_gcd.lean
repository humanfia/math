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
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_reduced_form_ideal
import Formal.Cl3DhN2Lattice.L_reduced_form_exists
import Formal.Cl3DhN2Lattice.L_reduced_form_unique
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_psi

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma isNegDisc_of_isNegFundDisc {D : ℕ} (hD : IsNegFundDisc D) : IsNegDisc D := by
  rcases hD with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private lemma quadInt_toComplex_eq {D : ℕ} {x y : quadInt D}
    (h : ((algebraMap (quadInt D) (quadField D) x : quadField D) : ℂ) =
      ((algebraMap (quadInt D) (quadField D) y : quadField D) : ℂ)) : x = y :=
  IsFractionRing.injective (quadInt D) (quadField D) (Subtype.ext h)

private lemma quadField_coe_natCast (D n : ℕ) : ((n : quadField D) : ℂ) = (n : ℂ) := by
  simp

private lemma maxIdealNorm_map_equiv {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (I : Ideal (quadOrder D)) :
    maxIdealNorm D (Ideal.map e.toRingHom I) = idealNorm D I := by
  unfold maxIdealNorm idealNorm
  exact (Nat.card_congr (Ideal.quotientEquiv I (Ideal.map e.toRingHom I) e rfl).toEquiv).symm

private lemma isPrimitiveMaxIdeal_map_equiv {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    {I : Ideal (quadOrder D)} (hI : IsPrimitiveIdeal D I) :
    IsPrimitiveMaxIdeal D (Ideal.map e.toRingHom I) := by
  intro m hm hle
  apply hI m hm
  intro x hx
  have hmem : e x ∈ Ideal.span {(m : quadInt D)} := hle (Ideal.mem_map_of_mem e.toRingHom hx)
  rw [Ideal.mem_span_singleton] at hmem ⊢
  obtain ⟨r, hr⟩ := hmem
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, map_natCast, e.apply_symm_apply]
  exact hr

private lemma le_of_pow_le_prime {R : Type*} [CommRing R] {I P : Ideal R}
    (hP : P.IsPrime) {n : ℕ} (h : I ^ n ≤ P) : I ≤ P := fun _ hx =>
  hP.mem_of_pow_mem n (h (Ideal.pow_mem_pow hx n))

private lemma le_mul_of_le_of_le_distinct_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I P Q : Ideal R} (hP : P.IsPrime) (hP_ne : P ≠ ⊥) (hQ : Q.IsPrime) (hQ_ne : Q ≠ ⊥)
    (hne : P ≠ Q) (hIP : I ≤ P) (hIQ : I ≤ Q) : I ≤ P * Q := by
  have hsup : P ⊔ Q = ⊤ := by
    by_contra hne_top
    have h1 : P = P ⊔ Q := (hP.isMaximal hP_ne).eq_of_le hne_top le_sup_left
    have hle : Q ≤ P := le_sup_right.trans h1.symm.le
    exact hne ((hQ.isMaximal hQ_ne).eq_of_le hP.ne_top hle).symm
  have h1 : (1 : R) ∈ P ⊔ Q := by
    rw [hsup]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := h1
  intro x hx
  have hx1 : x = u * x + x * v := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (u + v) := by rw [huv]
      _ = u * x + x * v := by ring
  rw [hx1]
  exact add_mem (Ideal.mul_mem_mul hu (hIQ hx)) (Ideal.mul_mem_mul (hIP hx) hv)

private lemma not_pow_three_mul_eq_even_pow_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P J S : Ideal R} (hP : P.IsPrime) (hP_ne : P ≠ ⊥) (hnJP : ¬ J ≤ P) (hnSP : ¬ S ≤ P)
    {k : ℕ} (heq : P ^ 3 * J ^ 3 = P ^ (2 * k) * S) : False := by
  have hP0 : P ≠ 0 := by rwa [Ideal.zero_eq_bot]
  rcases lt_or_gt_of_ne (show 3 ≠ 2 * k by omega) with hlt | hgt
  · have hP2k : P ^ (2 * k) = P ^ 3 * P ^ (2 * k - 3) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hP2k, mul_assoc] at heq
    have hcancel : J ^ 3 = P ^ (2 * k - 3) * S :=
      mul_left_cancel₀ (pow_ne_zero 3 hP0) heq
    have hle : J ^ 3 ≤ P := by
      rw [hcancel]
      exact Ideal.mul_le_left.trans (Ideal.pow_le_self (by omega : 2 * k - 3 ≠ 0))
    exact hnJP (le_of_pow_le_prime hP hle)
  · have hP3 : P ^ 3 = P ^ (2 * k) * P ^ (3 - 2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hP3, mul_assoc] at heq
    have hcancel : P ^ (3 - 2 * k) * J ^ 3 = S :=
      mul_left_cancel₀ (pow_ne_zero (2 * k) hP0) heq
    have hle : S ≤ P := by
      rw [← hcancel]
      exact Ideal.mul_le_left.trans (Ideal.pow_le_self (by omega : 3 - 2 * k ≠ 0))
    exact hnSP hle

private lemma ramified_of_primitive_cube_le_prime {D : ℕ} (hD : IsNegFundDisc D)
    {I : Ideal (quadInt D)} (hI_ne : I ≠ ⊥) (hprim : IsPrimitiveMaxIdeal D I)
    {p : ℕ} (hp : p.Prime) (hI3 : I ^ 3 ≤ Ideal.span {(p : quadInt D)}) :
    ∃ P J : Ideal (quadInt D),
      P.IsPrime ∧ P ≠ ⊥ ∧
      Ideal.span {(p : quadInt D)} = P ^ 2 ∧
      maxIdealNorm D P = p ∧
      I = P * J ∧ J ≠ ⊥ ∧ ¬ J ≤ P := by
  have hp_ne : (p : quadInt D) ≠ 0 := by
    intro h0
    have hc : ((algebraMap (quadInt D) (quadField D) (p : quadInt D) : quadField D) : ℂ) = 0 := by
      simp [h0]
    simp [hp.ne_zero] at hc
  have hspan_ne : Ideal.span {(p : quadInt D)} ≠ ⊥ := by
    intro h0
    exact hp_ne (Ideal.span_singleton_eq_bot.mp h0)
  rcases ((quadInt_prime_splitting D hD).1 p hp).1 with
    ⟨_, hP, _, _⟩ | ⟨_, P, hP, hP2, hPnorm, _, _⟩ | ⟨_, P, hP, hP', hne, hPP', _, _⟩
  · exact absurd (le_of_pow_le_prime hP hI3) (hprim p hp.one_lt)
  · have hP_ne : P ≠ ⊥ := by
      intro h0
      apply hspan_ne
      rw [hP2, h0, sq, Ideal.mul_bot]
    have hIP : I ≤ P :=
      le_of_pow_le_prime hP (hI3.trans (hP2 ▸ Ideal.pow_le_self (by norm_num : 2 ≠ 0)))
    obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIP
    have hJ_ne : J ≠ ⊥ := by
      intro h0
      exact hI_ne (by rw [hIJ, h0, Ideal.mul_bot])
    have hnJP : ¬ J ≤ P := by
      intro hJP
      apply hprim p hp.one_lt
      calc I = P * J := hIJ
        _ ≤ P * P := Ideal.mul_mono_right hJP
        _ = P ^ 2 := (sq P).symm
        _ = Ideal.span {(p : quadInt D)} := hP2.symm
    exact ⟨P, J, hP, hP_ne, hP2, hPnorm, hIJ, hJ_ne, hnJP⟩
  · have hP_ne : P ≠ ⊥ := by
      intro h0
      apply hspan_ne
      rw [hPP', h0, Ideal.bot_mul]
    have hP'_ne : Ideal.map (maxOrderConj D).toRingHom P ≠ ⊥ := by
      intro h0
      apply hspan_ne
      rw [hPP', h0, Ideal.mul_bot]
    have hIP : I ≤ P :=
      le_of_pow_le_prime hP (hI3.trans (hPP' ▸ Ideal.mul_le_left))
    have hIP' : I ≤ Ideal.map (maxOrderConj D).toRingHom P :=
      le_of_pow_le_prime hP' (hI3.trans (hPP' ▸ Ideal.mul_le_right))
    exact absurd (hPP'.symm ▸ le_mul_of_le_of_le_distinct_prime hP hP_ne hP' hP'_ne hne hIP hIP')
      (hprim p hp.one_lt)

private lemma not_cube_le_prime_sq_of_primitive {D : ℕ} (hD : IsNegFundDisc D)
    {I : Ideal (quadInt D)} (hI_ne : I ≠ ⊥) (hprim : IsPrimitiveMaxIdeal D I)
    {p : ℕ} (hp : p.Prime) (h4 : I ^ 3 ≤ Ideal.span {((p ^ 2 : ℕ) : quadInt D)}) : False := by
  have h1 : I ^ 3 ≤ Ideal.span {(p : quadInt D)} := by
    refine h4.trans ?_
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨(p : quadInt D), by push_cast; ring⟩
  obtain ⟨P, J, hP, hP_ne, hP2, _, hIJ, _, hnJP⟩ :=
    ramified_of_primitive_cube_le_prime hD hI_ne hprim hp h1
  have hP4 : Ideal.span {((p ^ 2 : ℕ) : quadInt D)} = P ^ 4 := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, hP2, ← pow_mul]
  rw [hP4] at h4
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr h4
  have heq : P ^ 3 * J ^ 3 = P ^ 3 * (P * K) := by
    calc P ^ 3 * J ^ 3 = (P * J) ^ 3 := (mul_pow P J 3).symm
      _ = I ^ 3 := by rw [← hIJ]
      _ = P ^ 4 * K := hK
      _ = P ^ 3 * (P * K) := by ring
  have hP0 : P ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hcancel : J ^ 3 = P * K := mul_left_cancel₀ (pow_ne_zero 3 hP0) heq
  exact hnJP (le_of_pow_le_prime hP (hcancel ▸ Ideal.mul_le_left))

private lemma not_cube_eq_natCast_of_primitive {D : ℕ} (hD : IsNegFundDisc D)
    {I : Ideal (quadInt D)} (hI_ne : I ≠ ⊥) (hprim : IsPrimitiveMaxIdeal D I)
    {m : ℕ} (hm : 2 ≤ m) (hcube : I ^ 3 = Ideal.span {(m : quadInt D)}) : False := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hI3 : I ^ 3 ≤ Ideal.span {(p : quadInt D)} := by
    rw [hcube, Ideal.span_singleton_le_span_singleton]
    obtain ⟨q, hq⟩ := hpm
    exact ⟨(q : quadInt D), by rw [hq, Nat.cast_mul]⟩
  obtain ⟨P, J, hP, hP_ne, hP2, _, hIJ, _, hnJP⟩ :=
    ramified_of_primitive_cube_le_prime hD hI_ne hprim hp hI3
  set k := m.factorization p
  set r := m / p ^ k
  have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
  have hpr : ¬ p ∣ r := Nat.not_dvd_ordCompl hp (by omega)
  have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
  have hnrP : ¬ Ideal.span {(r : quadInt D)} ≤ P := by
    intro hrP
    have hr_mem : (r : quadInt D) ∈ P := hrP (Ideal.subset_span (Set.mem_singleton _))
    have hp_mem : (p : quadInt D) ∈ P := by
      have : Ideal.span {(p : quadInt D)} ≤ P := hP2 ▸ Ideal.pow_le_self (by norm_num : 2 ≠ 0)
      exact this (Ideal.subset_span (Set.mem_singleton _))
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p r + (r : ℤ) * Nat.gcdB p r := by
      have h := Nat.gcd_eq_gcd_ab p r
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have h1_mem : (1 : quadInt D) ∈ P := by
      have hcast : (1 : quadInt D) =
          (p : quadInt D) * (Nat.gcdA p r : quadInt D) +
          (r : quadInt D) * (Nat.gcdB p r : quadInt D) := by
        simpa using congrArg (Int.cast : ℤ → quadInt D) hbez
      rw [hcast]
      exact add_mem (P.mul_mem_right _ hp_mem) (P.mul_mem_right _ hr_mem)
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1_mem isUnit_one)
  have hspan_m : Ideal.span {(m : quadInt D)} = P ^ (2 * k) * Ideal.span {(r : quadInt D)} := by
    rw [← hm_eq, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton,
      Nat.cast_pow, ← Ideal.span_singleton_pow, hP2, ← pow_mul]
  have heq : P ^ 3 * J ^ 3 = P ^ (2 * k) * Ideal.span {(r : quadInt D)} := by
    rw [← mul_pow, ← hIJ, hcube, hspan_m]
  exact not_pow_three_mul_eq_even_pow_mul hP hP_ne hnJP hnrP heq

private lemma span_le_natCast_of_div_quadOrder {D : ℕ} (hD : IsNegFundDisc D)
    (e : quadOrder D ≃+* quadInt D)
    (he : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ))
    {β : quadInt D} {w t : ℤ}
    (hβ : ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ) =
      ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2)
    {n : ℕ} {w' t' : ℤ} (hw : w = (n : ℤ) * w') (ht : t = (n : ℤ) * t')
    (hmod : w' ≡ t' * (D : ℤ) [ZMOD 2]) :
    Ideal.span {β} ≤ Ideal.span {(n : quadInt D)} := by
  have hD_neg := isNegDisc_of_isNegFundDisc hD
  have hmem : ((w' : ℂ) + (t' : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2 ∈ quadOrder D :=
    ((quadOrder_mem_iff D 1 D hD_neg hD le_rfl (by ring)).2.1 w' t').mpr hmod
  let α : quadInt D := e ⟨((w' : ℂ) + (t' : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2, hmem⟩
  have hfac : β = (n : quadInt D) * α := by
    apply quadInt_toComplex_eq
    rw [map_mul, map_natCast, IntermediateField.coe_mul, quadField_coe_natCast,
      he, hβ, hw, ht]
    push_cast
    ring
  rw [Ideal.span_singleton_le_span_singleton]
  exact ⟨α, hfac⟩

private lemma exists_cube_generator {D : ℕ} {I : Ideal (quadInt D)}
    {c : ClassGroup (quadInt D)} (hc3 : c ∈ cl3Subgroup D)
    (hrep : RepresentsMaxClass D I c⁻¹) :
    ∃ β : quadInt D, β ≠ 0 ∧ I ^ 3 = Ideal.span {β} := by
  obtain ⟨u, hu, huc⟩ := hrep
  have hcube1 : ClassGroup.mk (FractionRing (quadInt D)) (u ^ 3) = 1 := by
    rw [map_pow, huc, inv_pow]
    have h3 : c ^ 3 = 1 := hc3
    rw [h3, inv_one]
  have hu3 : ((u ^ 3 : (FractionalIdeal (nonZeroDivisors (quadInt D))
      (FractionRing (quadInt D)))ˣ) :
      FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) =
      ((I ^ 3 : Ideal (quadInt D)) :
        FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) := by
    rw [Units.val_pow_eq_pow_val, hu, FractionalIdeal.coeIdeal_pow]
  obtain ⟨x, hx⟩ := ClassGroup.mk_eq_one_iff.mp hcube1
  have hx_sub : (((I ^ 3 : Ideal (quadInt D)) :
      FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) :
      Submodule (quadInt D) (FractionRing (quadInt D))) =
      Submodule.span (quadInt D) {x} := by
    rw [← hu3, hx]
  have hx_mem : x ∈ ((I ^ 3 : Ideal (quadInt D)) :
      FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) := by
    change x ∈ (((I ^ 3 : Ideal (quadInt D)) :
      FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) :
      Submodule (quadInt D) (FractionRing (quadInt D)))
    rw [hx_sub]
    exact Submodule.subset_span (Set.mem_singleton x)
  obtain ⟨β, hβ_mem, hβx⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx_mem
  have hI3_eq : I ^ 3 = Ideal.span {β} := by
    apply le_antisymm
    · intro a ha
      have ha_mem : algebraMap (quadInt D) (FractionRing (quadInt D)) a ∈
          Submodule.span (quadInt D) {x} := by
        rw [← hx_sub]
        exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha, rfl⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha_mem
      rw [Algebra.smul_def, ← hβx, ← map_mul] at hr
      have har : r * β = a := IsFractionRing.injective (quadInt D) (FractionRing (quadInt D)) hr
      rw [Ideal.mem_span_singleton]
      exact ⟨r, by rw [← har, mul_comm]⟩
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hβ_mem)
  refine ⟨β, ?_, hI3_eq⟩
  intro h0
  have hbot : I ^ 3 = ⊥ := by simpa [h0] using hI3_eq
  rw [hbot, FractionalIdeal.coeIdeal_bot] at hu3
  exact (u ^ 3).ne_zero hu3

private lemma ideal_eq_of_cube_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I₁ I₂ : Ideal R} (h : I₁ ^ 3 = I₂ ^ 3) : I₁ = I₂ := by
  classical
  by_cases h1 : I₁ = 0
  · rw [h1, zero_pow (by norm_num : 3 ≠ 0), Ideal.zero_eq_bot] at h
    have h2 : I₂ ≤ ⊥ := le_of_pow_le_prime Ideal.isPrime_bot h.symm.le
    rw [h1, Ideal.zero_eq_bot, le_bot_iff.mp h2]
  · have h2 : I₂ ≠ 0 := by
      intro h2
      rw [h2, zero_pow (by norm_num : 3 ≠ 0), Ideal.zero_eq_bot] at h
      have h1' : I₁ ≤ ⊥ := le_of_pow_le_prime Ideal.isPrime_bot h.le
      exact h1 (by rw [Ideal.zero_eq_bot, le_bot_iff.mp h1'])
    have hnf : UniqueFactorizationMonoid.normalizedFactors (I₁ ^ 3) =
        UniqueFactorizationMonoid.normalizedFactors (I₂ ^ 3) := congrArg _ h
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow] at hnf
    have hnf' : UniqueFactorizationMonoid.normalizedFactors I₁ =
        UniqueFactorizationMonoid.normalizedFactors I₂ := by
      ext P
      have hc := congrArg (Multiset.count P) hnf
      simp only [Multiset.count_nsmul] at hc
      omega
    have hassoc : Associated I₁ I₂ :=
      (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors h1 h2).mpr
        hnf'
    obtain ⟨u, hu⟩ := hassoc
    have hu_top : (u : Ideal R) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
    rw [← hu, hu_top, Ideal.mul_top]

theorem cuspidal_cube_generator_props :
    (∀ (D : ℕ), IsNegFundDisc D →
      ∀ (c : ClassGroup (quadInt D)), c ∈ cl3Subgroup D → c ≠ 1 →
        (∃! f : ℤ × ℤ × ℤ,
          IsReducedForm D f.1 f.2.1 f.2.2 ∧
          RepresentsMaxClass D (formMaxIdeal D f.1 f.2.1) c⁻¹) ∧
        (∀ a₀ b₀ c₀ : ℤ,
          IsReducedForm D a₀ b₀ c₀ →
          RepresentsMaxClass D (formMaxIdeal D a₀ b₀) c⁻¹ →
          IsPrimitiveMaxIdeal D (formMaxIdeal D a₀ b₀) ∧
          (maxIdealNorm D (formMaxIdeal D a₀ b₀) : ℤ) = a₀ ∧
          2 ≤ a₀ ∧
          (cmPointMax D c).im = Real.sqrt (D : ℝ) / (2 * (a₀ : ℝ)) ∧
          ∃ (w₀ t₀ : ℤ) (β₀ : quadInt D),
            1 ≤ t₀ ∧
            ((algebraMap (quadInt D) (quadField D) β₀ : quadField D) : ℂ) =
              ((w₀ : ℂ) + (t₀ : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2 ∧
            (formMaxIdeal D a₀ b₀) ^ 3 = Ideal.span {β₀} ∧
            w₀ ^ 2 + (D : ℤ) * t₀ ^ 2 = 4 * a₀ ^ 3 ∧
            Nat.gcd w₀.natAbs t₀.natAbs ∣ 2 * a₀.natAbs)) ∧
    (∀ (D₁ D₂ : ℕ), IsNegFundDisc D₁ → IsNegFundDisc D₂ →
      ∀ (c₁ : ClassGroup (quadInt D₁)) (c₂ : ClassGroup (quadInt D₂)),
        c₁ ∈ cl3Subgroup D₁ → c₁ ≠ 1 →
        c₂ ∈ cl3Subgroup D₂ → c₂ ≠ 1 →
        ∀ (I₁ : Ideal (quadInt D₁)) (I₂ : Ideal (quadInt D₂))
          (a₀₁ w₀₁ t₀₁ : ℤ) (β₁ : quadInt D₁)
          (a₀₂ w₀₂ t₀₂ : ℤ) (β₂ : quadInt D₂),
          RepresentsMaxClass D₁ I₁ c₁⁻¹ →
          1 ≤ t₀₁ →
          ((algebraMap (quadInt D₁) (quadField D₁) β₁ : quadField D₁) : ℂ) =
            ((w₀₁ : ℂ) + (t₀₁ : ℂ) * (Complex.I * (Real.sqrt (D₁ : ℝ) : ℂ))) / 2 →
          I₁ ^ 3 = Ideal.span {β₁} →
          w₀₁ ^ 2 + (D₁ : ℤ) * t₀₁ ^ 2 = 4 * a₀₁ ^ 3 →
          RepresentsMaxClass D₂ I₂ c₂⁻¹ →
          1 ≤ t₀₂ →
          ((algebraMap (quadInt D₂) (quadField D₂) β₂ : quadField D₂) : ℂ) =
            ((w₀₂ : ℂ) + (t₀₂ : ℂ) * (Complex.I * (Real.sqrt (D₂ : ℝ) : ℂ))) / 2 →
          I₂ ^ 3 = Ideal.span {β₂} →
          w₀₂ ^ 2 + (D₂ : ℤ) * t₀₂ ^ 2 = 4 * a₀₂ ^ 3 →
          (a₀₁, w₀₁, t₀₁) = (a₀₂, w₀₂, t₀₂) →
          D₁ = D₂ ∧ HEq c₁ c₂) := by
  constructor
  · intro D hD c hc3 hc1
    have hD_neg : IsNegDisc D := isNegDisc_of_isNegFundDisc hD
    have hred_all := (reducedForm_unique D hD_neg).2.2 hD
    constructor
    · obtain ⟨a₀, b₀, c₀, hred, hrep⟩ := (hred_all.2.2.2.1 c).2.2.2.1
      refine ⟨(a₀, b₀, c₀), ⟨hred, hrep⟩, ?_⟩
      rintro ⟨a₁, b₁, c₁⟩ ⟨hred₁, hrep₁⟩
      obtain ⟨ha, hb, hc⟩ := hred_all.2.2.1 a₁ b₁ c₁ a₀ b₀ c₀ c⁻¹ hred₁ hred hrep₁ hrep
      simp [ha, hb, hc]
    · intro a₀ b₀ c₀ hred hrep
      obtain ⟨e, φ, he, hφ⟩ := hred_all.1
      have hmap_form :
          Ideal.map e.toRingHom (formIdeal D a₀ b₀) = formMaxIdeal D a₀ b₀ :=
        (hred_all.2.1 e φ he (fun I cl h => (hφ I cl).mp h)).1 a₀ b₀
      have ⟨ha₀, hdisc, hprim_gcd, _, _, _⟩ := hred
      have hfi := formIdeal_mul_conj D a₀ b₀ c₀ hD_neg ha₀ hdisc hprim_gcd
      set I := formMaxIdeal D a₀ b₀
      have hprim_I : IsPrimitiveMaxIdeal D I := by
        rw [← hmap_form]
        exact isPrimitiveMaxIdeal_map_equiv e hfi.2.2.1
      have hnorm_I : (maxIdealNorm D I : ℤ) = a₀ := by
        rw [← hmap_form, maxIdealNorm_map_equiv]
        exact hfi.1.2.2.2.2
      have hnorm_I_nat : maxIdealNorm D I = a₀.natAbs := by
        omega
      have ha2 : 2 ≤ a₀ := by
        by_contra hlt
        have ha1 : a₀ = 1 := by omega
        have h1_mem : (1 : quadOrder D) ∈ formIdeal D a₀ b₀ := by
          rw [hfi.1.2.2.1]
          exact ⟨1, 0, by simp [ha1]⟩
        have htop_ord : formIdeal D a₀ b₀ = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one
        have htop_I : I = ⊤ := by
          rw [← hmap_form, htop_ord]
          exact Ideal.map_top e.toRingHom
        obtain ⟨u, hu, huc⟩ := hrep
        have hu1 : u = 1 := Units.ext (by
          rw [Units.val_one, hu, htop_I]
          ext x
          simp only [FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_one_iff,
            Submodule.mem_top, true_and])
        rw [hu1, map_one] at huc
        exact hc1 (inv_eq_one.mp huc.symm)
      have him : (cmPointMax D c).im = Real.sqrt (D : ℝ) / (2 * (a₀ : ℝ)) :=
        ((hred_all.2.2.2.1 c).2.2.2.2 a₀ b₀ c₀ hred hrep).2.2
      refine ⟨hprim_I, hnorm_I, ha2, him, ?_⟩
      have hI_ne : I ≠ ⊥ := by
        intro h0
        obtain ⟨u, hu, _⟩ := hrep
        rw [h0, FractionalIdeal.coeIdeal_bot] at hu
        exact u.ne_zero hu
      obtain ⟨β, hβ_ne, hcube⟩ := exists_cube_generator hc3 hrep
      let ξ : quadOrder D := e.symm β
      have hξ_ne : ξ ≠ 0 := by
        intro h0
        apply hβ_ne
        calc β = e ξ := (e.apply_symm_apply β).symm
          _ = 0 := by rw [h0, map_zero]
      obtain ⟨_, ⟨w, t, hξ_eq, hξ_norm⟩, _⟩ := (quadOrder_norm_eq_index D hD_neg).2.1 ξ hξ_ne
      have hβ_eq : ((algebraMap (quadInt D) (quadField D) β : quadField D) : ℂ) =
          ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2 := by
        have h1 := he ξ
        rw [e.apply_symm_apply] at h1
        exact h1.trans hξ_eq
      have hspan_map : Ideal.map e.toRingHom (Ideal.span {ξ}) = Ideal.span {β} := by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {e ξ} = Ideal.span {β}
        rw [e.apply_symm_apply]
      have hnorm_cube : maxIdealNorm D (I ^ 3) = maxIdealNorm D I ^ 3 := by
        have hmul := (quadInt_prime_splitting D hD).2.2.1.2
        have hI2_ne : I ^ 2 ≠ ⊥ := pow_ne_zero 2 hI_ne
        rw [show I ^ 3 = I ^ 2 * I by ring, hmul (I ^ 2) I hI2_ne hI_ne,
          sq, hmul I I hI_ne hI_ne]
        ring
      have hnorm_eq : w ^ 2 + (D : ℤ) * t ^ 2 = 4 * a₀ ^ 3 := by
        have h1 : idealNorm D (Ideal.span {ξ}) = maxIdealNorm D I ^ 3 := by
          rw [← maxIdealNorm_map_equiv e, hspan_map, ← hcube, hnorm_cube]
        rw [h1] at hξ_norm
        have h2 : ((maxIdealNorm D I ^ 3 : ℕ) : ℤ) = a₀ ^ 3 := by
          rw [Nat.cast_pow, hnorm_I]
        linarith
      have ht_ne : t ≠ 0 := by
        intro ht0
        rw [ht0] at hnorm_eq hβ_eq
        have hsq : w.natAbs ^ 2 = 4 * a₀.natAbs ^ 3 := by
          have hz : (w.natAbs : ℤ) ^ 2 = 4 * (a₀.natAbs : ℤ) ^ 3 := by
            rw [Int.natAbs_sq, show (a₀.natAbs : ℤ) = a₀ by omega]
            linarith
          exact_mod_cast hz
        have h2w : 2 ∣ w.natAbs :=
          Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ w.natAbs ^ 2 from ⟨2 * a₀.natAbs ^ 3, by omega⟩)
        set m := w.natAbs / 2
        have hm2 : 2 * m = w.natAbs := Nat.mul_div_cancel' h2w
        have hm_sq : m ^ 2 = a₀.natAbs ^ 3 := by nlinarith
        have ha3 : 8 ≤ a₀.natAbs ^ 3 :=
          le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega : 2 ≤ a₀.natAbs) 3)
        have hm2_ge : 2 ≤ m := by nlinarith
        have hspan_eq : Ideal.span {β} = Ideal.span {(m : quadInt D)} := by
          rcases Int.natAbs_eq w with hw | hw
          · have hβm : β = (m : quadInt D) := by
              apply quadInt_toComplex_eq
              rw [hβ_eq, map_natCast, quadField_coe_natCast, hw, ← hm2]
              push_cast
              ring
            rw [hβm]
          · have hβm : β = -(m : quadInt D) := by
              apply quadInt_toComplex_eq
              rw [hβ_eq, map_neg, map_natCast, IntermediateField.coe_neg,
                quadField_coe_natCast, hw, ← hm2]
              push_cast
              ring
            rw [hβm, Ideal.span_singleton_neg]
        exact not_cube_eq_natCast_of_primitive hD hI_ne hprim_I hm2_ge (hcube.trans hspan_eq)
      have hpos_gen : ∃ (w₀ t₀ : ℤ) (β₀ : quadInt D),
          1 ≤ t₀ ∧
          ((algebraMap (quadInt D) (quadField D) β₀ : quadField D) : ℂ) =
            ((w₀ : ℂ) + (t₀ : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2 ∧
          I ^ 3 = Ideal.span {β₀} ∧
          w₀ ^ 2 + (D : ℤ) * t₀ ^ 2 = 4 * a₀ ^ 3 := by
        by_cases htp : 0 < t
        · exact ⟨w, t, β, by omega, hβ_eq, hcube, hnorm_eq⟩
        · refine ⟨-w, -t, -β, by omega, ?_, ?_, ?_⟩
          · rw [map_neg, IntermediateField.coe_neg, hβ_eq]
            push_cast
            ring
          · rw [hcube, Ideal.span_singleton_neg]
          · linarith
      obtain ⟨w₀, t₀, β₀, ht₀, hβ₀_eq, hcube₀, hnorm₀⟩ := hpos_gen
      refine ⟨w₀, t₀, β₀, ht₀, hβ₀_eq, hcube₀, hnorm₀, ?_⟩
      have hwt_mod : w₀ ≡ t₀ * (D : ℤ) [ZMOD 2] := by
        have hhe : ((algebraMap (quadInt D) (quadField D) β₀ : quadField D) : ℂ) =
            ((e.symm β₀ : quadOrder D) : ℂ) := by
          simpa [e.apply_symm_apply] using he (e.symm β₀)
        have hmem : ((w₀ : ℂ) + (t₀ : ℂ) * (Complex.I * (Real.sqrt (D : ℝ) : ℂ))) / 2 ∈
            quadOrder D := by
          rw [← hβ₀_eq, hhe]
          exact (e.symm β₀).2
        exact ((quadOrder_mem_iff D 1 D hD_neg hD le_rfl (by ring)).2.1 w₀ t₀).mp hmem
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      by_cases hk0 : k = 0
      · simp [hk0]
      have hpk_w : (p : ℤ) ^ k ∣ w₀ := by
        have h : p ^ k ∣ w₀.natAbs := hpk.trans (Nat.gcd_dvd_left _ _)
        exact_mod_cast Int.natCast_dvd.mpr h
      have hpk_t : (p : ℤ) ^ k ∣ t₀ := by
        have h : p ^ k ∣ t₀.natAbs := hpk.trans (Nat.gcd_dvd_right _ _)
        exact_mod_cast Int.natCast_dvd.mpr h
      by_cases hp2 : p = 2
      · subst hp2
        by_cases hk1 : k = 1
        · subst hk1
          exact dvd_mul_right 2 a₀.natAbs
        · by_cases hk2 : k = 2
          · subst hk2
            obtain ⟨w₁, hw₁⟩ := hpk_w
            obtain ⟨t₁, ht₁⟩ := hpk_t
            have hle2 : I ^ 3 ≤ Ideal.span {(2 : quadInt D)} := by
              rw [hcube₀]
              refine span_le_natCast_of_div_quadOrder hD e he hβ₀_eq
                (n := 2) (w' := 2 * w₁) (t' := 2 * t₁)
                (by push_cast; norm_num at hw₁; linarith)
                (by push_cast; norm_num at ht₁; linarith) ?_
              rw [Int.ModEq, mul_assoc]
              omega
            obtain ⟨P, J, _, hP_ne, _, hPnorm, hIJ, hJ_ne, _⟩ :=
              ramified_of_primitive_cube_le_prime hD hI_ne hprim_I hp hle2
            have h2a : 2 ∣ a₀.natAbs := by
              rw [← hnorm_I_nat, hIJ, (quadInt_prime_splitting D hD).2.2.1.2 P J hP_ne hJ_ne,
                hPnorm]
              exact dvd_mul_right 2 _
            obtain ⟨q, hq⟩ := h2a
            exact ⟨q, by omega⟩
          · have hk3 : 3 ≤ k := by omega
            have h8w : (8 : ℤ) ∣ w₀ := (pow_dvd_pow (2 : ℤ) hk3).trans hpk_w
            have h8t : (8 : ℤ) ∣ t₀ := (pow_dvd_pow (2 : ℤ) hk3).trans hpk_t
            obtain ⟨w₁, hw₁⟩ := h8w
            obtain ⟨t₁, ht₁⟩ := h8t
            have hle4 : I ^ 3 ≤ Ideal.span {((2 ^ 2 : ℕ) : quadInt D)} := by
              rw [hcube₀]
              refine span_le_natCast_of_div_quadOrder hD e he hβ₀_eq
                (n := 2 ^ 2) (w' := 2 * w₁) (t' := 2 * t₁)
                (by push_cast; linarith) (by push_cast; linarith) ?_
              rw [Int.ModEq, mul_assoc]
              omega
            exact absurd hle4 (not_cube_le_prime_sq_of_primitive hD hI_ne hprim_I hp)
      · have hp_odd : Odd p := hp.odd_of_ne_two hp2
        have hodd_mod : ∀ {n : ℕ} {w' t' : ℤ}, Odd n →
            w₀ = (n : ℤ) * w' → t₀ = (n : ℤ) * t' → w' ≡ t' * (D : ℤ) [ZMOD 2] := by
          intro n w' t' hn hw ht
          have hn1 : (n : ℤ) % 2 = 1 := by
            obtain ⟨j, hj⟩ := hn
            omega
          rw [Int.ModEq] at hwt_mod ⊢
          rw [hw, ht, mul_assoc, Int.mul_emod, hn1, Int.mul_emod (n : ℤ) (t' * (D : ℤ)), hn1]
            at hwt_mod
          omega
        by_cases hk1 : k = 1
        · subst hk1
          rw [pow_one] at hpk_w hpk_t ⊢
          obtain ⟨w', hw'⟩ := hpk_w
          obtain ⟨t', ht'⟩ := hpk_t
          have hlep : I ^ 3 ≤ Ideal.span {(p : quadInt D)} := by
            rw [hcube₀]
            exact span_le_natCast_of_div_quadOrder hD e he hβ₀_eq hw' ht'
              (hodd_mod hp_odd hw' ht')
          obtain ⟨P, J, _, hP_ne, _, hPnorm, hIJ, hJ_ne, _⟩ :=
            ramified_of_primitive_cube_le_prime hD hI_ne hprim_I hp hlep
          have hpa : p ∣ a₀.natAbs := by
            rw [← hnorm_I_nat, hIJ, (quadInt_prime_splitting D hD).2.2.1.2 P J hP_ne hJ_ne,
              hPnorm]
            exact dvd_mul_right p _
          exact hpa.trans (dvd_mul_left a₀.natAbs 2)
        · have hk2 : 2 ≤ k := by omega
          have hp2w : ((p ^ 2 : ℕ) : ℤ) ∣ w₀ := by
            simpa [Nat.cast_pow] using (pow_dvd_pow (p : ℤ) hk2).trans hpk_w
          have hp2t : ((p ^ 2 : ℕ) : ℤ) ∣ t₀ := by
            simpa [Nat.cast_pow] using (pow_dvd_pow (p : ℤ) hk2).trans hpk_t
          obtain ⟨w', hw'⟩ := hp2w
          obtain ⟨t', ht'⟩ := hp2t
          have hlep2 : I ^ 3 ≤ Ideal.span {((p ^ 2 : ℕ) : quadInt D)} := by
            rw [hcube₀]
            exact span_le_natCast_of_div_quadOrder hD e he hβ₀_eq hw' ht'
              (hodd_mod (hp_odd.pow) hw' ht')
          exact absurd hlep2 (not_cube_le_prime_sq_of_primitive hD hI_ne hprim_I hp)
  · intro D₁ D₂ _ _ c₁ c₂ _ _ _ _ I₁ I₂ a₀₁ w₀₁ t₀₁ β₁ a₀₂ w₀₂ t₀₂ β₂
      hrep₁ ht₁ hβ₁ hcube₁ hnorm₁ hrep₂ ht₂ hβ₂ hcube₂ hnorm₂ htriple
    simp only [Prod.mk.injEq] at htriple
    obtain ⟨rfl, rfl, rfl⟩ := htriple
    have hD_eq : D₁ = D₂ := by
      have ht_sq_ne : t₀₁ ^ 2 ≠ 0 := by nlinarith
      have hmul : (D₁ : ℤ) * t₀₁ ^ 2 = (D₂ : ℤ) * t₀₁ ^ 2 := by linarith
      have hDz : (D₁ : ℤ) = (D₂ : ℤ) := mul_right_cancel₀ ht_sq_ne hmul
      exact_mod_cast hDz
    subst hD_eq
    refine ⟨rfl, heq_of_eq ?_⟩
    have hβ_eq : β₁ = β₂ :=
      quadInt_toComplex_eq (hβ₁.trans hβ₂.symm)
    have hI_eq : I₁ = I₂ :=
      ideal_eq_of_cube_eq (by rw [hcube₁, hβ_eq, ← hcube₂])
    obtain ⟨u₁, hu₁, hc₁⟩ := hrep₁
    obtain ⟨u₂, hu₂, hc₂⟩ := hrep₂
    have hu_eq : u₁ = u₂ := Units.ext (by rw [hu₁, hI_eq, ← hu₂])
    have hinv : c₁⁻¹ = c₂⁻¹ := by rw [← hc₁, hu_eq, hc₂]
    exact inv_injective hinv

end Cl3DhN2Lattice
end
