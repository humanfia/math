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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_syzygy_b
import Formal.Cl3DhN2Lattice.L_bijection_construct
import Formal.Cl3DhN2Lattice.P_bijection_2
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private abbrev FundTargetType :=
  {T : Σ D : ℕ, Ideal (quadInt D) × Ideal (quadInt D) //
    4 < T.1 ∧ IsNegFundDisc T.1 ∧
    IsPrimitiveMaxIdeal T.1 T.2.1 ∧ IsPrimitiveMaxIdeal T.1 T.2.2 ∧
    ¬ IsDegeneratePair T.1 T.2.1 T.2.2 ∧
    ∃ c : ClassGroup (quadInt T.1), c ∈ cl3Subgroup T.1 ∧
      RepresentsMaxClass T.1 T.2.1 c ∧ RepresentsMaxClass T.1 T.2.2 c⁻¹}

private lemma isNegDisc_of_isNegFundDisc {D : ℕ} (hD : IsNegFundDisc D) :
    IsNegDisc D ∧ (D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8) := by
  rcases hD with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨⟨by omega, Or.inr hmod⟩, Or.inl hmod⟩
  · rcases hm with hm1 | hm2
    · exact ⟨⟨by omega, Or.inl (by omega)⟩, Or.inr (Or.inl (by omega))⟩
    · exact ⟨⟨by omega, Or.inl (by omega)⟩, Or.inr (Or.inr (by omega))⟩

private lemma ringEquiv_unique {D : ℕ} {e₁ e₂ : quadOrder D ≃+* quadInt D}
    (he₁ : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e₁ x) : quadField D) : ℂ) = (x : ℂ))
    (he₂ : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e₂ x) : quadField D) : ℂ) = (x : ℂ)) :
    e₁ = e₂ := by
  apply RingEquiv.ext
  intro x
  apply IsFractionRing.injective (quadInt D) (quadField D)
  apply Subtype.ext
  rw [he₁ x, he₂ x]

private lemma ringEquiv_conj {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (he : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ))
    (x : quadOrder D) :
    e (orderConj D x) = maxOrderConj D (e x) := by
  apply IsFractionRing.injective (quadInt D) (quadField D)
  apply Subtype.ext
  rw [he, algebraMap_maxOrderConj]
  change starRingEnd ℂ (x : ℂ) =
    starRingEnd ℂ ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ)
  rw [he]

private lemma ringEquiv_symm_conj {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (he : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ))
    (y : quadInt D) :
    e.symm (maxOrderConj D y) = orderConj D (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply, ringEquiv_conj e he, e.apply_symm_apply]

private lemma ideal_map_symm_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I := by
  rw [Ideal.map_map]
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
    RingHom.ext fun x => e.symm_apply_apply x
  rw [hcomp, Ideal.map_id]

private lemma ideal_map_map_symm {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (J : Ideal S) :
    Ideal.map e.toRingHom (Ideal.map e.symm.toRingHom J) = J :=
  ideal_map_symm_map e.symm J

private lemma ideal_map_ringEquiv_conj {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (he : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ))
    (I : Ideal (quadOrder D)) :
    Ideal.map e.toRingHom (Ideal.map (orderConj D).toRingHom I) =
      Ideal.map (maxOrderConj D).toRingHom (Ideal.map e.toRingHom I) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x => ringEquiv_conj e he x

private lemma ideal_map_ringEquiv_symm_conj {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (he : ∀ x : quadOrder D,
      ((algebraMap (quadInt D) (quadField D) (e x) : quadField D) : ℂ) = (x : ℂ))
    (J : Ideal (quadInt D)) :
    Ideal.map e.symm.toRingHom (Ideal.map (maxOrderConj D).toRingHom J) =
      Ideal.map (orderConj D).toRingHom (Ideal.map e.symm.toRingHom J) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun y => ringEquiv_symm_conj e he y

private lemma ideal_map_maxOrderConj_invol {D : ℕ} (J : Ideal (quadInt D)) :
    Ideal.map (maxOrderConj D).toRingHom (Ideal.map (maxOrderConj D).toRingHom J) = J := by
  rw [Ideal.map_map]
  have hcomp : (maxOrderConj D).toRingHom.comp (maxOrderConj D).toRingHom =
      RingHom.id (quadInt D) :=
    RingHom.ext fun x => (maxOrderConj D).symm_apply_apply x
  rw [hcomp, Ideal.map_id]

private lemma maxIdealNorm_map_equiv {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (I : Ideal (quadOrder D)) :
    maxIdealNorm D (Ideal.map e.toRingHom I) = idealNorm D I := by
  unfold maxIdealNorm idealNorm
  exact (Nat.card_congr (Ideal.quotientEquiv I (Ideal.map e.toRingHom I) e rfl).toEquiv).symm

private lemma idealNorm_map_symm {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (J : Ideal (quadInt D)) :
    idealNorm D (Ideal.map e.symm.toRingHom J) = maxIdealNorm D J := by
  rw [← maxIdealNorm_map_equiv e, ideal_map_map_symm]

private lemma maxIdealNorm_conj {D : ℕ} (J : Ideal (quadInt D)) :
    maxIdealNorm D (Ideal.map (maxOrderConj D).toRingHom J) = maxIdealNorm D J := by
  unfold maxIdealNorm
  exact (Nat.card_congr
    (Ideal.quotientEquiv J (Ideal.map (maxOrderConj D).toRingHom J) (maxOrderConj D) rfl).toEquiv).symm

private lemma isPrimitiveMaxIdeal_map_equiv {D : ℕ} (e : quadOrder D ≃+* quadInt D)
    (I : Ideal (quadOrder D)) :
    IsPrimitiveMaxIdeal D (Ideal.map e.toRingHom I) ↔ IsPrimitiveIdeal D I := by
  constructor
  · intro h m hm hle
    apply h m hm
    calc Ideal.map e.toRingHom I
        ≤ Ideal.map e.toRingHom (Ideal.span {(m : quadOrder D)}) := Ideal.map_mono hle
      _ = Ideal.span {(m : quadInt D)} := by
          rw [Ideal.map_span, Set.image_singleton]
          simp
  · intro h m hm hle
    apply h m hm
    have hle' := Ideal.map_mono (f := e.symm.toRingHom) hle
    rw [ideal_map_symm_map, Ideal.map_span, Set.image_singleton] at hle'
    simpa using hle'

private lemma ne_bot_of_isPrimitiveMaxIdeal {D : ℕ} {J : Ideal (quadInt D)}
    (h : IsPrimitiveMaxIdeal D J) : J ≠ ⊥ := by
  intro hbot
  exact h 2 (by norm_num) (hbot ▸ bot_le)

private lemma ideal_map_equiv_ne_bot {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} (hI : I ≠ ⊥) :
    Ideal.map e.toRingHom I ≠ ⊥ := by
  intro hbot
  apply hI
  rw [← ideal_map_symm_map e I, hbot, Ideal.map_bot]

private lemma eq_zero_of_span_eq_int {D : ℕ} (hD4 : 4 < D) (hD : IsNegFundDisc D)
    {e : quadOrder D ≃+* quadInt D} {α : quadOrder D} {q : ℚ} {v m : ℤ}
    (hα : (α : ℂ) = ((q : ℂ) + (v : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hspan : Ideal.span {e α} = Ideal.span {(m : quadInt D)}) : v = 0 := by
  have hspan' : Ideal.span {α} = Ideal.span {(m : quadOrder D)} := by
    have h := congrArg (Ideal.map e.symm.toRingHom) hspan
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at h
    simpa using h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan'
  have hu1 : u = 1 ∨ u = -1 :=
    (quadOrder_mem_iff D 1 D (isNegDisc_of_isNegFundDisc hD).1 hD le_rfl (by ring)).2.2.2.1 hD4 u
  have him0 : (α : ℂ).im = 0 := by
    rcases hu1 with rfl | rfl
    · have hαm : (α : ℂ) = (m : ℂ) := by
        have := congrArg (fun x : quadOrder D => (x : ℂ)) hu
        simpa using this
      rw [hαm]
      simp
    · have hαm : (α : ℂ) = -(m : ℂ) := by
        have := congrArg (fun x : quadOrder D => (x : ℂ)) hu
        have h' : -(α : ℂ) = (m : ℂ) := by simpa using this
        linear_combination -h'
      rw [hαm]
      simp
  have him : (α : ℂ).im = (v : ℝ) * Real.sqrt D / 2 := by
    rw [hα]
    have hq : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
    have hv : (v : ℂ) = ((v : ℝ) : ℂ) := by norm_cast
    rw [hq, hv]
    simp [Complex.div_ofNat_im]
  have hsqrt : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (by positivity)
  have hvR : (v : ℝ) = 0 := by
    have hmul : (v : ℝ) * Real.sqrt D = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hsqrt.ne'
  exact_mod_cast hvR

private lemma ne_zero_of_not_span_int {D : ℕ} (hD : IsNegFundDisc D)
    {e : quadOrder D ≃+* quadInt D} {α : quadOrder D} {a b : ℤ}
    (hα : (α : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (h : ¬ ∃ m : ℤ, Ideal.span {e α} = Ideal.span {(m : quadInt D)}) : b ≠ 0 := by
  intro hb
  subst hb
  have hmem : ((a : ℂ) + ((0 : ℤ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D :=
    hα ▸ α.2
  have hmod :=
    ((quadOrder_mem_iff D 1 D (isNegDisc_of_isNegFundDisc hD).1 hD le_rfl (by ring)).2.1 a 0).mp
      hmem
  have hdvd : (2 : ℤ) ∣ a := by
    have h' := Int.modEq_iff_dvd.mp hmod
    simpa using h'
  obtain ⟨m, rfl⟩ := hdvd
  apply h
  refine ⟨m, ?_⟩
  have hαm : α = (m : quadOrder D) := by
    apply Subtype.ext
    rw [hα]
    push_cast
    ring
  rw [hαm, map_intCast]

private lemma quadOrder_exists_coords {D : ℕ} (hD : IsNegFundDisc D) (α : quadOrder D) :
    ∃ a b : ℤ,
      (α : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (2 : ℤ) ∣ a - b * (D : ℤ) := by
  obtain ⟨m, n, hmn⟩ := ((quadField_ringOfIntegers_eq.2.1 D hD).2 (α : ℂ)).mp α.2
  refine ⟨2 * m + n * (D : ℤ), n, ?_, ⟨m, by ring⟩⟩
  rw [hmn]
  push_cast
  ring

private lemma quadOrder_ne_zero_of_im_ne_zero {D : ℕ} (hD1 : 1 ≤ D) {ξ : quadOrder D}
    {a b : ℤ} (hξ : (ξ : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hb : b ≠ 0) : ξ ≠ 0 := by
  intro h0
  apply hb
  have h0c : (ξ : ℂ) = 0 := congrArg (fun t : quadOrder D => (t : ℂ)) h0
  have hlin : ((a / 2 : ℚ) : ℂ) + ((b / 2 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
      ((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
    push_cast
    linear_combination h0c - hξ
  have hq := ((quadField_ringOfIntegers_eq.1 D hD1).2.2.2.1 _ _ _ _ hlin).2
  exact_mod_cast (show (b : ℚ) = 0 by linarith)

private lemma star_half_coord {D : ℕ} (a b : ℤ) :
    starRingEnd ℂ (((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) =
      ((a : ℂ) - (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
  rw [map_div₀, map_add, map_mul, map_mul, map_ofNat]
  simp
  ring

private lemma quadOrder_conj_mul_self {D : ℕ} (hD : IsNegDisc D) {α : quadOrder D} (hα0 : α ≠ 0)
    {a b : ℤ} (hα : (α : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) :
    4 * (idealNorm D (Ideal.span {α}) : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2 ∧
    starRingEnd ℂ (α : ℂ) * (α : ℂ) = (idealNorm D (Ideal.span {α}) : ℂ) := by
  have hnorm := ((quadOrder_norm_eq_index D hD).2.1 α hα0).2.2 a b hα
  refine ⟨hnorm, ?_⟩
  have hsq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hnormC : (4 : ℂ) * (idealNorm D (Ideal.span {α}) : ℂ) =
      (a : ℂ) ^ 2 + (D : ℂ) * (b : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  rw [hα, star_half_coord]
  linear_combination (-(b : ℂ) ^ 2 / 4) * hsq - (1 / 4 : ℂ) * hnormC

private lemma quadAlg_mul_of_complex {D : ℕ} (hD1 : 1 ≤ D) (a₁ b₁ a₂ b₂ a₃ b₃ c : ℚ)
    (h : (((a₁ : ℂ) + (b₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) *
         (((a₂ : ℂ) + (b₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2) =
         (c : ℂ) * (((a₃ : ℂ) + (b₃ : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)) :
    (⟨a₁ / 2, b₁ / 2⟩ : SyzygyAlgebra (D : ℚ)) * (⟨a₂ / 2, b₂ / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      c • (⟨a₃ / 2, b₃ / 2⟩ : SyzygyAlgebra (D : ℚ)) := by
  have hsq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hlin :
      (((a₁ * a₂ - (D : ℚ) * b₁ * b₂) / 4 : ℚ) : ℂ) +
        (((a₁ * b₂ + b₁ * a₂) / 4 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
      ((c * a₃ / 2 : ℚ) : ℂ) +
        ((c * b₃ / 2 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
    push_cast
    linear_combination h - ((b₁ : ℂ) * (b₂ : ℂ) / 4) * hsq
  obtain ⟨hre, him⟩ := (quadField_ringOfIntegers_eq.1 D hD1).2.2.2.1 _ _ _ _ hlin
  apply QuadraticAlgebra.ext
  · simp
    linarith
  · simp
    linarith

private lemma ideal_span_mul_cancel {R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    {I J : Ideal R} (h : Ideal.span {c} * I = Ideal.span {c} * J) : I = J := by
  have hmem : ∀ (A : Ideal R) (x : R), c * x ∈ Ideal.span {c} * A → x ∈ A := by
    intro A x hx
    have hsub : Ideal.span {c} * A ≤ Submodule.map (LinearMap.mulLeft R c) A := by
      rw [Ideal.mul_le]
      intro r hr a ha
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨k * a, A.mul_mem_left k ha, by simp [mul_assoc]⟩
    obtain ⟨a, ha, hca⟩ := hsub hx
    simp only [LinearMap.mulLeft_apply] at hca
    exact (mul_left_cancel₀ hc hca) ▸ ha
  ext x
  exact ⟨fun hx => hmem J x (h ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) hx),
    fun hx => hmem I x (h.symm ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) hx)⟩

private lemma le_of_pow_three_le_prime {R : Type*} [CommRing R] {I P : Ideal R}
    (hP : P.IsPrime) (h : I ^ 3 ≤ P) : I ≤ P := by
  rw [show I ^ 3 = I * (I * I) by ring] at h
  rcases hP.mul_le.mp h with h1 | h2
  · exact h1
  · rcases hP.mul_le.mp h2 with h3 | h4 <;> assumption

private lemma not_pow_three_le_span_prime {D p : ℕ} (hD : IsNegFundDisc D) (hp : p.Prime)
    (hndvd : ¬ p ∣ D) {J : Ideal (quadInt D)} (hprim : IsPrimitiveMaxIdeal D J) :
    ¬ J ^ 3 ≤ Ideal.span {(p : quadInt D)} := by
  intro hJ3
  have hsplit := ((quadInt_prime_splitting D hD).1 p hp).1
  rcases hsplit with ⟨_, hprime, _, _⟩ | ⟨hdvd, _⟩ | ⟨_, P, hP, hQ, hne, hfac, _, _⟩
  · exact hprim p hp.one_lt (le_of_pow_three_le_prime hprime hJ3)
  · exact hndvd hdvd
  · set Q := Ideal.map (maxOrderConj D).toRingHom P
    have hspan_ne : Ideal.span {(p : quadInt D)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    have hP_ne : P ≠ ⊥ := by
      intro hbot
      apply hspan_ne
      simp [hfac, hbot]
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      apply hspan_ne
      simp [hfac, hbot]
    have hP_max : P.IsMaximal := hP.isMaximal hP_ne
    have hQ_max : Q.IsMaximal := hQ.isMaximal hQ_ne
    have hsup : P ⊔ Q = ⊤ := by
      by_contra htop
      exact hne ((hP_max.eq_of_le htop le_sup_left).trans
        (hQ_max.eq_of_le htop le_sup_right).symm)
    have hJP : J ≤ P :=
      le_of_pow_three_le_prime hP (hJ3.trans (hfac ▸ Ideal.mul_le_left))
    have hJQ : J ≤ Q :=
      le_of_pow_three_le_prime hQ (hJ3.trans (hfac ▸ Ideal.mul_le_right))
    have hJle : J ≤ Ideal.span {(p : quadInt D)} := by
      rw [hfac]
      calc J = J * ⊤ := (Ideal.mul_top J).symm
        _ = J * (P ⊔ Q) := by rw [hsup]
        _ = J * P ⊔ J * Q := by rw [← Ideal.add_eq_sup, mul_add, Ideal.add_eq_sup]
        _ ≤ Q * P ⊔ P * Q := sup_le_sup (Ideal.mul_mono_left hJQ) (Ideal.mul_mono_left hJP)
        _ = P * Q := by rw [mul_comm Q P, sup_idem]
    exact hprim p hp.one_lt hJle

private lemma not_sq_dvd_norm_of_ramified {D p : ℕ} (hD : IsNegFundDisc D) (hp : p.Prime)
    (hdvd : p ∣ D) {J : Ideal (quadInt D)} (hprim : IsPrimitiveMaxIdeal D J) :
    ¬ p ^ 2 ∣ maxIdealNorm D J := by
  rintro ⟨k, hk⟩
  have hsplit := ((quadInt_prime_splitting D hD).1 p hp).1
  rcases hsplit with ⟨hndvd, _⟩ | ⟨_, P, hP, hP2, _, hPconj, _⟩ | ⟨hndvd, _⟩
  · exact hndvd hdvd
  · have hJ_ne : J ≠ ⊥ := ne_bot_of_isPrimitiveMaxIdeal hprim
    have hJconj := (quadInt_prime_splitting D hD).2.2.2.1 J hJ_ne
    have hJ_not_P2 : ¬ J ≤ P ^ 2 := by
      rw [← hP2]
      exact hprim p hp.one_lt
    have hp_ne : (p : quadInt D) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hprod_eq : J * Ideal.map (maxOrderConj D).toRingHom J =
        Ideal.span {(p : quadInt D)} *
          (Ideal.span {(p : quadInt D)} * Ideal.span {(k : quadInt D)}) := by
      rw [hJconj, hk]
      push_cast
      rw [sq, mul_assoc, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton]
    have hconj_le : ∀ A : Ideal (quadInt D),
        Ideal.map (maxOrderConj D).toRingHom A ≤ P → A ≤ P := by
      intro A hA
      have := Ideal.map_mono (f := (maxOrderConj D).toRingHom) hA
      rwa [ideal_map_maxOrderConj_invol, hPconj] at this
    have hP2_le_P : P ^ 2 ≤ P := by
      rw [sq]
      exact Ideal.mul_le_left
    by_cases hJP : J ≤ P
    · obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr hJP
      have hJ'_not : ¬ J' ≤ P := by
        intro hle
        apply hJ_not_P2
        rw [hJ', sq]
        exact Ideal.mul_mono_right hle
      have hconjJ : Ideal.map (maxOrderConj D).toRingHom J =
          P * Ideal.map (maxOrderConj D).toRingHom J' := by
        rw [hJ', Ideal.map_mul, hPconj]
      have hcancel_eq :
          Ideal.span {(p : quadInt D)} * (J' * Ideal.map (maxOrderConj D).toRingHom J') =
            Ideal.span {(p : quadInt D)} *
              (Ideal.span {(p : quadInt D)} * Ideal.span {(k : quadInt D)}) := by
        rw [← hprod_eq, hconjJ, hJ', hP2]
        ring
      have hJ'_prod := ideal_span_mul_cancel hp_ne hcancel_eq
      have hleP : J' * Ideal.map (maxOrderConj D).toRingHom J' ≤ P := by
        rw [hJ'_prod, hP2]
        exact Ideal.mul_le_left.trans hP2_le_P
      rcases hP.mul_le.mp hleP with h1 | h2
      · exact hJ'_not h1
      · exact hJ'_not (hconj_le J' h2)
    · have hleP : J * Ideal.map (maxOrderConj D).toRingHom J ≤ P := by
        rw [hprod_eq, hP2]
        exact Ideal.mul_le_left.trans hP2_le_P
      rcases hP.mul_le.mp hleP with h1 | h2
      · exact hJP h1
      · exact hJP (hconj_le J h2)
  · exact hndvd hdvd

private lemma representsMaxClass_mul {D : ℕ} {I₁ I₂ : Ideal (quadInt D)}
    {c₁ c₂ : ClassGroup (quadInt D)}
    (h1 : RepresentsMaxClass D I₁ c₁) (h2 : RepresentsMaxClass D I₂ c₂) :
    RepresentsMaxClass D (I₁ * I₂) (c₁ * c₂) := by
  obtain ⟨u₁, hu₁, hc₁⟩ := h1
  obtain ⟨u₂, hu₂, hc₂⟩ := h2
  refine ⟨u₁ * u₂, ?_, ?_⟩
  · rw [Units.val_mul, hu₁, hu₂, FractionalIdeal.coeIdeal_mul]
  · rw [map_mul, hc₁, hc₂]

private lemma representsMaxClass_conj {D : ℕ} (hD : IsNegFundDisc D)
    {J : Ideal (quadInt D)} {c : ClassGroup (quadInt D)}
    (hJ_ne : J ≠ ⊥) (hrep : RepresentsMaxClass D J c) :
    RepresentsMaxClass D (Ideal.map (maxOrderConj D).toRingHom J) c⁻¹ := by
  obtain ⟨u, hu, hcu⟩ := hrep
  obtain ⟨e, _⟩ := (quadField_ringOfIntegers_eq.2.1 D hD).1
  have hz_pos : 0 < maxIdealNorm D J := by
    rw [← idealNorm_map_symm e J]
    exact ((quadOrder_norm_eq_index D (isNegDisc_of_isNegFundDisc hD).1).2.2.2 _
      (ideal_map_equiv_ne_bot e.symm hJ_ne)).2
  let S := nonZeroDivisors (quadInt D)
  let K := FractionRing (quadInt D)
  let z : ℕ := maxIdealNorm D J
  let Jbar := Ideal.map (maxOrderConj D).toRingHom J
  have hz_ne : (z : K) ≠ 0 := Nat.cast_ne_zero.mpr hz_pos.ne'
  have hJconj := (quadInt_prime_splitting D hD).2.2.2.1 J hJ_ne
  have hprod : (J : FractionalIdeal S K) * (Jbar : FractionalIdeal S K) =
      FractionalIdeal.spanSingleton S (z : K) := by
    rw [← FractionalIdeal.coeIdeal_mul, hJconj, FractionalIdeal.coeIdeal_span_singleton,
      map_natCast]
  let ubar : (FractionalIdeal S K)ˣ :=
    { val := (Jbar : FractionalIdeal S K)
      inv := FractionalIdeal.spanSingleton S (z : K)⁻¹ * (J : FractionalIdeal S K)
      val_inv := by
        calc (Jbar : FractionalIdeal S K) *
              (FractionalIdeal.spanSingleton S (z : K)⁻¹ * (J : FractionalIdeal S K))
            = FractionalIdeal.spanSingleton S (z : K)⁻¹ *
              ((J : FractionalIdeal S K) * (Jbar : FractionalIdeal S K)) := by ring
          _ = FractionalIdeal.spanSingleton S (z : K)⁻¹ *
              FractionalIdeal.spanSingleton S (z : K) := by rw [hprod]
          _ = FractionalIdeal.spanSingleton S ((z : K)⁻¹ * (z : K)) :=
              FractionalIdeal.spanSingleton_mul_spanSingleton _ _
          _ = 1 := by rw [inv_mul_cancel₀ hz_ne, FractionalIdeal.spanSingleton_one]
      inv_val := by
        calc (FractionalIdeal.spanSingleton S (z : K)⁻¹ * (J : FractionalIdeal S K)) *
              (Jbar : FractionalIdeal S K)
            = FractionalIdeal.spanSingleton S (z : K)⁻¹ *
              ((J : FractionalIdeal S K) * (Jbar : FractionalIdeal S K)) := by ring
          _ = FractionalIdeal.spanSingleton S (z : K)⁻¹ *
              FractionalIdeal.spanSingleton S (z : K) := by rw [hprod]
          _ = FractionalIdeal.spanSingleton S ((z : K)⁻¹ * (z : K)) :=
              FractionalIdeal.spanSingleton_mul_spanSingleton _ _
          _ = 1 := by rw [inv_mul_cancel₀ hz_ne, FractionalIdeal.spanSingleton_one] }
  refine ⟨ubar, rfl, ?_⟩
  have hmk_one : ClassGroup.mk K (u * ubar) = 1 := by
    have hval : ((u * ubar : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        FractionalIdeal.spanSingleton S (z : K) := by
      rw [Units.val_mul, hu]
      exact hprod
    rw [ClassGroup.mk_eq_one_iff]
    refine ⟨⟨(z : K), ?_⟩⟩
    rw [hval]
    exact FractionalIdeal.coe_spanSingleton S (z : K)
  rw [map_mul, hcu] at hmk_one
  exact eq_inv_of_mul_eq_one_right hmk_one

private lemma isPrincipal_of_representsMaxClass_one {D : ℕ} {I : Ideal (quadInt D)}
    (hrep : RepresentsMaxClass D I 1) :
    ∃ a : quadInt D, I = Ideal.span {a} := by
  let S := nonZeroDivisors (quadInt D)
  let K := FractionRing (quadInt D)
  obtain ⟨u, hu, hcu⟩ := hrep
  have hprinc : ((u : FractionalIdeal S K) : Submodule (quadInt D) K).IsPrincipal :=
    (ClassGroup.mk_eq_one_iff).mp hcu
  obtain ⟨x, hx⟩ := hprinc
  have hx_mem : x ∈ (I : FractionalIdeal S K) := by
    rw [← hu]
    change x ∈ ((u : FractionalIdeal S K) : Submodule (quadInt D) K)
    rw [hx]
    exact Submodule.subset_span (Set.mem_singleton x)
  obtain ⟨a, haI, hax⟩ := (FractionalIdeal.mem_coeIdeal S).mp hx_mem
  refine ⟨a, ?_⟩
  ext y
  constructor
  · intro hy
    have hy_mem : algebraMap (quadInt D) K y ∈ Submodule.span (quadInt D) {x} := by
      rw [← hx]
      change algebraMap (quadInt D) K y ∈ (u : FractionalIdeal S K)
      rw [hu]
      exact (FractionalIdeal.mem_coeIdeal S).mpr ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy_mem
    have hra : algebraMap (quadInt D) K (r * a) = algebraMap (quadInt D) K y := by
      rw [map_mul, hax]
      simpa [Algebra.smul_def] using hr
    have heq := IsFractionRing.injective (quadInt D) K hra
    rw [Ideal.mem_span_singleton]
    exact ⟨r, by rw [← heq, mul_comm]⟩
  · intro hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact I.mul_mem_right r haI

private def IdealPairPred (D : ℕ) (y z : ℤ) (α₁ α₂ γ β₁ β₂ : quadOrder D)
    (I : Ideal (quadOrder D) × Ideal (quadOrder D)) : Prop :=
  IsPrimitiveIdeal D I.1 ∧ IsPrimitiveIdeal D I.2 ∧
  IsInvertibleIdeal D I.1 ∧ IsInvertibleIdeal D I.2 ∧
  IsCoprimeIdeal D I.1 1 ∧ IsCoprimeIdeal D I.2 1 ∧
  (idealNorm D I.1 : ℤ) = y ∧ (idealNorm D I.2 : ℤ) = z ∧
  I.1 ^ 2 * Ideal.map (orderConj D).toRingHom I.2 = Ideal.span {α₁} ∧
  Ideal.map (orderConj D).toRingHom I.1 * I.2 ^ 2 = Ideal.span {α₂} ∧
  I.1 * I.2 = Ideal.span {γ} ∧
  I.1 ^ 3 = Ideal.span {β₁} ∧
  I.2 ^ 3 = Ideal.span {β₂}

private def GensMatch (x : Fin 4 → ℤ) (s : ℤ) (D : ℕ)
    (α₁ α₂ γ β₁ β₂ : quadOrder D) : Prop :=
  (α₁ : ℂ) = (((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
  (α₂ : ℂ) = (((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
  (γ : ℂ) = (((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
  (β₁ : ℂ) = (((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
  (β₂ : ℂ) = (((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) +
    (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2

private def TupleMapsTo (x : Fin 4 → ℤ) (s : ℤ)
    (T : Σ D : ℕ, Ideal (quadInt D) × Ideal (quadInt D)) : Prop :=
  4 < T.1 ∧ IsNegFundDisc T.1 ∧
  (T.1 : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) ∧
  (maxIdealNorm T.1 T.2.1 : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) ∧
  (maxIdealNorm T.1 T.2.2 : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) ∧
  ∃ (e : quadOrder T.1 ≃+* quadInt T.1) (α₁ α₂ γ β₁ β₂ : quadOrder T.1),
    (∀ a : quadOrder T.1,
      ((algebraMap (quadInt T.1) (quadField T.1) (e a) : quadField T.1) : ℂ) = (a : ℂ)) ∧
    GensMatch x s T.1 α₁ α₂ γ β₁ β₂ ∧
    IdealPairPred T.1 (maxIdealNorm T.1 T.2.1 : ℤ) (maxIdealNorm T.1 T.2.2 : ℤ)
      α₁ α₂ γ β₁ β₂
      (Ideal.map e.symm.toRingHom T.2.1, Ideal.map e.symm.toRingHom T.2.2)

private lemma tupleMapsTo_exists (x : Fin 4 → ℤ) (s : ℤ) (hfv : IsFundValid x s) :
    ∃ T : FundTargetType, TupleMapsTo x s T.1 := by
  obtain ⟨hvalid, D, hD_eq, hD_fund⟩ := hfv
  have ⟨hs1, hv12, y, z, r, D_int, u₁, u₂, w₁, w₂, hy, hz, _, hD_int, _, _, _, _,
    _, _, hD4_int, _⟩ := hvalid
  have hD_cast : (D : ℤ) = D_int := by exact_mod_cast hD_eq.trans hD_int.symm
  have hD4 : 4 < D := by omega
  have hD_neg : IsNegDisc D := (isNegDisc_of_isNegFundDisc hD_fund).1
  obtain ⟨_, _, _, _, _, hcox1⟩ :=
    cox_ideal_ext_contr_bijection D D 1 hD_neg hD_fund le_rfl (by ring)
  obtain ⟨e, he, φ, hφ, _⟩ := hcox1 rfl
  obtain ⟨⟨α₁, α₂, γ, β₁, β₂, hα₁, hα₂, hγ, hβ₁, hβ₂, ⟨I, hI, _⟩, hall⟩, _⟩ :=
    orderValid_two_to_one x s D 1 D y z hvalid hy hz hD_eq (by ring) hD_fund le_rfl odd_one
      (by simp)
  obtain ⟨⟨c, hc3, hc1, hc2⟩, _⟩ := hall I hI
  obtain ⟨hI1_prim, hI2_prim, hI1_inv, hI2_inv, hI1_cop, hI2_cop, hI1_norm, hI2_norm,
    hI_a1, hI_a2, hI_g, hI_b1, hI_b2⟩ := hI
  let J₁ : Ideal (quadInt D) := Ideal.map e.toRingHom I.1
  let J₂ : Ideal (quadInt D) := Ideal.map e.toRingHom I.2
  have hJ1_norm_int : (maxIdealNorm D J₁ : ℤ) = y := by
    rw [maxIdealNorm_map_equiv]
    exact hI1_norm
  have hJ2_norm_int : (maxIdealNorm D J₂ : ℤ) = z := by
    rw [maxIdealNorm_map_equiv]
    exact hI2_norm
  have hJ_a1 : J₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom J₂ = Ideal.span {e α₁} := by
    dsimp only [J₁, J₂]
    rw [← Ideal.map_pow, ← ideal_map_ringEquiv_conj e he, ← Ideal.map_mul, hI_a1,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hJ_a2 : Ideal.map (maxOrderConj D).toRingHom J₁ * J₂ ^ 2 = Ideal.span {e α₂} := by
    dsimp only [J₁, J₂]
    rw [← Ideal.map_pow, ← ideal_map_ringEquiv_conj e he, ← Ideal.map_mul, hI_a2,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hJ_g : J₁ * J₂ = Ideal.span {e γ} := by
    dsimp only [J₁, J₂]
    rw [← Ideal.map_mul, hI_g, Ideal.map_span, Set.image_singleton]
    rfl
  have hndeg : ¬ IsDegeneratePair D J₁ J₂ := by
    rintro (⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩)
    · rw [hJ_a1] at hm
      have hv0 := eq_zero_of_span_eq_int hD4 hD_fund hα₁ hm
      exact hv12 (by simp [hv0])
    · rw [hJ_a2] at hm
      have hv1 := eq_zero_of_span_eq_int hD4 hD_fund hα₂ hm
      exact hv12 (by simp [hv1])
    · rw [hJ_g] at hm
      have hs0 := eq_zero_of_span_eq_int hD4 hD_fund hγ hm
      omega
  have hcl : ∃ c' : ClassGroup (quadInt D), c' ∈ cl3Subgroup D ∧
      RepresentsMaxClass D J₁ c' ∧ RepresentsMaxClass D J₂ c'⁻¹ := by
    refine ⟨φ c, ?_, (hφ I.1 c).mp hc1, ?_⟩
    · change (φ c) ^ 3 = 1
      change c ^ 3 = 1 at hc3
      rw [← map_pow, hc3, map_one]
    · rw [← map_inv]
      exact (hφ I.2 c⁻¹).mp hc2
  refine ⟨⟨⟨D, (J₁, J₂)⟩, hD4, hD_fund,
    (isPrimitiveMaxIdeal_map_equiv e I.1).mpr hI1_prim,
    (isPrimitiveMaxIdeal_map_equiv e I.2).mpr hI2_prim,
    hndeg, hcl⟩, ?_⟩
  refine ⟨hD4, hD_fund, hD_eq, ?_, ?_, e, α₁, α₂, γ, β₁, β₂, he,
    ⟨hα₁, hα₂, hγ, hβ₁, hβ₂⟩, ?_⟩
  · have hq : ((maxIdealNorm D J₁ : ℤ) : ℚ) = (y : ℚ) := by exact_mod_cast hJ1_norm_int
    simpa [hy] using hq
  · have hq : ((maxIdealNorm D J₂ : ℤ) : ℚ) = (z : ℚ) := by exact_mod_cast hJ2_norm_int
    simpa [hz] using hq
  · dsimp only
    rw [ideal_map_symm_map, ideal_map_symm_map, hJ1_norm_int, hJ2_norm_int]
    exact ⟨hI1_prim, hI2_prim, hI1_inv, hI2_inv, hI1_cop, hI2_cop, hI1_norm, hI2_norm,
      hI_a1, hI_a2, hI_g, hI_b1, hI_b2⟩

private lemma tupleMapsTo_eq_iff {x x' : Fin 4 → ℤ} {s s' : ℤ}
    (hfv : IsFundValid x s) (hfv' : IsFundValid x' s')
    {T T' : Σ D : ℕ, Ideal (quadInt D) × Ideal (quadInt D)}
    (hT : TupleMapsTo x s T) (hT' : TupleMapsTo x' s' T') :
    T = T' ↔ (x', s') = (x, s) ∨ (x', s') = (-x, s) := by
  rcases T with ⟨D, J⟩
  rcases T' with ⟨D', J'⟩
  obtain ⟨_, hD_fund, hD_eq, hy_eq, hz_eq, e, α₁, α₂, γ, β₁, β₂, he, hgens, hpred⟩ := hT
  obtain ⟨_, hD'_fund, hD'_eq, hy'_eq, hz'_eq, e', α₁', α₂', γ', β₁', β₂', he', hgens', hpred'⟩ :=
    hT'
  have hy_int : ((maxIdealNorm D J.1 : ℤ) : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ) := by
    simpa using hy_eq
  have hz_int : ((maxIdealNorm D J.2 : ℤ) : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ) := by
    simpa using hz_eq
  have hy'_int : ((maxIdealNorm D' J'.1 : ℤ) : ℚ) = syzygyY (fun i => (x' i : ℚ)) (s' : ℚ) := by
    simpa using hy'_eq
  have hz'_int : ((maxIdealNorm D' J'.2 : ℤ) : ℚ) = syzygyZ (fun i => (x' i : ℚ)) (s' : ℚ) := by
    simpa using hz'_eq
  obtain ⟨⟨α₁₀, α₂₀, γ₀, β₁₀, β₂₀, hα₁₀, hα₂₀, hγ₀, hβ₁₀, hβ₂₀, _, hall⟩, _⟩ :=
    orderValid_two_to_one x s D 1 D (maxIdealNorm D J.1 : ℤ) (maxIdealNorm D J.2 : ℤ)
      hfv.1 hy_int hz_int hD_eq (by ring) hD_fund le_rfl odd_one (by simp)
  have hα1_eq : α₁₀ = α₁ := Subtype.ext (hα₁₀.trans hgens.1.symm)
  have hα2_eq : α₂₀ = α₂ := Subtype.ext (hα₂₀.trans hgens.2.1.symm)
  have hγ_eq : γ₀ = γ := Subtype.ext (hγ₀.trans hgens.2.2.1.symm)
  have hβ1_eq : β₁₀ = β₁ := Subtype.ext (hβ₁₀.trans hgens.2.2.2.1.symm)
  have hβ2_eq : β₂₀ = β₂ := Subtype.ext (hβ₂₀.trans hgens.2.2.2.2.symm)
  subst hα1_eq hα2_eq hγ_eq hβ1_eq hβ2_eq
  set I := (Ideal.map e.symm.toRingHom J.1, Ideal.map e.symm.toRingHom J.2)
  set I' := (Ideal.map e'.symm.toRingHom J'.1, Ideal.map e'.symm.toRingHom J'.2)
  have hiff :=
    (hall I hpred).2 x' s' D' 1 D' (maxIdealNorm D' J'.1 : ℤ) (maxIdealNorm D' J'.2 : ℤ)
      hfv'.1 hy'_int hz'_int hD'_eq (by ring) hD'_fund le_rfl odd_one (by simp)
      α₁' α₂' γ' β₁' β₂' hgens'.1 hgens'.2.1 hgens'.2.2.1 hgens'.2.2.2.1 hgens'.2.2.2.2
      I' hpred'
  rw [← hiff]
  constructor
  · intro hTT'
    cases hTT'
    have hee' : e = e' := ringEquiv_unique he he'
    subst hee'
    exact ⟨rfl, HEq.rfl⟩
  · rintro ⟨hD_neg_eq, hheq⟩
    have hDD' : D = D' := by omega
    subst hDD'
    have hII' : I = I' := eq_of_heq hheq
    have hee' : e = e' := ringEquiv_unique he he'
    subst hee'
    have h1 : J.1 = J'.1 := by
      have h := congrArg (fun p => Ideal.map e.toRingHom p.1) hII'
      dsimp only [I, I'] at h
      rwa [ideal_map_map_symm, ideal_map_map_symm] at h
    have h2 : J.2 = J'.2 := by
      have h := congrArg (fun p => Ideal.map e.toRingHom p.2) hII'
      dsimp only [I, I'] at h
      rwa [ideal_map_map_symm, ideal_map_map_symm] at h
    rcases J with ⟨J1, J2⟩
    rcases J' with ⟨J1', J2'⟩
    dsimp only at h1 h2
    rw [h1, h2]

private lemma tupleMapsTo_surjective_aux (D : ℕ) (J₁ J₂ : Ideal (quadInt D))
    (hD4 : 4 < D) (hD_fund : IsNegFundDisc D)
    (hprim₁ : IsPrimitiveMaxIdeal D J₁) (hprim₂ : IsPrimitiveMaxIdeal D J₂)
    (hndeg : ¬ IsDegeneratePair D J₁ J₂)
    (c : ClassGroup (quadInt D)) (hc3 : c ∈ cl3Subgroup D)
    (hrep₁ : RepresentsMaxClass D J₁ c) (hrep₂ : RepresentsMaxClass D J₂ c⁻¹) :
    ∃ (x : Fin 4 → ℤ) (s : ℤ), IsFundValid x s ∧ TupleMapsTo x s ⟨D, (J₁, J₂)⟩ := by
  have ⟨hD_neg, hD_mod⟩ := isNegDisc_of_isNegFundDisc hD_fund
  have hD1 : 1 ≤ D := by omega
  have hJ1_ne : J₁ ≠ ⊥ := ne_bot_of_isPrimitiveMaxIdeal hprim₁
  have hJ2_ne : J₂ ≠ ⊥ := ne_bot_of_isPrimitiveMaxIdeal hprim₂
  obtain ⟨_, _, _, _, _, hcox1⟩ :=
    cox_ideal_ext_contr_bijection D D 1 hD_neg hD_fund le_rfl (by ring)
  obtain ⟨e, he, φ, hφ, _⟩ := hcox1 rfl
  let y : ℕ := maxIdealNorm D J₁
  let z : ℕ := maxIdealNorm D J₂
  have hy_pos : 0 < y := by
    change 0 < maxIdealNorm D J₁
    rw [← idealNorm_map_symm e J₁]
    exact ((quadOrder_norm_eq_index D hD_neg).2.2.2 _
      (ideal_map_equiv_ne_bot e.symm hJ1_ne)).2
  have hz_pos : 0 < z := by
    change 0 < maxIdealNorm D J₂
    rw [← idealNorm_map_symm e J₂]
    exact ((quadOrder_norm_eq_index D hD_neg).2.2.2 _
      (ideal_map_equiv_ne_bot e.symm hJ2_ne)).2
  have hrep1_bar : RepresentsMaxClass D (Ideal.map (maxOrderConj D).toRingHom J₁) c⁻¹ :=
    representsMaxClass_conj hD_fund hJ1_ne hrep₁
  have hrep2_bar : RepresentsMaxClass D (Ideal.map (maxOrderConj D).toRingHom J₂) c := by
    simpa using representsMaxClass_conj hD_fund hJ2_ne hrep₂
  have hc3_eq : c ^ 3 = 1 := hc3
  have ha1_rep : RepresentsMaxClass D (J₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom J₂) 1 := by
    have h := representsMaxClass_mul (representsMaxClass_mul hrep₁ hrep₁) hrep2_bar
    have hccc : c * c * c = 1 := by
      rw [← sq, ← pow_succ, hc3_eq]
    rwa [← sq, hccc] at h
  have ha2_rep : RepresentsMaxClass D (Ideal.map (maxOrderConj D).toRingHom J₁ * J₂ ^ 2) 1 := by
    have h := representsMaxClass_mul hrep1_bar (representsMaxClass_mul hrep₂ hrep₂)
    have hinv : c⁻¹ * (c⁻¹ * c⁻¹) = 1 := by
      rw [show c⁻¹ * (c⁻¹ * c⁻¹) = (c ^ 3)⁻¹ by group, hc3_eq, inv_one]
    rwa [← sq, hinv] at h
  obtain ⟨a₁₀, ha1₀⟩ := isPrincipal_of_representsMaxClass_one ha1_rep
  obtain ⟨a₂, ha2⟩ := isPrincipal_of_representsMaxClass_one ha2_rep
  have hJ1_conj : J₁ * Ideal.map (maxOrderConj D).toRingHom J₁ = Ideal.span {(y : quadInt D)} :=
    (quadInt_prime_splitting D hD_fund).2.2.2.1 J₁ hJ1_ne
  have hJ2_conj : J₂ * Ideal.map (maxOrderConj D).toRingHom J₂ = Ideal.span {(z : quadInt D)} :=
    (quadInt_prime_splitting D hD_fund).2.2.2.1 J₂ hJ2_ne
  have hy_ne : (y : quadInt D) ≠ 0 := Nat.cast_ne_zero.mpr hy_pos.ne'
  have hz_ne : (z : quadInt D) ≠ 0 := Nat.cast_ne_zero.mpr hz_pos.ne'
  have hyz_ne : (y : quadInt D) * (z : quadInt D) ≠ 0 := mul_ne_zero hy_ne hz_ne
  have ha12_ideal : Ideal.span {a₁₀ * a₂} =
      Ideal.span {(y : quadInt D) * (z : quadInt D)} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← ha1₀, ← ha2,
      ← Ideal.span_singleton_mul_span_singleton, ← hJ1_conj, ← hJ2_conj]
    ring
  have hg₀_dvd : (y : quadInt D) * (z : quadInt D) ∣ a₁₀ * a₂ := by
    rw [← Ideal.mem_span_singleton]
    have hmem : a₁₀ * a₂ ∈ Ideal.span {a₁₀ * a₂} := Ideal.mem_span_singleton_self _
    rw [ha12_ideal] at hmem
    exact Ideal.mul_le_left hmem
  obtain ⟨g₀, hg₀_eq⟩ := hg₀_dvd
  have hg₀_ideal : J₁ * J₂ = Ideal.span {g₀} := by
    apply (ideal_span_mul_cancel hyz_ne _).symm
    rw [Ideal.span_singleton_mul_span_singleton, ← hg₀_eq, ha12_ideal]
  have hb1_ideal_aux : Ideal.span {a₁₀ * g₀} = Ideal.span {(z : quadInt D)} * J₁ ^ 3 := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← ha1₀, ← hg₀_ideal, ← hJ2_conj]
    ring
  have hb1_dvd : (z : quadInt D) ∣ a₁₀ * g₀ := by
    rw [← Ideal.mem_span_singleton]
    have hmem : a₁₀ * g₀ ∈ Ideal.span {a₁₀ * g₀} := Ideal.mem_span_singleton_self _
    rw [hb1_ideal_aux] at hmem
    exact Ideal.mul_le_left hmem
  obtain ⟨b₁, hb1_eq⟩ := hb1_dvd
  have hb1_ideal : J₁ ^ 3 = Ideal.span {b₁} := by
    apply (ideal_span_mul_cancel hz_ne _).symm
    rw [Ideal.span_singleton_mul_span_singleton, ← hb1_eq, hb1_ideal_aux]
  have hb2₀_ideal_aux : Ideal.span {a₂ * g₀} = Ideal.span {(y : quadInt D)} * J₂ ^ 3 := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← ha2, ← hg₀_ideal, ← hJ1_conj]
    ring
  have hb2₀_dvd : (y : quadInt D) ∣ a₂ * g₀ := by
    rw [← Ideal.mem_span_singleton]
    have hmem : a₂ * g₀ ∈ Ideal.span {a₂ * g₀} := Ideal.mem_span_singleton_self _
    rw [hb2₀_ideal_aux] at hmem
    exact Ideal.mul_le_left hmem
  obtain ⟨b₂₀, hb2₀_eq⟩ := hb2₀_dvd
  have hb2₀_ideal : J₂ ^ 3 = Ideal.span {b₂₀} := by
    apply (ideal_span_mul_cancel hy_ne _).symm
    rw [Ideal.span_singleton_mul_span_singleton, ← hb2₀_eq, hb2₀_ideal_aux]
  -- Choose sign of a₁ so that s ≥ 1
  obtain ⟨r₀, s₀, hγ₀_c, hmod₀⟩ := quadOrder_exists_coords hD_fund (e.symm g₀)
  have hs₀_ne : s₀ ≠ 0 := by
    refine ne_zero_of_not_span_int hD_fund (e := e) hγ₀_c ?_
    rw [e.apply_symm_apply, ← hg₀_ideal]
    exact fun h => hndeg (Or.inr (Or.inr h))
  obtain ⟨a₁, g, b₂, ha1, hg_ideal, hb2_ideal, hg_eq, hb1_eq', hb2_eq, r, s, hγ_c, hγ_mod, hs1⟩ :
      ∃ (a₁ g b₂ : quadInt D),
        J₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom J₂ = Ideal.span {a₁} ∧
        J₁ * J₂ = Ideal.span {g} ∧
        J₂ ^ 3 = Ideal.span {b₂} ∧
        a₁ * a₂ = (y : quadInt D) * (z : quadInt D) * g ∧
        a₁ * g = (z : quadInt D) * b₁ ∧
        a₂ * g = (y : quadInt D) * b₂ ∧
        ∃ r s : ℤ,
          (e.symm g : ℂ) = ((r : ℂ) + (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
          (2 : ℤ) ∣ r - s * (D : ℤ) ∧
          1 ≤ s := by
    rcases lt_or_gt_of_ne hs₀_ne with hs_neg | hs_pos
    · refine ⟨-a₁₀, -g₀, -b₂₀, ?_, ?_, ?_, ?_, ?_, ?_, -r₀, -s₀, ?_, ?_, by omega⟩
      · rwa [Ideal.span_singleton_neg]
      · rwa [Ideal.span_singleton_neg]
      · rwa [Ideal.span_singleton_neg]
      · rw [neg_mul, hg₀_eq]; ring
      · rw [neg_mul_neg, hb1_eq]
      · rw [mul_neg, hb2₀_eq]; ring
      · rw [map_neg]
        change -(e.symm g₀ : ℂ) = _
        rw [hγ₀_c]
        push_cast
        ring
      · obtain ⟨k, hk⟩ := hmod₀
        exact ⟨-k, by linarith⟩
    · exact ⟨a₁₀, g₀, b₂₀, ha1₀, hg₀_ideal, hb2₀_ideal, hg₀_eq, hb1_eq, hb2₀_eq,
        r₀, s₀, hγ₀_c, hmod₀, by omega⟩
  let α₁ : quadOrder D := e.symm a₁
  let α₂ : quadOrder D := e.symm a₂
  let γ : quadOrder D := e.symm g
  let β₁ : quadOrder D := e.symm b₁
  let β₂ : quadOrder D := e.symm b₂
  obtain ⟨u₁, v₁, hα₁_c, hα₁_mod⟩ := quadOrder_exists_coords hD_fund α₁
  obtain ⟨u₂, v₂, hα₂_c, hα₂_mod⟩ := quadOrder_exists_coords hD_fund α₂
  obtain ⟨w₁, t₁, hβ₁_c, hβ₁_mod⟩ := quadOrder_exists_coords hD_fund β₁
  obtain ⟨w₂, t₂, hβ₂_c, hβ₂_mod⟩ := quadOrder_exists_coords hD_fund β₂
  have hv₁_ne : v₁ ≠ 0 := by
    refine ne_zero_of_not_span_int hD_fund (e := e) hα₁_c ?_
    dsimp only [α₁]
    rw [e.apply_symm_apply, ← ha1]
    exact fun h => hndeg (Or.inl h)
  have hv₂_ne : v₂ ≠ 0 := by
    refine ne_zero_of_not_span_int hD_fund (e := e) hα₂_c ?_
    dsimp only [α₂]
    rw [e.apply_symm_apply, ← ha2]
    exact fun h => hndeg (Or.inr (Or.inl h))
  -- Compute ideal norms of α₁, α₂, γ
  have hmul_norm := (quadInt_prime_splitting D hD_fund).2.2.1.2
  have hJ1bar_ne : Ideal.map (maxOrderConj D).toRingHom J₁ ≠ ⊥ :=
    ideal_map_equiv_ne_bot (maxOrderConj D) hJ1_ne
  have hJ2bar_ne : Ideal.map (maxOrderConj D).toRingHom J₂ ≠ ⊥ :=
    ideal_map_equiv_ne_bot (maxOrderConj D) hJ2_ne
  have hJ1sq_ne : J₁ ^ 2 ≠ ⊥ := pow_ne_zero 2 hJ1_ne
  have hJ2sq_ne : J₂ ^ 2 ≠ ⊥ := pow_ne_zero 2 hJ2_ne
  have hα₁_ne : α₁ ≠ 0 := quadOrder_ne_zero_of_im_ne_zero hD1 hα₁_c hv₁_ne
  have hα₂_ne : α₂ ≠ 0 := quadOrder_ne_zero_of_im_ne_zero hD1 hα₂_c hv₂_ne
  have hγ_ne : γ ≠ 0 := quadOrder_ne_zero_of_im_ne_zero hD1 hγ_c (by omega)
  have hnorm_α₁ : idealNorm D (Ideal.span {α₁}) = y ^ 2 * z := by
    rw [← maxIdealNorm_map_equiv e, Ideal.map_span, Set.image_singleton]
    have hval : e α₁ = a₁ := e.apply_symm_apply a₁
    change maxIdealNorm D (Ideal.span {e α₁}) = y ^ 2 * z
    rw [hval, ← ha1, hmul_norm _ _ hJ1sq_ne hJ2bar_ne, sq, hmul_norm _ _ hJ1_ne hJ1_ne,
      maxIdealNorm_conj]
    dsimp only [y, z]
    ring
  have hnorm_α₂ : idealNorm D (Ideal.span {α₂}) = y * z ^ 2 := by
    rw [← maxIdealNorm_map_equiv e, Ideal.map_span, Set.image_singleton]
    have hval : e α₂ = a₂ := e.apply_symm_apply a₂
    change maxIdealNorm D (Ideal.span {e α₂}) = y * z ^ 2
    rw [hval, ← ha2, hmul_norm _ _ hJ1bar_ne hJ2sq_ne, sq, hmul_norm _ _ hJ2_ne hJ2_ne,
      maxIdealNorm_conj]
    dsimp only [y, z]
    ring
  have hnorm_γ : idealNorm D (Ideal.span {γ}) = y * z := by
    rw [← maxIdealNorm_map_equiv e, Ideal.map_span, Set.image_singleton]
    have hval : e γ = g := e.apply_symm_apply g
    change maxIdealNorm D (Ideal.span {e γ}) = y * z
    rw [hval, ← hg_ideal, hmul_norm _ _ hJ1_ne hJ2_ne]
  have ⟨hN1_int, hN1_c⟩ := quadOrder_conj_mul_self hD_neg hα₁_ne hα₁_c
  have ⟨hN2_int, hN2_c⟩ := quadOrder_conj_mul_self hD_neg hα₂_ne hα₂_c
  have ⟨hNg_int, _⟩ := quadOrder_conj_mul_self hD_neg hγ_ne hγ_c
  rw [hnorm_α₁] at hN1_int hN1_c
  rw [hnorm_α₂] at hN2_int hN2_c
  rw [hnorm_γ] at hNg_int
  -- Complex identities for syzygy_converse
  have hα12_c : (α₁ : ℂ) * (α₂ : ℂ) = (y : ℂ) * (z : ℂ) * (γ : ℂ) := by
    have h := congrArg (fun t : quadInt D => (e.symm t : ℂ)) hg_eq
    simpa [α₁, α₂, γ] using h
  have hα1g_c : (α₁ : ℂ) * (γ : ℂ) = (z : ℂ) * (β₁ : ℂ) := by
    have h := congrArg (fun t : quadInt D => (e.symm t : ℂ)) hb1_eq'
    simpa [α₁, γ, β₁] using h
  have hα2g_c : (α₂ : ℂ) * (γ : ℂ) = (y : ℂ) * (β₂ : ℂ) := by
    have h := congrArg (fun t : quadInt D => (e.symm t : ℂ)) hb2_eq
    simpa [α₂, γ, β₂] using h
  have hyzC_ne : (y : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hy_pos.ne') (Nat.cast_ne_zero.mpr hz_pos.ne')
  have hbar1g_c : starRingEnd ℂ (α₁ : ℂ) * (γ : ℂ) = (y : ℂ) * (α₂ : ℂ) := by
    apply mul_left_cancel₀ hyzC_ne
    have hN1' : starRingEnd ℂ (α₁ : ℂ) * (α₁ : ℂ) = (y : ℂ) ^ 2 * (z : ℂ) := by
      simpa using hN1_c
    linear_combination -starRingEnd ℂ (α₁ : ℂ) * hα12_c + (α₂ : ℂ) * hN1'
  have hbar2g_c : starRingEnd ℂ (α₂ : ℂ) * (γ : ℂ) = (z : ℂ) * (α₁ : ℂ) := by
    apply mul_left_cancel₀ hyzC_ne
    have hN2' : starRingEnd ℂ (α₂ : ℂ) * (α₂ : ℂ) = (y : ℂ) * (z : ℂ) ^ 2 := by
      simpa using hN2_c
    linear_combination -starRingEnd ℂ (α₂ : ℂ) * hα12_c + (α₁ : ℂ) * hN2'
  -- Apply syzygy_converse over ℚ
  let x : Fin 4 → ℤ := ![v₁, v₂, t₁, t₂]
  let xQ : Fin 4 → ℚ := fun i => (x i : ℚ)
  have hxQ0 : xQ 0 = (v₁ : ℚ) := rfl
  have hxQ1 : xQ 1 = (v₂ : ℚ) := rfl
  have hxQ2 : xQ 2 = (t₁ : ℚ) := rfl
  have hxQ3 : xQ 3 = (t₂ : ℚ) := rfl
  have h1 : syzygyConj (⟨(u₁ : ℚ) / 2, xQ 0 / 2⟩ : SyzygyAlgebra (D : ℚ)) *
      (⟨(r : ℚ) / 2, (s : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (y : ℚ) • (⟨(u₂ : ℚ) / 2, xQ 1 / 2⟩ : SyzygyAlgebra (D : ℚ)) := by
    rw [hxQ0, hxQ1]
    have hneg : syzygyConj (⟨(u₁ : ℚ) / 2, (v₁ : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
        ⟨(u₁ : ℚ) / 2, (-(v₁ : ℚ)) / 2⟩ := by
      apply QuadraticAlgebra.ext <;> simp [syzygyConj, neg_div]
    rw [hneg]
    apply quadAlg_mul_of_complex hD1
    rw [hα₁_c, star_half_coord, hγ_c, hα₂_c] at hbar1g_c
    push_cast
    linear_combination hbar1g_c
  have h2 : syzygyConj (⟨(u₂ : ℚ) / 2, xQ 1 / 2⟩ : SyzygyAlgebra (D : ℚ)) *
      (⟨(r : ℚ) / 2, (s : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (z : ℚ) • (⟨(u₁ : ℚ) / 2, xQ 0 / 2⟩ : SyzygyAlgebra (D : ℚ)) := by
    rw [hxQ0, hxQ1]
    have hneg : syzygyConj (⟨(u₂ : ℚ) / 2, (v₂ : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
        ⟨(u₂ : ℚ) / 2, (-(v₂ : ℚ)) / 2⟩ := by
      apply QuadraticAlgebra.ext <;> simp [syzygyConj, neg_div]
    rw [hneg]
    apply quadAlg_mul_of_complex hD1
    rw [hα₂_c, star_half_coord, hγ_c, hα₁_c] at hbar2g_c
    push_cast
    linear_combination hbar2g_c
  have h3 : (⟨(u₁ : ℚ) / 2, xQ 0 / 2⟩ : SyzygyAlgebra (D : ℚ)) *
      (⟨(r : ℚ) / 2, (s : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (z : ℚ) • (⟨(w₁ : ℚ) / 2, xQ 2 / 2⟩ : SyzygyAlgebra (D : ℚ)) := by
    rw [hxQ0, hxQ2]
    apply quadAlg_mul_of_complex hD1
    rw [hα₁_c, hγ_c, hβ₁_c] at hα1g_c
    push_cast
    exact hα1g_c
  have h4 : (⟨(u₂ : ℚ) / 2, xQ 1 / 2⟩ : SyzygyAlgebra (D : ℚ)) *
      (⟨(r : ℚ) / 2, (s : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (y : ℚ) • (⟨(w₂ : ℚ) / 2, xQ 3 / 2⟩ : SyzygyAlgebra (D : ℚ)) := by
    rw [hxQ1, hxQ3]
    apply quadAlg_mul_of_complex hD1
    rw [hα₂_c, hγ_c, hβ₂_c] at hα2g_c
    push_cast
    exact hα2g_c
  have h5 : syzygyNorm (⟨(r : ℚ) / 2, (s : ℚ) / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (y : ℚ) * (z : ℚ) := by
    unfold syzygyNorm syzygyConj
    simp
    have hq : 4 * ((y : ℚ) * (z : ℚ)) = (r : ℚ) ^ 2 + (D : ℚ) * (s : ℚ) ^ 2 := by
      exact_mod_cast hNg_int
    linarith
  have h6 : syzygyNorm (⟨(u₁ : ℚ) / 2, xQ 0 / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (y : ℚ) ^ 2 * (z : ℚ) := by
    rw [hxQ0]
    unfold syzygyNorm syzygyConj
    simp
    have hq : 4 * ((y : ℚ) ^ 2 * (z : ℚ)) = (u₁ : ℚ) ^ 2 + (D : ℚ) * (v₁ : ℚ) ^ 2 := by
      exact_mod_cast hN1_int
    linarith
  have h7 : syzygyNorm (⟨(u₂ : ℚ) / 2, xQ 1 / 2⟩ : SyzygyAlgebra (D : ℚ)) =
      (y : ℚ) * (z : ℚ) ^ 2 := by
    rw [hxQ1]
    unfold syzygyNorm syzygyConj
    simp
    have hq : 4 * ((y : ℚ) * (z : ℚ) ^ 2) = (u₂ : ℚ) ^ 2 + (D : ℚ) * (v₂ : ℚ) ^ 2 := by
      exact_mod_cast hN2_int
    linarith
  have hne : (y : ℚ) * (z : ℚ) * (s : ℚ) * xQ 0 ≠ 0 := by
    rw [hxQ0]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact Nat.cast_ne_zero.mpr hy_pos.ne'
    · exact Nat.cast_ne_zero.mpr hz_pos.ne'
    · exact Int.cast_ne_zero.mpr (by omega)
    · exact Int.cast_ne_zero.mpr hv₁_ne
  obtain ⟨hy_syz, hz_syz, hr_syz, hD_syz, hu1_syz, hu2_syz, hw1_syz, hw2_syz⟩ :=
    syzygy_converse (y : ℚ) (z : ℚ) (r : ℚ) (D : ℚ) (u₁ : ℚ) (u₂ : ℚ) (w₁ : ℚ) (w₂ : ℚ)
      xQ (s : ℚ) hne h1 h2 h3 h4 h5 h6 h7
  -- Prove condition (4) helper for β₁ and β₂
  have hcond4_beta : ∀ (p : ℕ), p.Prime → ¬ p ∣ D →
      ∀ (J : Ideal (quadInt D)) (b : quadInt D) (w t : ℤ),
        IsPrimitiveMaxIdeal D J → J ^ 3 = Ideal.span {b} →
        ((e.symm b : quadOrder D) : ℂ) =
          ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 →
        ¬ ((p : ℤ) ∣ w ∧ (p : ℤ) ∣ t ∧
          (2 : ℤ) ∣ w / (p : ℤ) - (t / (p : ℤ)) * (D : ℤ)) := by
    intro p hp hndvd J b w t hprim hb hbc ⟨hdw, hdt, hd2⟩
    have hmem : ((w : ℂ) + (t : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∈ quadOrder D :=
      hbc ▸ (e.symm b).2
    have hmod : w / (p : ℤ) ≡ (t / (p : ℤ)) * (D : ℤ) [ZMOD 2] :=
      Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hd2)
    obtain ⟨η, hη_mem, hη_eq⟩ :=
      (((quadOrder_mem_iff D 1 D hD_neg hD_fund le_rfl (by ring)).2.2.1 p hp w t hmem).1).mpr
        ⟨hdw, hdt, hmod⟩
    have hdiv_order : e.symm b = (p : quadOrder D) * ⟨η, hη_mem⟩ := by
      apply Subtype.ext
      rw [hbc, hη_eq]
      simp
    have hdiv_int : b = (p : quadInt D) * e ⟨η, hη_mem⟩ := by
      have := congrArg e hdiv_order
      simpa using this
    have hle : J ^ 3 ≤ Ideal.span {(p : quadInt D)} := by
      rw [hb, Ideal.span_singleton_le_span_singleton]
      exact ⟨e ⟨η, hη_mem⟩, hdiv_int⟩
    exact not_pow_three_le_span_prime hD_fund hp hndvd hprim hle
  -- Prove IsOrderValid x s
  have hvalid : IsOrderValid x s := by
    refine ⟨hs1, mul_ne_zero hv₁_ne hv₂_ne, (y : ℤ), (z : ℤ), r, (D : ℤ), u₁, u₂, w₁, w₂,
      ?_, ?_, hr_syz, ?_, hu1_syz, hu2_syz, hw1_syz, hw2_syz,
      by omega, by omega, by omega, ?_,
      hα₁_mod, hα₂_mod, hγ_mod, hβ₁_mod, hβ₂_mod, ?_⟩
    · simpa using hy_syz
    · simpa using hz_syz
    · simpa using hD_syz
    · omega
    · intro p hp _
      constructor
      · intro hpD
        have hpD_nat : p ∣ D := Int.ofNat_dvd.mp hpD
        refine ⟨fun h => not_sq_dvd_norm_of_ramified hD_fund hp hpD_nat hprim₁ ?_,
          fun h => not_sq_dvd_norm_of_ramified hD_fund hp hpD_nat hprim₂ ?_⟩
        · exact Int.ofNat_dvd.mp (by exact_mod_cast h)
        · exact Int.ofNat_dvd.mp (by exact_mod_cast h)
      · intro hnpD
        have hnpD_nat : ¬ p ∣ D := fun h => hnpD (Int.ofNat_dvd.mpr h)
        exact ⟨hcond4_beta p hp hnpD_nat J₁ b₁ w₁ t₁ hprim₁ hb1_ideal hβ₁_c,
          hcond4_beta p hp hnpD_nat J₂ b₂ w₂ t₂ hprim₂ hb2_ideal hβ₂_c⟩
  have hfv : IsFundValid x s := ⟨hvalid, D, hD_syz, hD_fund⟩
  -- Prove TupleMapsTo x s ⟨D, (J₁, J₂)⟩
  let I₁ := Ideal.map e.symm.toRingHom J₁
  let I₂ := Ideal.map e.symm.toRingHom J₂
  have hI1_prim : IsPrimitiveIdeal D I₁ :=
    (isPrimitiveMaxIdeal_map_equiv e I₁).mp (by dsimp only [I₁]; rw [ideal_map_map_symm]; exact hprim₁)
  have hI2_prim : IsPrimitiveIdeal D I₂ :=
    (isPrimitiveMaxIdeal_map_equiv e I₂).mp (by dsimp only [I₂]; rw [ideal_map_map_symm]; exact hprim₂)
  have hI1_inv : IsInvertibleIdeal D I₁ :=
    ⟨φ.symm c, (hφ I₁ (φ.symm c)).mpr (by
      dsimp only [I₁]
      rw [ideal_map_map_symm, φ.apply_symm_apply]
      exact hrep₁)⟩
  have hI2_inv : IsInvertibleIdeal D I₂ :=
    ⟨φ.symm c⁻¹, (hφ I₂ (φ.symm c⁻¹)).mpr (by
      dsimp only [I₂]
      rw [ideal_map_map_symm, φ.apply_symm_apply]
      exact hrep₂)⟩
  have hI1_cop : IsCoprimeIdeal D I₁ 1 :=
    ⟨ideal_map_equiv_ne_bot e.symm hJ1_ne, Nat.coprime_one_right _⟩
  have hI2_cop : IsCoprimeIdeal D I₂ 1 :=
    ⟨ideal_map_equiv_ne_bot e.symm hJ2_ne, Nat.coprime_one_right _⟩
  have hI1_norm : (idealNorm D I₁ : ℤ) = (y : ℤ) := by
    rw [idealNorm_map_symm]
  have hI2_norm : (idealNorm D I₂ : ℤ) = (z : ℤ) := by
    rw [idealNorm_map_symm]
  have hI_a1 : I₁ ^ 2 * Ideal.map (orderConj D).toRingHom I₂ = Ideal.span {α₁} := by
    dsimp only [I₁, I₂, α₁]
    rw [← Ideal.map_pow, ← ideal_map_ringEquiv_symm_conj e he, ← Ideal.map_mul, ha1,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hI_a2 : Ideal.map (orderConj D).toRingHom I₁ * I₂ ^ 2 = Ideal.span {α₂} := by
    dsimp only [I₁, I₂, α₂]
    rw [← Ideal.map_pow, ← ideal_map_ringEquiv_symm_conj e he, ← Ideal.map_mul, ha2,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hI_g : I₁ * I₂ = Ideal.span {γ} := by
    dsimp only [I₁, I₂, γ]
    rw [← Ideal.map_mul, hg_ideal, Ideal.map_span, Set.image_singleton]
    rfl
  have hI_b1 : I₁ ^ 3 = Ideal.span {β₁} := by
    dsimp only [I₁, β₁]
    rw [← Ideal.map_pow, hb1_ideal, Ideal.map_span, Set.image_singleton]
    rfl
  have hI_b2 : I₂ ^ 3 = Ideal.span {β₂} := by
    dsimp only [I₂, β₂]
    rw [← Ideal.map_pow, hb2_ideal, Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨x, s, hfv, hD4, hD_fund, hD_syz, hy_syz, hz_syz, e, α₁, α₂, γ, β₁, β₂, he, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hu1_syz]; simpa [x] using hα₁_c
    · rw [← hu2_syz]; simpa [x] using hα₂_c
    · rw [← hr_syz]; simpa [x] using hγ_c
    · rw [← hw1_syz]; simpa [x] using hβ₁_c
    · rw [← hw2_syz]; simpa [x] using hβ₂_c
  · exact ⟨hI1_prim, hI2_prim, hI1_inv, hI2_inv, hI1_cop, hI2_cop, hI1_norm, hI2_norm,
      hI_a1, hI_a2, hI_g, hI_b1, hI_b2⟩

private lemma tupleMapsTo_surjective (T : FundTargetType) :
    ∃ (x : Fin 4 → ℤ) (s : ℤ), IsFundValid x s ∧ TupleMapsTo x s T.1 := by
  rcases T with ⟨⟨D, ⟨J₁, J₂⟩⟩, hD4, hD_fund, hprim₁, hprim₂, hndeg, c, hc3, hrep₁, hrep₂⟩
  exact tupleMapsTo_surjective_aux D J₁ J₂ hD4 hD_fund hprim₁ hprim₂ hndeg c hc3 hrep₁ hrep₂

private lemma neg_isFundValid {x : Fin 4 → ℤ} {s : ℤ} (hfv : IsFundValid x s) :
    IsFundValid (-x) s ∧ x ≠ -x := by
  obtain ⟨hvalid, D, hD_eq, hD_fund⟩ := hfv
  obtain ⟨y, z, r, D_int, u₁, u₂, w₁, w₂, hy, hz, _⟩ := hvalid.2.2
  have hneg := (orderValid_two_to_one x s D 1 D y z hvalid hy hz hD_eq (by ring)
    hD_fund le_rfl odd_one (by simp)).2
  exact ⟨⟨hneg.2.1, D, hneg.2.2.2.2, hD_fund⟩, fun h => hneg.1 (Prod.ext h.symm rfl)⟩

theorem fundValid_two_to_one_surjection :
    ∃ Φ : {p : (Fin 4 → ℤ) × ℤ // IsFundValid p.1 p.2} →
      {T : Σ D : ℕ, Ideal (quadInt D) × Ideal (quadInt D) //
        4 < T.1 ∧ IsNegFundDisc T.1 ∧
        IsPrimitiveMaxIdeal T.1 T.2.1 ∧ IsPrimitiveMaxIdeal T.1 T.2.2 ∧
        ¬ IsDegeneratePair T.1 T.2.1 T.2.2 ∧
        ∃ c : ClassGroup (quadInt T.1), c ∈ cl3Subgroup T.1 ∧
          RepresentsMaxClass T.1 T.2.1 c ∧ RepresentsMaxClass T.1 T.2.2 c⁻¹},
      Function.Surjective Φ ∧
      (∀ p,
        ((Φ p).1.1 : ℚ) = syzygyD (fun i => (p.1.1 i : ℚ)) (p.1.2 : ℚ) ∧
        (maxIdealNorm (Φ p).1.1 (Φ p).1.2.1 : ℚ) =
          syzygyY (fun i => (p.1.1 i : ℚ)) (p.1.2 : ℚ) ∧
        (maxIdealNorm (Φ p).1.1 (Φ p).1.2.2 : ℚ) =
          syzygyZ (fun i => (p.1.1 i : ℚ)) (p.1.2 : ℚ)) ∧
      (∀ T, ∃ (x : Fin 4 → ℤ) (s : ℤ),
        IsFundValid x s ∧ IsFundValid (-x) s ∧ x ≠ -x ∧
        ∀ q, Φ q = T ↔ q.1 = (x, s) ∨ q.1 = (-x, s)) := by
  let Φ : {p : (Fin 4 → ℤ) × ℤ // IsFundValid p.1 p.2} → FundTargetType :=
    fun p => (tupleMapsTo_exists p.1.1 p.1.2 p.2).choose
  have hΦ : ∀ p, TupleMapsTo p.1.1 p.1.2 (Φ p).1 :=
    fun p => (tupleMapsTo_exists p.1.1 p.1.2 p.2).choose_spec
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro T
    obtain ⟨x, s, hfv, hmap⟩ := tupleMapsTo_surjective T
    refine ⟨⟨(x, s), hfv⟩, Subtype.ext ?_⟩
    exact ((tupleMapsTo_eq_iff hfv hfv hmap (hΦ ⟨(x, s), hfv⟩)).mpr (Or.inl rfl)).symm
  · intro p
    exact ⟨(hΦ p).2.2.1, (hΦ p).2.2.2.1, (hΦ p).2.2.2.2.1⟩
  · intro T
    obtain ⟨x, s, hfv, hmap⟩ := tupleMapsTo_surjective T
    obtain ⟨hfv_neg, hx_ne⟩ := neg_isFundValid hfv
    refine ⟨x, s, hfv, hfv_neg, hx_ne, fun q => ?_⟩
    exact ⟨fun h => (tupleMapsTo_eq_iff hfv q.2 hmap (hΦ q)).mp (congrArg Subtype.val h).symm,
      fun h => Subtype.ext ((tupleMapsTo_eq_iff hfv q.2 hmap (hΦ q)).mpr h).symm⟩

end Cl3DhN2Lattice
end
