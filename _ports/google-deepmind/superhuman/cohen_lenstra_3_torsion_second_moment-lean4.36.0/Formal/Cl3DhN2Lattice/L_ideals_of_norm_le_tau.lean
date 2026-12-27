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
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma isNegDisc_of_isNegFundDisc {D₀ : ℕ} (hD₀ : IsNegFundDisc D₀) : IsNegDisc D₀ := by
  rcases hD₀ with ⟨hmod, _⟩ | ⟨m, rfl, hm, _⟩
  · exact ⟨by omega, Or.inr hmod⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

private lemma subsingleton_of_natCard_eq_one {α : Type*} (h : Nat.card α = 1) :
    Subsingleton α := by
  have : Finite α := (Nat.card_pos_iff.mp (by omega)).2
  refine ⟨fun x y => ?_⟩
  by_contra hne
  let f : Bool → α := fun b => if b then x else y
  have hfinj : Function.Injective f := by
    rintro (_ | _) (_ | _) hij <;> simp [f] at hij ⊢
    · exact absurd hij.symm hne
    · exact absurd hij hne
  have h2 : Nat.card Bool ≤ Nat.card α := Nat.card_le_card_of_injective f hfinj
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

private lemma natCard_le_one_of_subsingleton {α : Type*} [Subsingleton α] : Nat.card α ≤ 1 := by
  have h := Nat.card_le_card_of_injective (fun _ : α => (0 : Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _)
  rwa [Nat.card_fin] at h

private lemma maxOrderConj_map_involutive (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map (maxOrderConj D₀).toRingHom I) = I := by
  rw [Ideal.map_map]
  have hcomp : (maxOrderConj D₀).toRingHom.comp (maxOrderConj D₀).toRingHom = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    apply IsFractionRing.injective (quadInt D₀) (quadField D₀)
    change algebraMap (quadInt D₀) (quadField D₀) (maxOrderConj D₀ (maxOrderConj D₀ x)) =
      algebraMap (quadInt D₀) (quadField D₀) x
    rw [algebraMap_maxOrderConj, algebraMap_maxOrderConj]
    exact Subtype.ext (by simp [quadFieldConj])
  rw [hcomp, Ideal.map_id]

private lemma maxIdealNorm_bot (D₀ : ℕ) : maxIdealNorm D₀ ⊥ = 0 := by
  unfold maxIdealNorm
  have hinj : Function.Injective
      (fun n : ℕ => Ideal.Quotient.mk (⊥ : Ideal (quadInt D₀)) (n : quadInt D₀)) := by
    intro a b h
    rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h
    exact Nat.cast_injective h
  have : Infinite (quadInt D₀ ⧸ (⊥ : Ideal (quadInt D₀))) := Infinite.of_injective _ hinj
  exact Nat.card_eq_zero_of_infinite

private lemma ideal_ne_bot_of_maxIdealNorm_pos {D₀ : ℕ} {I : Ideal (quadInt D₀)}
    (h : 0 < maxIdealNorm D₀ I) : I ≠ ⊥ := by
  rintro rfl
  rw [maxIdealNorm_bot] at h
  omega

private lemma ideal_eq_top_of_maxIdealNorm_eq_one {D₀ : ℕ} {I : Ideal (quadInt D₀)}
    (h : maxIdealNorm D₀ I = 1) : I = ⊤ := by
  have : Subsingleton (quadInt D₀ ⧸ I) := subsingleton_of_natCard_eq_one h
  have h10 : Ideal.Quotient.mk I (1 : quadInt D₀) = Ideal.Quotient.mk I 0 :=
    Subsingleton.elim _ _
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem] at h10
  exact Ideal.eq_top_of_isUnit_mem I h10 isUnit_one

private lemma maxIdealNorm_span_nat (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) (m : ℕ) (hm : 0 < m) :
    maxIdealNorm D₀ (Ideal.span {(m : quadInt D₀)}) = m ^ 2 := by
  obtain ⟨⟨e, _⟩, _⟩ := quadField_ringOfIntegers_eq.2.1 D₀ hD₀
  have hmap : Ideal.map e.toRingHom (Ideal.span {(m : quadOrder D₀)}) =
      Ideal.span {(m : quadInt D₀)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have heq : (quadOrder D₀ ⧸ Ideal.span {(m : quadOrder D₀)}) ≃+*
      (quadInt D₀ ⧸ Ideal.span {(m : quadInt D₀)}) :=
    Ideal.quotientEquiv (Ideal.span {(m : quadOrder D₀)}) (Ideal.span {(m : quadInt D₀)})
      e hmap.symm
  have hcard : maxIdealNorm D₀ (Ideal.span {(m : quadInt D₀)}) =
      idealNorm D₀ (Ideal.span {(m : quadOrder D₀)}) :=
    (Nat.card_congr heq.toEquiv).symm
  rw [hcard]
  exact (quadOrder_norm_eq_index D₀ (isNegDisc_of_isNegFundDisc hD₀)).2.2.1 m hm

private lemma card_ideals_prime_pow (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) (p e : ℕ) (hp : p.Prime) :
    Finite {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = p ^ e} ∧
      Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = p ^ e} ≤ e + 1 := by
  have hps := quadInt_prime_splitting D₀ hD₀
  have hmul := hps.2.2.1.2
  have hconj := hps.2.2.2.1
  rcases (hps.1 p hp).1 with
    ⟨_, hPprime, hPnorm, hPconj⟩ |
    ⟨_, P, hPprime, hPsq, hPnorm, hPconj, _⟩ |
    ⟨_, P, hPprime, _, _, hPQ, hPnorm, hQnorm⟩
  · -- Inert case: every ideal of norm p^k equals (p)^(k/2)
    set P : Ideal (quadInt D₀) := Ideal.span {(p : quadInt D₀)}
    have hform : ∀ k : ℕ, ∀ I : Ideal (quadInt D₀), maxIdealNorm D₀ I = p ^ k → I = P ^ (k / 2) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro I hI
        cases k with
        | zero =>
          simp only [pow_zero] at hI
          simp [ideal_eq_top_of_maxIdealNorm_eq_one hI, Ideal.one_eq_top]
        | succ k =>
          have hIne : I ≠ ⊥ :=
            ideal_ne_bot_of_maxIdealNorm_pos (by rw [hI]; exact pow_pos hp.pos _)
          have hIC : I * Ideal.map (maxOrderConj D₀).toRingHom I ≤ P := by
            rw [hconj I hIne, hI, Nat.cast_pow, ← Ideal.span_singleton_pow]
            exact Ideal.pow_le_self (Nat.succ_ne_zero k)
          have hIle : I ≤ P := by
            rcases hPprime.mul_le.mp hIC with h | h
            · exact h
            · have := Ideal.map_mono (f := (maxOrderConj D₀).toRingHom) h
              rwa [maxOrderConj_map_involutive, hPconj] at this
          obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIle
          have hPne : P ≠ ⊥ := by
            intro h; rw [h, Ideal.bot_mul] at hIJ; exact hIne hIJ
          have hJne : J ≠ ⊥ := by
            intro h; rw [h, Ideal.mul_bot] at hIJ; exact hIne hIJ
          have hnormJ : p ^ (k + 1) = p ^ 2 * maxIdealNorm D₀ J := by
            rw [← hI, hIJ, hmul P J hPne hJne, hPnorm]
          cases k with
          | zero =>
            simp only [zero_add, pow_one] at hnormJ
            have hJpos : 1 ≤ maxIdealNorm D₀ J := by
              rcases Nat.eq_zero_or_pos (maxIdealNorm D₀ J) with h0 | hpos
              · rw [h0, mul_zero] at hnormJ; exact absurd hnormJ hp.ne_zero
              · exact hpos
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          | succ k' =>
            have hJeq : maxIdealNorm D₀ J = p ^ k' := by
              have hpow : p ^ (k' + 2) = p ^ 2 * p ^ k' := by ring
              rw [hpow] at hnormJ
              exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hnormJ).symm
            have hJform := ih k' (by omega) J hJeq
            have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
            rw [hIJ, hJform, hdiv, pow_succ']
    have : Subsingleton {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = p ^ e} :=
      ⟨fun a b => Subtype.ext ((hform e a.1 a.2).trans (hform e b.1 b.2).symm)⟩
    exact ⟨inferInstance, natCard_le_one_of_subsingleton.trans (by omega)⟩
  · -- Ramified case: every ideal of norm p^k equals P^k
    have hform : ∀ k : ℕ, ∀ I : Ideal (quadInt D₀), maxIdealNorm D₀ I = p ^ k → I = P ^ k := by
      intro k
      induction k with
      | zero =>
        intro I hI
        simp only [pow_zero] at hI
        simp [ideal_eq_top_of_maxIdealNorm_eq_one hI, Ideal.one_eq_top]
      | succ k ih =>
        intro I hI
        have hIne : I ≠ ⊥ :=
          ideal_ne_bot_of_maxIdealNorm_pos (by rw [hI]; exact pow_pos hp.pos _)
        have hIC : I * Ideal.map (maxOrderConj D₀).toRingHom I ≤ P := by
          rw [hconj I hIne, hI, Nat.cast_pow, ← Ideal.span_singleton_pow, hPsq, ← pow_mul]
          exact Ideal.pow_le_self (by omega)
        have hIle : I ≤ P := by
          rcases hPprime.mul_le.mp hIC with h | h
          · exact h
          · have := Ideal.map_mono (f := (maxOrderConj D₀).toRingHom) h
            rwa [maxOrderConj_map_involutive, hPconj] at this
        obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIle
        have hPne : P ≠ ⊥ := by
          intro h; rw [h, Ideal.bot_mul] at hIJ; exact hIne hIJ
        have hJne : J ≠ ⊥ := by
          intro h; rw [h, Ideal.mul_bot] at hIJ; exact hIne hIJ
        have hnormJ : p ^ (k + 1) = p * maxIdealNorm D₀ J := by
          rw [← hI, hIJ, hmul P J hPne hJne, hPnorm]
        have hJeq : maxIdealNorm D₀ J = p ^ k := by
          rw [pow_succ'] at hnormJ
          exact (Nat.eq_of_mul_eq_mul_left hp.pos hnormJ).symm
        rw [hIJ, ih J hJeq, pow_succ']
    have : Subsingleton {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = p ^ e} :=
      ⟨fun a b => Subtype.ext ((hform e a.1 a.2).trans (hform e b.1 b.2).symm)⟩
    exact ⟨inferInstance, natCard_le_one_of_subsingleton.trans (by omega)⟩
  · -- Split case: every ideal of norm p^k equals P^j * Q^(k - j) for some j : Fin (k + 1)
    set Q : Ideal (quadInt D₀) := Ideal.map (maxOrderConj D₀).toRingHom P
    have hform : ∀ k : ℕ, ∀ I : Ideal (quadInt D₀), maxIdealNorm D₀ I = p ^ k →
        ∃ j : Fin (k + 1), I = P ^ j.1 * Q ^ (k - j.1) := by
      intro k
      induction k with
      | zero =>
        intro I hI
        simp only [pow_zero] at hI
        exact ⟨⟨0, by omega⟩, by simp [ideal_eq_top_of_maxIdealNorm_eq_one hI, Ideal.one_eq_top]⟩
      | succ k ih =>
        intro I hI
        have hIne : I ≠ ⊥ :=
          ideal_ne_bot_of_maxIdealNorm_pos (by rw [hI]; exact pow_pos hp.pos _)
        have hIC : I * Ideal.map (maxOrderConj D₀).toRingHom I ≤ P := by
          rw [hconj I hIne, hI, Nat.cast_pow, ← Ideal.span_singleton_pow, hPQ, mul_pow]
          exact le_trans Ideal.mul_le_left (Ideal.pow_le_self (Nat.succ_ne_zero k))
        rcases hPprime.mul_le.mp hIC with hIle | hCle
        · obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIle
          have hPne : P ≠ ⊥ := by
            intro h; rw [h, Ideal.bot_mul] at hIJ; exact hIne hIJ
          have hJne : J ≠ ⊥ := by
            intro h; rw [h, Ideal.mul_bot] at hIJ; exact hIne hIJ
          have hnormJ : p ^ (k + 1) = p * maxIdealNorm D₀ J := by
            rw [← hI, hIJ, hmul P J hPne hJne, hPnorm]
          have hJeq : maxIdealNorm D₀ J = p ^ k := by
            rw [pow_succ'] at hnormJ
            exact (Nat.eq_of_mul_eq_mul_left hp.pos hnormJ).symm
          obtain ⟨j, hj⟩ := ih J hJeq
          refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
          simp only [Nat.add_sub_add_right]
          rw [hIJ, hj, pow_succ', mul_assoc]
        · have hIle : I ≤ Q := by
            have := Ideal.map_mono (f := (maxOrderConj D₀).toRingHom) hCle
            rwa [maxOrderConj_map_involutive] at this
          obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIle
          have hQne : Q ≠ ⊥ := by
            intro h; rw [h, Ideal.bot_mul] at hIJ; exact hIne hIJ
          have hJne : J ≠ ⊥ := by
            intro h; rw [h, Ideal.mul_bot] at hIJ; exact hIne hIJ
          have hnormJ : p ^ (k + 1) = p * maxIdealNorm D₀ J := by
            rw [← hI, hIJ, hmul Q J hQne hJne, hQnorm]
          have hJeq : maxIdealNorm D₀ J = p ^ k := by
            rw [pow_succ'] at hnormJ
            exact (Nat.eq_of_mul_eq_mul_left hp.pos hnormJ).symm
          obtain ⟨j, hj⟩ := ih J hJeq
          refine ⟨⟨j.1, by omega⟩, ?_⟩
          have hsub : k + 1 - j.1 = k - j.1 + 1 := by omega
          rw [hIJ, hj, hsub, pow_succ', mul_left_comm]
    let f : {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = p ^ e} → Fin (e + 1) :=
      fun I => (hform e I.1 I.2).choose
    have hfinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have ha := (hform e a.1 a.2).choose_spec
      have hb := (hform e b.1 b.2).choose_spec
      change a.1 = P ^ (f a).1 * Q ^ (e - (f a).1) at ha
      change b.1 = P ^ (f b).1 * Q ^ (e - (f b).1) at hb
      rw [ha, hb, hab]
    refine ⟨Finite.of_injective f hfinj, ?_⟩
    calc Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = p ^ e}
        ≤ Nat.card (Fin (e + 1)) := Nat.card_le_card_of_injective f hfinj
      _ = e + 1 := Nat.card_fin (e + 1)

private lemma card_ideals_coprime_mul (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b)
    (hfa : Finite {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a})
    (hfb : Finite {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = b}) :
    Finite {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a * b} ∧
      Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a * b} ≤
        Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a} *
          Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = b} := by
  have hps := quadInt_prime_splitting D₀ hD₀
  have hmul := hps.2.2.1.2
  have hconj := hps.2.2.2.1
  have hdecomp : ∀ I : Ideal (quadInt D₀), maxIdealNorm D₀ I = a * b →
      I = (I ⊔ Ideal.span {(a : quadInt D₀)}) * (I ⊔ Ideal.span {(b : quadInt D₀)}) ∧
      maxIdealNorm D₀ (I ⊔ Ideal.span {(a : quadInt D₀)}) = a ∧
      maxIdealNorm D₀ (I ⊔ Ideal.span {(b : quadInt D₀)}) = b := by
    intro I hI
    set I₁ : Ideal (quadInt D₀) := I ⊔ Ideal.span {(a : quadInt D₀)}
    set I₂ : Ideal (quadInt D₀) := I ⊔ Ideal.span {(b : quadInt D₀)}
    have hIeq : I = I₁ * I₂ := by
      apply le_antisymm
      · intro x hx
        have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
          have := Nat.gcd_eq_gcd_ab a b
          rw [hcop.gcd_eq_one, Nat.cast_one] at this
          exact this
        have hbez' : (1 : quadInt D₀) = (a : quadInt D₀) * (Nat.gcdA a b : quadInt D₀) +
            (b : quadInt D₀) * (Nat.gcdB a b : quadInt D₀) := by
          have := congrArg (Int.cast : ℤ → quadInt D₀) hbez
          simpa using this
        have hx' : x = ((a : quadInt D₀) * (Nat.gcdA a b : quadInt D₀)) * x +
            x * ((b : quadInt D₀) * (Nat.gcdB a b : quadInt D₀)) := by
          calc x = 1 * x := (one_mul x).symm
            _ = _ := by rw [hbez']; ring
        rw [hx']
        refine Ideal.add_mem _ (Ideal.mul_mem_mul ?_ ?_) (Ideal.mul_mem_mul ?_ ?_)
        · exact (le_sup_right : Ideal.span {(a : quadInt D₀)} ≤ I₁)
            (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
        · exact (le_sup_left : I ≤ I₂) hx
        · exact (le_sup_left : I ≤ I₁) hx
        · exact (le_sup_right : Ideal.span {(b : quadInt D₀)} ≤ I₂)
            (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      · have hab_mem : ((a * b : ℕ) : quadInt D₀) ∈ I := by
          have hIne : I ≠ ⊥ := ideal_ne_bot_of_maxIdealNorm_pos (by rw [hI]; positivity)
          have hle : Ideal.span {((a * b : ℕ) : quadInt D₀)} ≤ I := by
            rw [← hI, ← hconj I hIne]
            exact Ideal.mul_le_left
          exact hle (Ideal.mem_span_singleton_self _)
        refine Ideal.mul_le.mpr ?_
        intro x hx y hy
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx₂
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hy₂
        have hterm : (a : quadInt D₀) * r * ((b : quadInt D₀) * s) ∈ I := by
          have : (a : quadInt D₀) * r * ((b : quadInt D₀) * s) =
              (r * s) * ((a * b : ℕ) : quadInt D₀) := by push_cast; ring
          rw [this]
          exact I.mul_mem_left _ hab_mem
        have hexp : (x₁ + (a : quadInt D₀) * r) * (y₁ + (b : quadInt D₀) * s) =
            x₁ * y₁ + x₁ * ((b : quadInt D₀) * s) + ((a : quadInt D₀) * r) * y₁ +
              (a : quadInt D₀) * r * ((b : quadInt D₀) * s) := by ring
        rw [hexp]
        exact I.add_mem (I.add_mem (I.add_mem (I.mul_mem_right _ hx₁) (I.mul_mem_right _ hx₁))
          (I.mul_mem_left _ hy₁)) hterm
    have hspan_ne : ∀ m : ℕ, 1 ≤ m → Ideal.span {(m : quadInt D₀)} ≠ ⊥ := by
      intro m hm h
      have hm0 : (m : quadInt D₀) = 0 := by
        have := Ideal.mem_span_singleton_self (m : quadInt D₀)
        rwa [h, Ideal.mem_bot] at this
      have : m = 0 := Nat.cast_eq_zero.mp hm0
      omega
    obtain ⟨K₁, hK₁⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Ideal.span {(a : quadInt D₀)} ≤ I₁)
    change Ideal.span {(a : quadInt D₀)} = I₁ * K₁ at hK₁
    have hI₁ne : I₁ ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at hK₁; exact hspan_ne a ha hK₁
    have hK₁ne : K₁ ≠ ⊥ := by intro h; rw [h, Ideal.mul_bot] at hK₁; exact hspan_ne a ha hK₁
    have hdvd_a2 : maxIdealNorm D₀ I₁ ∣ a ^ 2 := by
      refine ⟨maxIdealNorm D₀ K₁, ?_⟩
      rw [← maxIdealNorm_span_nat D₀ hD₀ a (by omega), hK₁, hmul I₁ K₁ hI₁ne hK₁ne]
    obtain ⟨K₂, hK₂⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Ideal.span {(b : quadInt D₀)} ≤ I₂)
    change Ideal.span {(b : quadInt D₀)} = I₂ * K₂ at hK₂
    have hI₂ne : I₂ ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at hK₂; exact hspan_ne b hb hK₂
    have hK₂ne : K₂ ≠ ⊥ := by intro h; rw [h, Ideal.mul_bot] at hK₂; exact hspan_ne b hb hK₂
    have hdvd_b2 : maxIdealNorm D₀ I₂ ∣ b ^ 2 := by
      refine ⟨maxIdealNorm D₀ K₂, ?_⟩
      rw [← maxIdealNorm_span_nat D₀ hD₀ b (by omega), hK₂, hmul I₂ K₂ hI₂ne hK₂ne]
    have hprod : a * b = maxIdealNorm D₀ I₁ * maxIdealNorm D₀ I₂ := by
      rw [← hI, hIeq, hmul I₁ I₂ hI₁ne hI₂ne]
    have hdvd_a : maxIdealNorm D₀ I₁ ∣ a :=
      ((hcop.pow_left 2).coprime_dvd_left hdvd_a2).dvd_of_dvd_mul_right
        ⟨maxIdealNorm D₀ I₂, hprod⟩
    have hdvd_b : maxIdealNorm D₀ I₂ ∣ b :=
      ((hcop.symm.pow_left 2).coprime_dvd_left hdvd_b2).dvd_of_dvd_mul_right
        ⟨maxIdealNorm D₀ I₁, by linarith⟩
    have hle_a : maxIdealNorm D₀ I₁ ≤ a := Nat.le_of_dvd (by omega) hdvd_a
    have hle_b : maxIdealNorm D₀ I₂ ≤ b := Nat.le_of_dvd (by omega) hdvd_b
    have heq_a : maxIdealNorm D₀ I₁ = a := by
      by_contra hne
      have hlt : maxIdealNorm D₀ I₁ < a := lt_of_le_of_ne hle_a hne
      have : maxIdealNorm D₀ I₁ * maxIdealNorm D₀ I₂ < a * b :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_b) (Nat.mul_lt_mul_of_pos_right hlt (by omega))
      omega
    have heq_b : maxIdealNorm D₀ I₂ = b := by
      rw [heq_a] at hprod
      exact (Nat.eq_of_mul_eq_mul_left (by omega) hprod).symm
    exact ⟨hIeq, heq_a, heq_b⟩
  let f : {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a * b} →
      {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a} ×
        {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = b} :=
    fun I =>
      (⟨I.1 ⊔ Ideal.span {(a : quadInt D₀)}, (hdecomp I.1 I.2).2.1⟩,
       ⟨I.1 ⊔ Ideal.span {(b : quadInt D₀)}, (hdecomp I.1 I.2).2.2⟩)
  have hfinj : Function.Injective f := by
    intro I J hIJ
    have h1 : I.1 ⊔ Ideal.span {(a : quadInt D₀)} = J.1 ⊔ Ideal.span {(a : quadInt D₀)} :=
      congrArg (fun p => p.1.1) hIJ
    have h2 : I.1 ⊔ Ideal.span {(b : quadInt D₀)} = J.1 ⊔ Ideal.span {(b : quadInt D₀)} :=
      congrArg (fun p => p.2.1) hIJ
    apply Subtype.ext
    rw [(hdecomp I.1 I.2).1, (hdecomp J.1 J.2).1, h1, h2]
  refine ⟨Finite.of_injective f hfinj, ?_⟩
  calc Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a * b}
      ≤ Nat.card ({I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a} ×
          {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = b}) :=
        Nat.card_le_card_of_injective f hfinj
    _ = Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a} *
          Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = b} :=
        Nat.card_prod _ _

private lemma card_ideals_le_tau (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) (M : ℕ) (hM : 1 ≤ M) :
    Finite {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = M} ∧
      Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = M} ≤ (Nat.divisors M).card := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1
      have : Subsingleton {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = 1} :=
        ⟨fun a b => Subtype.ext ((ideal_eq_top_of_maxIdealNorm_eq_one a.2).trans
          (ideal_eq_top_of_maxIdealNorm_eq_one b.2).symm)⟩
      refine ⟨inferInstance, ?_⟩
      have h1 : (Nat.divisors 1).card = 1 := by decide
      rw [h1]
      exact natCard_le_one_of_subsingleton
    · set p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ M := Nat.minFac_dvd M
      set e := M.factorization p
      have hpe_dvd : p ^ e ∣ M := Nat.ordProj_dvd M p
      have he_pos : 1 ≤ e :=
        (hp.dvd_iff_one_le_factorization (by omega : M ≠ 0)).mp hpdvd
      set a := p ^ e
      set b := M / a
      have hab : M = a * b := (Nat.mul_div_cancel' hpe_dvd).symm
      have ha_ge2 : 2 ≤ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h0 | hpos
        · rw [h0, mul_zero] at hab; omega
        · exact hpos
      have hb_lt : b < M := by
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = M := hab.symm
      have hnotdvd : ¬ p ∣ b := by
        intro hd
        obtain ⟨c, hc⟩ := hd
        have h1 : p ^ (e + 1) ∣ M := by
          refine ⟨c, ?_⟩
          rw [hab, hc]
          change p ^ e * (p * c) = p ^ (e + 1) * c
          ring
        have h2 : e + 1 ≤ M.factorization p :=
          (hp.pow_dvd_iff_le_factorization (by omega : M ≠ 0)).mp h1
        omega
      have hcop : Nat.Coprime a b := (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left e
      obtain ⟨hfa, hca⟩ := card_ideals_prime_pow D₀ hD₀ p e hp
      obtain ⟨hfb, hcb⟩ := ih b hb_lt hb_pos
      have hdiv_a : e + 1 ≤ (Nat.divisors a).card := by
        calc e + 1 = (Finset.range (e + 1)).card := (Finset.card_range _).symm
          _ ≤ (Nat.divisors a).card := by
            refine Finset.card_le_card_of_injOn (fun j => p ^ j) ?_ ?_
            · intro j hj
              rw [Finset.mem_coe, Finset.mem_range] at hj
              rw [Finset.mem_coe, Nat.mem_divisors]
              exact ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero _ hp.ne_zero⟩
            · intro j₁ _ j₂ _ h
              exact Nat.pow_right_injective hp.two_le h
      have hdiv_ab : (Nat.divisors a).card * (Nat.divisors b).card ≤
          (Nat.divisors (a * b)).card := by
        calc (Nat.divisors a).card * (Nat.divisors b).card
            = (Nat.divisors a ×ˢ Nat.divisors b).card := (Finset.card_product _ _).symm
          _ ≤ (Nat.divisors (a * b)).card := by
            refine Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.1 * x.2) ?_ ?_
            · rintro ⟨d₁, d₂⟩ h
              rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h
              rw [Finset.mem_coe, Nat.mem_divisors]
              exact ⟨mul_dvd_mul h.1.1 h.2.1, mul_ne_zero h.1.2 h.2.2⟩
            · rintro ⟨d₁, d₂⟩ h₁ ⟨d₁', d₂'⟩ h₂ hmul_eq
              rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
              have hd1 : d₁ ∣ d₁' :=
                ((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right
                  ⟨d₂, hmul_eq.symm⟩
              have hd1' : d₁' ∣ d₁ :=
                ((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right
                  ⟨d₂', hmul_eq⟩
              have heq1 : d₁ = d₁' := Nat.dvd_antisymm hd1 hd1'
              have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (by omega)
              have heq2 : d₂ = d₂' := by
                rw [heq1] at hmul_eq
                exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
              exact Prod.ext heq1 heq2
      rw [hab]
      obtain ⟨hfab, hcab⟩ := card_ideals_coprime_mul D₀ hD₀ (by omega) hb_pos hcop hfa hfb
      refine ⟨hfab, ?_⟩
      calc Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a * b}
          ≤ Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = a} *
              Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = b} := hcab
        _ ≤ (e + 1) * (Nat.divisors b).card := Nat.mul_le_mul hca hcb
        _ ≤ (Nat.divisors a).card * (Nat.divisors b).card := Nat.mul_le_mul_right _ hdiv_a
        _ ≤ (Nat.divisors (a * b)).card := hdiv_ab

private lemma maxIdealNorm_span_singleton_eq (D₀ : ℕ) (ξ : quadInt D₀) (M : ℕ)
    (hξ : Algebra.norm ℤ ξ = (M : ℤ)) :
    maxIdealNorm D₀ (Ideal.span {ξ}) = M := by
  have h1 : Ideal.absNorm (Ideal.span {ξ}) = (Algebra.norm ℤ ξ).natAbs :=
    Ideal.absNorm_span_singleton ξ
  have h2 : maxIdealNorm D₀ (Ideal.span {ξ}) = Ideal.absNorm (Ideal.span {ξ}) := by
    rw [maxIdealNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [h2, h1, hξ, Int.natAbs_natCast]

theorem quadInt_card_norm_le_six_tau (D₀ : ℕ) (hD₀ : IsNegFundDisc D₀) (M : ℕ) (hM : 1 ≤ M) :
    (Finite {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = M} ∧
      Nat.card {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = M} ≤ (Nat.divisors M).card) ∧
    (Finite {ξ : quadInt D₀ // Algebra.norm ℤ ξ = (M : ℤ)} ∧
      Nat.card {ξ : quadInt D₀ // Algebra.norm ℤ ξ = (M : ℤ)} ≤ 6 * (Nat.divisors M).card) := by
  classical
  have hpart1 := card_ideals_le_tau D₀ hD₀ M hM
  refine ⟨hpart1, ?_⟩
  obtain ⟨hfinB, hcardB⟩ := hpart1
  have hunits_mem : Nat.card ((quadInt D₀)ˣ) ∈ ({2, 4, 6} : Set ℕ) :=
    (quadField_ringOfIntegers_eq.2.2 D₀ hD₀).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hunits_mem
  have hunits_pos : 0 < Nat.card ((quadInt D₀)ˣ) := by omega
  have hunits_le : Nat.card ((quadInt D₀)ˣ) ≤ 6 := by omega
  have : Finite ((quadInt D₀)ˣ) := (Nat.card_pos_iff.mp hunits_pos).2
  let A := {ξ : quadInt D₀ // Algebra.norm ℤ ξ = (M : ℤ)}
  let B := {I : Ideal (quadInt D₀) // maxIdealNorm D₀ I = M}
  let φ : A → B := fun ξ => ⟨Ideal.span {ξ.1}, maxIdealNorm_span_singleton_eq D₀ ξ.1 M ξ.2⟩
  let rep : B → quadInt D₀ := fun I => if h : ∃ ξ : A, φ ξ = I then h.choose.1 else 0
  have hassoc : ∀ ξ : A, ∃ u : (quadInt D₀)ˣ, rep (φ ξ) * (u : quadInt D₀) = ξ.1 := by
    intro ξ
    have hex : ∃ η : A, φ η = φ ξ := ⟨ξ, rfl⟩
    have hrep_eq : rep (φ ξ) = hex.choose.1 := dif_pos hex
    have hspan : Ideal.span {rep (φ ξ)} = Ideal.span {ξ.1} := by
      rw [hrep_eq]
      exact congrArg Subtype.val hex.choose_spec
    exact Ideal.span_singleton_eq_span_singleton.mp hspan
  let ψ : A → B × (quadInt D₀)ˣ := fun ξ => (φ ξ, (hassoc ξ).choose)
  have hψinj : Function.Injective ψ := by
    intro ξ₁ ξ₂ h
    have h1 : φ ξ₁ = φ ξ₂ := congrArg Prod.fst h
    have h2 : (hassoc ξ₁).choose = (hassoc ξ₂).choose := congrArg Prod.snd h
    apply Subtype.ext
    rw [← (hassoc ξ₁).choose_spec, ← (hassoc ξ₂).choose_spec, h2, h1]
  refine ⟨Finite.of_injective ψ hψinj, ?_⟩
  calc Nat.card A
      ≤ Nat.card (B × (quadInt D₀)ˣ) := Nat.card_le_card_of_injective ψ hψinj
    _ = Nat.card B * Nat.card ((quadInt D₀)ˣ) := Nat.card_prod _ _
    _ ≤ (Nat.divisors M).card * 6 := Nat.mul_le_mul hcardB hunits_le
    _ = 6 * (Nat.divisors M).card := mul_comm _ _

end Cl3DhN2Lattice
end
