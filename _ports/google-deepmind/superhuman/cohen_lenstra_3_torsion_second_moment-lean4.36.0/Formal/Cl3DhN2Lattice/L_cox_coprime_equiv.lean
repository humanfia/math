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
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma nat_coprime_card_quotient_iff_sup_span_eq_top {R : Type*} [CommRing R]
    (I : Ideal R) [Finite (R ⧸ I)] (f : ℕ) :
    Nat.Coprime (Nat.card (R ⧸ I)) f ↔ I + Ideal.span {(f : R)} = ⊤ := by
  have : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  constructor
  · intro hcop
    set n := Nat.card (R ⧸ I)
    have hn_mem : (n : R) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk I (n : R) = 0
      rw [map_natCast, ← mul_one (n : R ⧸ I), ← nsmul_eq_mul]
      have hcard : n = Fintype.card (R ⧸ I) := Nat.card_eq_fintype_card
      rw [hcard]
      exact card_nsmul_eq_zero
    have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n f + (f : ℤ) * Nat.gcdB n f := by
      have h := Nat.gcd_eq_gcd_ab n f
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have hbezR : (1 : R) = (n : R) * (Nat.gcdA n f : R) + (f : R) * (Nat.gcdB n f : R) := by
      have h := congrArg (Int.cast (R := R)) hbez
      simpa using h
    rw [Ideal.eq_top_iff_one, hbezR]
    exact Submodule.add_mem_sup (I.mul_mem_right _ hn_mem)
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  · intro htop
    have h1 : (1 : R) ∈ I + Ideal.span {(f : R)} := by
      rw [htop]
      trivial
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp h1
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
    have hinv : (f : R ⧸ I) * Ideal.Quotient.mk I b = 1 := by
      have hmk := congrArg (Ideal.Quotient.mk I) hac
      rw [map_add, map_mul, map_natCast, map_one,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add] at hmk
      exact hmk
    by_contra hnc
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
    have hpn : p ∣ Fintype.card (R ⧸ I) := by
      rw [← Nat.card_eq_fintype_card]
      exact hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpf : p ∣ f := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpn
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hx
      exact hp.ne_one hx.symm
    have hpx : p • x = 0 := by
      rw [← hx]
      exact addOrderOf_nsmul_eq_zero x
    obtain ⟨k, rfl⟩ := hpf
    have hfx : ((p * k : ℕ) : R ⧸ I) * x = 0 := by
      calc
        ((p * k : ℕ) : R ⧸ I) * x = (k : R ⧸ I) * ((p : R ⧸ I) * x) := by push_cast; ring
        _ = (k : R ⧸ I) * (p • x) := by rw [nsmul_eq_mul]
        _ = 0 := by rw [hpx, mul_zero]
    apply hx_ne
    calc
      x = 1 * x := (one_mul x).symm
      _ = (((p * k : ℕ) : R ⧸ I) * Ideal.Quotient.mk I b) * x := by rw [hinv]
      _ = Ideal.Quotient.mk I b * (((p * k : ℕ) : R ⧸ I) * x) := by ring
      _ = 0 := by rw [hfx, mul_zero]

private lemma finite_quotient_of_natCast_mem {R : Type*} [CommRing R] [Module.Finite ℤ R]
    (I : Ideal R) {m : ℕ} (hm : 0 < m) (hmI : (m : R) ∈ I) : Finite (R ⧸ I) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := R)
  let g : ({x // x ∈ s} → Fin m) → (R ⧸ I) :=
    fun a => ∑ x ∈ s.attach, (a x : ℕ) • Ideal.Quotient.mk I x.1
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : r ∈ Submodule.span ℤ (s : Set R) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hr
    obtain ⟨c, -, rfl⟩ := hr
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    refine ⟨fun x => ⟨(c x.1 % (m : ℤ)).toNat, ?_⟩, ?_⟩
    · have hlt := Int.emod_lt_of_pos (c x.1) hm_pos
      have hnn := Int.emod_nonneg (c x.1) hm_pos.ne'
      omega
    · dsimp only [g]
      rw [map_sum, ← Finset.sum_attach s (fun x => Ideal.Quotient.mk I (c x • x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((c x.1 % (m : ℤ)).toNat : ℕ) • Ideal.Quotient.mk I x.1 =
        Ideal.Quotient.mk I (c x.1 • x.1)
      have hnn : 0 ≤ c x.1 % (m : ℤ) := Int.emod_nonneg (c x.1) hm_pos.ne'
      have hdiv : c x.1 % (m : ℤ) + (m : ℤ) * (c x.1 / (m : ℤ)) = c x.1 :=
        Int.emod_add_mul_ediv (c x.1) (m : ℤ)
      have hm_zero : (m : R ⧸ I) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
        exact hmI
      rw [nsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
      congr 1
      rw [← Int.cast_natCast (R := R ⧸ I), Int.toNat_of_nonneg hnn]
      calc
        ((c x.1 % (m : ℤ) : ℤ) : R ⧸ I)
            = ((c x.1 % (m : ℤ) : ℤ) : R ⧸ I) + (m : R ⧸ I) * ((c x.1 / (m : ℤ) : ℤ) : R ⧸ I) := by
              rw [hm_zero, zero_mul, add_zero]
        _ = ((c x.1 % (m : ℤ) + (m : ℤ) * (c x.1 / (m : ℤ)) : ℤ) : R ⧸ I) := by
              rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        _ = ((c x.1 : ℤ) : R ⧸ I) := by rw [hdiv]
  exact Finite.of_surjective g hsurj

private lemma quadInt_exists_pos_natCast_mem (D₀ : ℕ) (hD₀ : 1 ≤ D₀)
    (I : Ideal (quadInt D₀)) (hI : I ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ (m : quadInt D₀) ∈ I := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let z : quadField D₀ := algebraMap (quadInt D₀) (quadField D₀) x
  have hz0 : z ≠ 0 := by
    intro h
    apply hx0
    exact IsFractionRing.injective (quadInt D₀) (quadField D₀) (by rw [map_zero]; exact h)
  obtain ⟨p, q, hzq⟩ := ((quadField_ringOfIntegers_eq.1 D₀ hD₀).2.2.1 (z : ℂ)).mp z.2
  let y : quadInt D₀ := x * maxOrderConj D₀ x
  have hyI : y ∈ I := I.mul_mem_right _ hxI
  let r : ℚ := p ^ 2 + (D₀ : ℚ) * q ^ 2
  have hy_coe : ((algebraMap (quadInt D₀) (quadField D₀) y : quadField D₀) : ℂ) = (r : ℂ) := by
    have hmul : algebraMap (quadInt D₀) (quadField D₀) y = z * quadFieldConj D₀ z := by
      simp [y, z]
    rw [hmul]
    change (z : ℂ) * starRingEnd ℂ (z : ℂ) = (r : ℂ)
    have hI' : starRingEnd ℂ Complex.I = -Complex.I := by simp
    have hR' : starRingEnd ℂ (Real.sqrt D₀ : ℂ) = (Real.sqrt D₀ : ℂ) := by simp
    have hsq : (Complex.I * (Real.sqrt D₀ : ℂ)) ^ 2 = -(D₀ : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D₀),
        Complex.ofReal_natCast, neg_one_mul]
    rw [hzq, map_add, map_mul, map_mul, map_ratCast, map_ratCast, hI', hR']
    simp only [r, Rat.cast_add, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast]
    linear_combination -((q : ℂ) ^ 2) * hsq
  have hy_eq_r : algebraMap (quadInt D₀) (quadField D₀) y = algebraMap ℚ (quadField D₀) r := by
    apply Subtype.ext
    rw [hy_coe, eq_ratCast]
    exact (map_ratCast (quadField D₀).val r).symm
  have hr_pos : 0 < r := by
    have hD₀_pos : (0 : ℚ) < (D₀ : ℚ) := Nat.cast_pos.mpr (by omega)
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by
        intro hq
        apply hz0
        apply Subtype.ext
        rw [hzq, hp, hq]
        simp
      have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
      have : 0 < (D₀ : ℚ) * q ^ 2 := mul_pos hD₀_pos hq2
      dsimp only [r]
      linarith [sq_nonneg p]
    · have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
      have : 0 ≤ (D₀ : ℚ) * q ^ 2 := mul_nonneg hD₀_pos.le (sq_nonneg q)
      dsimp only [r]
      linarith
  have hy_int : IsIntegral ℤ (algebraMap (quadInt D₀) (quadField D₀) y) :=
    IsIntegralClosure.isIntegral_iff.mpr ⟨y, rfl⟩
  rw [hy_eq_r] at hy_int
  have hr_int : IsIntegral ℤ r := by
    obtain ⟨P, hPmonic, hPeval⟩ := hy_int
    refine ⟨P, hPmonic, ?_⟩
    apply (algebraMap ℚ (quadField D₀)).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap ℚ (quadField D₀)).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ (quadField D₀) := RingHom.ext_int _ _
    rw [hcomp]
    exact hPeval
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  have hk_cast : (k : ℚ) = r := by simpa using hk
  have hk_pos : 0 < k := by
    have : (0 : ℚ) < (k : ℚ) := by rw [hk_cast]; exact hr_pos
    exact_mod_cast this
  refine ⟨k.toNat, by omega, ?_⟩
  have hmy : (k.toNat : quadInt D₀) = y := by
    apply IsFractionRing.injective (quadInt D₀) (quadField D₀)
    rw [hy_eq_r, map_natCast, eq_ratCast]
    have htoNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hmk : (k.toNat : ℚ) = r := by
      rw [← Int.cast_natCast (R := ℚ), htoNat, hk_cast]
    rw [← hmk, Rat.cast_natCast]
  rw [hmy]
  exact hyI

theorem ideal_coprime_norm_iff_comaximal (f : ℕ) (hf : 1 ≤ f) :
    (∀ (D : ℕ), IsNegDisc D → ∀ (I : Ideal (quadOrder D)), I ≠ ⊥ →
      (Nat.Coprime (idealNorm D I) f ↔ I + Ideal.span {(f : quadOrder D)} = ⊤)) ∧
    (∀ (D₀ : ℕ), 1 ≤ D₀ → ∀ (I : Ideal (quadInt D₀)), I ≠ ⊥ →
      (Nat.Coprime (maxIdealNorm D₀ I) f ↔ I + Ideal.span {(f : quadInt D₀)} = ⊤)) := by
  refine ⟨?_, ?_⟩
  · intro D hD I hI
    have : Finite (quadOrder D ⧸ I) := ((quadOrder_norm_eq_index D hD).2.2.2 I hI).1
    exact nat_coprime_card_quotient_iff_sup_span_eq_top I f
  · intro D₀ hD₀ I hI
    obtain ⟨m, hm, hmI⟩ := quadInt_exists_pos_natCast_mem D₀ hD₀ I hI
    have : Finite (quadInt D₀ ⧸ I) := finite_quotient_of_natCast_mem I hm hmI
    exact nat_coprime_card_quotient_iff_sup_span_eq_top I f

end Cl3DhN2Lattice
end
