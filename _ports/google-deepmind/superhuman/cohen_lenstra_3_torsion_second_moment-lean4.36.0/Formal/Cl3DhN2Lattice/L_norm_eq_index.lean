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
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def quadOmega (D : ℕ) : ℂ :=
  ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2

private lemma quadOmega_sq (D : ℕ) (hD : IsNegDisc D) :
    quadOmega D ^ 2 = (D : ℂ) * quadOmega D - ((D * (D + 1) / 4 : ℕ) : ℂ) := by
  have hdvd4 : 4 ∣ D * (D + 1) := by
    rcases hD.2 with h0 | h3
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  have hkD : 4 * (D * (D + 1) / 4) = D * (D + 1) := Nat.mul_div_cancel' hdvd4
  have hkC : (4 : ℂ) * ((D * (D + 1) / 4 : ℕ) : ℂ) = (D : ℂ) * ((D : ℂ) + 1) := by
    exact_mod_cast hkD
  have hsqrt : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
  simp only [quadOmega]
  rw [div_pow, add_sq, mul_pow, Complex.I_sq, hsqrt]
  linear_combination (1 / 4 : ℂ) * hkC

private lemma mem_quadOrder_iff_int_omega (D : ℕ) (hD : IsNegDisc D) (z : ℂ) :
    z ∈ quadOrder D ↔ ∃ x y : ℤ, z = (x : ℂ) + (y : ℂ) * quadOmega D := by
  have hω_mem : quadOmega D ∈ quadOrder D :=
    Subring.subset_closure (Set.mem_singleton _)
  constructor
  · intro hz
    let kD : ℕ := D * (D + 1) / 4
    have hω_sq : quadOmega D ^ 2 = (D : ℂ) * quadOmega D - (kD : ℂ) := quadOmega_sq D hD
    let S : Subring ℂ :=
      { carrier := {w : ℂ | ∃ x y : ℤ, w = (x : ℂ) + (y : ℂ) * quadOmega D}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        neg_mem' := by
          rintro _ ⟨x, y, rfl⟩
          exact ⟨-x, -y, by push_cast; ring⟩
        add_mem' := by
          rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
          exact ⟨x₁ + x₂, y₁ + y₂, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
          refine ⟨x₁ * x₂ - y₁ * y₂ * (kD : ℤ), x₁ * y₂ + y₁ * x₂ + y₁ * y₂ * (D : ℤ), ?_⟩
          push_cast
          linear_combination (y₁ : ℂ) * (y₂ : ℂ) * hω_sq }
    have hle : quadOrder D ≤ S := by
      rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
      exact ⟨0, 1, by simp [quadOmega]⟩
    exact hle hz
  · rintro ⟨x, y, rfl⟩
    exact add_mem (intCast_mem _ x) (mul_mem (intCast_mem _ y) hω_mem)

private lemma int_isqrt_unique (D : ℕ) (hD : 0 < D) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
      (a₂ : ℂ) + (b₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have him := congr_arg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    mul_zero, add_zero, zero_add] at him
  have hsqrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne'
  have hb_real : (b₁ : ℝ) = (b₂ : ℝ) := mul_right_cancel₀ hsqrt_ne him
  have hb : b₁ = b₂ := Int.cast_injective hb_real
  subst hb
  have ha_c : (a₁ : ℂ) = (a₂ : ℂ) := add_right_cancel h
  exact ⟨Int.cast_injective ha_c, rfl⟩

private lemma int_omega_unique (D : ℕ) (hD : 0 < D) {x₁ y₁ x₂ y₂ : ℤ}
    (h : (x₁ : ℂ) + (y₁ : ℂ) * quadOmega D = (x₂ : ℂ) + (y₂ : ℂ) * quadOmega D) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h2 : ((2 * x₁ + y₁ * (D : ℤ) : ℤ) : ℂ) + (y₁ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
      ((2 * x₂ + y₂ * (D : ℤ) : ℤ) : ℂ) + (y₂ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
    simp only [quadOmega] at h
    push_cast
    linear_combination 2 * h
  obtain ⟨ha, hb⟩ := int_isqrt_unique D hD h2
  subst hb
  exact ⟨by omega, rfl⟩

private def quadOrderAddHom (D : ℕ) (hD : IsNegDisc D) : ℤ × ℤ →+ quadOrder D where
  toFun v :=
    ⟨(v.1 : ℂ) + (v.2 : ℂ) * quadOmega D,
      (mem_quadOrder_iff_int_omega D hD _).mpr ⟨v.1, v.2, rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' u v := Subtype.ext (by
    change ((u.1 + v.1 : ℤ) : ℂ) + ((u.2 + v.2 : ℤ) : ℂ) * quadOmega D =
      ((u.1 : ℂ) + (u.2 : ℂ) * quadOmega D) + ((v.1 : ℂ) + (v.2 : ℂ) * quadOmega D)
    push_cast
    ring)

private def quadOrderAddEquiv (D : ℕ) (hD : IsNegDisc D) : ℤ × ℤ ≃+ quadOrder D :=
  AddEquiv.ofBijective (quadOrderAddHom D hD)
    ⟨fun u v huv => by
      have hc : (u.1 : ℂ) + (u.2 : ℂ) * quadOmega D = (v.1 : ℂ) + (v.2 : ℂ) * quadOmega D :=
        congr_arg Subtype.val huv
      obtain ⟨h1, h2⟩ := int_omega_unique D hD.1 hc
      exact Prod.ext h1 h2,
     fun w => by
      obtain ⟨x, y, hxy⟩ := (mem_quadOrder_iff_int_omega D hD w.1).mp w.2
      exact ⟨(x, y), Subtype.ext hxy.symm⟩⟩

private lemma quadOrderAddEquiv_coe (D : ℕ) (hD : IsNegDisc D) (v : ℤ × ℤ) :
    (quadOrderAddEquiv D hD v : ℂ) = (v.1 : ℂ) + (v.2 : ℂ) * quadOmega D :=
  rfl

private lemma card_quotient_intProd_linearMap (p q r s : ℤ) (hdet : p * s - q * r ≠ 0) :
    let φ : ℤ × ℤ →+ ℤ × ℤ :=
      { toFun := fun v => (p * v.1 + q * v.2, r * v.1 + s * v.2)
        map_zero' := by simp
        map_add' := fun u v => by ext <;> dsimp <;> ring }
    Finite ((ℤ × ℤ) ⧸ φ.range) ∧ Nat.card ((ℤ × ℤ) ⧸ φ.range) = (p * s - q * r).natAbs := by
  intro φ
  set d : ℕ := Int.gcd p q
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    obtain ⟨hp0, hq0⟩ := Int.gcd_eq_zero_iff.mp hd_eq
    apply hdet
    simp [hp0, hq0]
  have hd_int_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd_pos
  obtain ⟨p', hp'⟩ := (show (d : ℤ) ∣ p from Int.gcd_dvd_left p q)
  obtain ⟨q', hq'⟩ := (show (d : ℤ) ∣ q from Int.gcd_dvd_right p q)
  set u₀ : ℤ := Int.gcdA p q
  set v₀ : ℤ := Int.gcdB p q
  have hbez : (d : ℤ) = p * u₀ + q * v₀ := Int.gcd_eq_gcd_ab p q
  have hbez' : p' * u₀ + q' * v₀ = 1 := by
    have hmul : (d : ℤ) * (p' * u₀ + q' * v₀) = (d : ℤ) * 1 := by
      calc (d : ℤ) * (p' * u₀ + q' * v₀) = p * u₀ + q * v₀ := by rw [hp', hq']; ring
        _ = (d : ℤ) := hbez.symm
        _ = (d : ℤ) * 1 := (mul_one _).symm
    exact mul_left_cancel₀ hd_int_pos.ne' hmul
  set c : ℤ := r * u₀ + s * v₀
  set m : ℤ := p' * s - q' * r
  have hdm : (d : ℤ) * m = p * s - q * r := by
    dsimp [m]
    rw [hp', hq']
    ring
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hdet
    rw [← hdm, hm0, mul_zero]
  set e : ℕ := m.natAbs
  have he_pos : 0 < e := Int.natAbs_pos.mpr hm_ne
  have he_int_pos : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr he_pos
  have hde : d * e = (p * s - q * r).natAbs := by
    rw [← hdm, Int.natAbs_mul, Int.natAbs_natCast]
  set sgn : ℤ := if (e : ℤ) = m then 1 else -1
  have hsgn_m : sgn * m = (e : ℤ) := by
    dsimp [sgn]
    rcases Int.natAbs_eq m with h | h
    · have : (e : ℤ) = m := h.symm
      rw [if_pos this, one_mul, this]
    · by_cases h' : (e : ℤ) = m
      · rw [if_pos h', one_mul, h']
      · rw [if_neg h']; linarith
  have hsgn_e : sgn * (e : ℤ) = m := by
    dsimp [sgn]
    rcases Int.natAbs_eq m with h | h
    · have : (e : ℤ) = m := h.symm
      rw [if_pos this, one_mul, this]
    · by_cases h' : (e : ℤ) = m
      · rw [if_pos h', one_mul, h']
      · rw [if_neg h']; linarith
  have hrange : ∀ w : ℤ × ℤ, w ∈ φ.range ↔
      ∃ t k : ℤ, w.1 = t * (d : ℤ) ∧ w.2 = t * c + k * (e : ℤ) := by
    intro w
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      refine ⟨p' * u + q' * v, (u₀ * (v - (p' * u + q' * v) * v₀) -
        v₀ * (u - (p' * u + q' * v) * u₀)) * sgn, ?_, ?_⟩
      · dsimp [φ]
        rw [hp', hq']
        ring
      · dsimp [φ, c]
        set t : ℤ := p' * u + q' * v
        set u' : ℤ := u - t * u₀
        set v' : ℤ := v - t * v₀
        set k' : ℤ := u₀ * v' - v₀ * u'
        have hpq' : p' * u' + q' * v' = 0 := by
          dsimp [u', v', t]
          linear_combination -(p' * u + q' * v) * hbez'
        have hu' : u' = -q' * k' := by
          dsimp [k']
          linear_combination -u' * hbez' + u₀ * hpq'
        have hv' : v' = p' * k' := by
          dsimp [k']
          linear_combination -v' * hbez' + v₀ * hpq'
        calc r * u + s * v
            = t * (r * u₀ + s * v₀) + (r * u' + s * v') := by dsimp [u', v']; ring
          _ = t * (r * u₀ + s * v₀) + k' * m := by rw [hu', hv']; dsimp [m]; ring
          _ = t * (r * u₀ + s * v₀) + k' * sgn * (e : ℤ) := by
              linear_combination -k' * hsgn_e
    · rintro ⟨t, k, hw1, hw2⟩
      refine ⟨(t * u₀ - q' * (k * sgn), t * v₀ + p' * (k * sgn)), ?_⟩
      ext
      · dsimp [φ]
        rw [hw1]
        linear_combination -t * hbez + (k * sgn) * (-q' * hp' + p' * hq')
      · dsimp [φ]
        rw [hw2]
        dsimp [c]
        linear_combination k * hsgn_m
  let toFun : Fin d × Fin e → (ℤ × ℤ) ⧸ φ.range :=
    fun ab => QuotientAddGroup.mk ((ab.1 : ℤ), (ab.2 : ℤ))
  have hinj : Function.Injective toFun := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    have hmem : (-(a₁ : ℤ) + (a₂ : ℤ), -(b₁ : ℤ) + (b₂ : ℤ)) ∈ φ.range :=
      QuotientAddGroup.eq.mp hab
    obtain ⟨t, k, ht, hk⟩ := (hrange _).mp hmem
    have ha₁ : (0 : ℤ) ≤ (a₁ : ℤ) ∧ (a₁ : ℤ) < (d : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr a₁.2⟩
    have ha₂ : (0 : ℤ) ≤ (a₂ : ℤ) ∧ (a₂ : ℤ) < (d : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr a₂.2⟩
    have ht0 : t = 0 := by nlinarith
    subst ht0
    have ha_eq : a₁ = a₂ := Fin.ext (by omega)
    subst ha_eq
    have hb₁ : (0 : ℤ) ≤ (b₁ : ℤ) ∧ (b₁ : ℤ) < (e : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr b₁.2⟩
    have hb₂ : (0 : ℤ) ≤ (b₂ : ℤ) ∧ (b₂ : ℤ) < (e : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr b₂.2⟩
    have hk0 : k = 0 := by nlinarith
    subst hk0
    have hb_eq : b₁ = b₂ := Fin.ext (by omega)
    subst hb_eq
    rfl
  have hsurj : Function.Surjective toFun := by
    intro q_coset
    refine QuotientAddGroup.induction_on q_coset (fun ⟨x, y⟩ => ?_)
    set t : ℤ := x / (d : ℤ)
    set x₀ : ℤ := x % (d : ℤ)
    have hx₀_nn : 0 ≤ x₀ := Int.emod_nonneg x hd_int_pos.ne'
    have hx₀_lt : x₀ < (d : ℤ) := Int.emod_lt_of_pos x hd_int_pos
    have hx_div : (d : ℤ) * t + x₀ = x := Int.mul_ediv_add_emod x (d : ℤ)
    set y' : ℤ := y - t * c
    set k : ℤ := y' / (e : ℤ)
    set y₀ : ℤ := y' % (e : ℤ)
    have hy₀_nn : 0 ≤ y₀ := Int.emod_nonneg y' he_int_pos.ne'
    have hy₀_lt : y₀ < (e : ℤ) := Int.emod_lt_of_pos y' he_int_pos
    have hy_div : (e : ℤ) * k + y₀ = y' := Int.mul_ediv_add_emod y' (e : ℤ)
    refine ⟨(⟨x₀.toNat, by omega⟩, ⟨y₀.toNat, by omega⟩), ?_⟩
    apply QuotientAddGroup.eq.mpr
    apply (hrange _).mpr
    refine ⟨t, k, ?_, ?_⟩
    · dsimp; linarith [Int.toNat_of_nonneg hx₀_nn]
    · dsimp; linarith [Int.toNat_of_nonneg hy₀_nn]
  let eqv : Fin d × Fin e ≃ (ℤ × ℤ) ⧸ φ.range := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  refine ⟨Finite.of_equiv _ eqv, ?_⟩
  rw [Nat.card_congr eqv.symm, Nat.card_prod, Nat.card_fin, Nat.card_fin, hde]

theorem quadOrder_norm_eq_index (D : ℕ) (hD : IsNegDisc D) :
    ((∀ z : ℂ, z ∈ quadField D ↔
        ∃ x y : ℂ, x ∈ quadOrder D ∧ y ∈ quadOrder D ∧ y ≠ 0 ∧ z = x / y) ∧
      ∃ e : FractionRing (quadOrder D) ≃+* quadField D,
        ∀ x : quadOrder D,
          (e (algebraMap (quadOrder D) (FractionRing (quadOrder D)) x) : ℂ) = (x : ℂ)) ∧
    (∀ ξ : quadOrder D, ξ ≠ 0 →
      0 < idealNorm D (Ideal.span {ξ}) ∧
      (∃ a b : ℤ,
        (ξ : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
        4 * (idealNorm D (Ideal.span {ξ}) : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2) ∧
      ∀ a b : ℤ,
        (ξ : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 →
        4 * (idealNorm D (Ideal.span {ξ}) : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2) ∧
    (∀ m : ℕ, 0 < m → idealNorm D (Ideal.span {(m : quadOrder D)}) = m ^ 2) ∧
    (∀ I : Ideal (quadOrder D), I ≠ ⊥ → Finite (quadOrder D ⧸ I) ∧ 0 < idealNorm D I) := by
  have hω_mem_order : quadOmega D ∈ quadOrder D :=
    Subring.subset_closure (Set.mem_singleton _)
  have hω_mem_field : quadOmega D ∈ quadField D := by
    simp only [quadOmega]
    refine div_mem (add_mem (natCast_mem (quadField D) D) ?_) (natCast_mem (quadField D) 2)
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hsub : ∀ {x : ℂ}, x ∈ quadOrder D → x ∈ quadField D := by
    intro x hx
    have hle : quadOrder D ≤ (quadField D).toSubring := by
      rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
      exact hω_mem_field
    exact hle hx
  have hfrac : ∀ z : ℂ, z ∈ quadField D ↔
      ∃ x y : ℂ, x ∈ quadOrder D ∧ y ∈ quadOrder D ∧ y ≠ 0 ∧ z = x / y := by
    intro z
    constructor
    · intro hz
      obtain ⟨p, q, rfl⟩ := (quadField_ringOfIntegers_eq.1 D hD.1).2.2.1 z |>.mp hz
      let r₁ : ℚ := p - q * (D : ℚ)
      let r₂ : ℚ := 2 * q
      let n : ℕ := r₁.den * r₂.den
      have hn_pos : 0 < n := Nat.mul_pos r₁.pos r₂.pos
      have hr_mul : ∀ r : ℚ, r * (r.den : ℚ) = (r.num : ℚ) := fun r => by
        have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        calc r * (r.den : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by
              rw [Rat.num_div_den]
          _ = (r.num : ℚ) := div_mul_cancel₀ _ hden
      have h1q : r₁ * (n : ℚ) = ((r₁.num * (r₂.den : ℤ) : ℤ) : ℚ) := by
        dsimp [n]
        push_cast
        calc r₁ * ((r₁.den : ℚ) * (r₂.den : ℚ)) = (r₁ * (r₁.den : ℚ)) * (r₂.den : ℚ) := by ring
          _ = (r₁.num : ℚ) * (r₂.den : ℚ) := by rw [hr_mul r₁]
      have h2q : r₂ * (n : ℚ) = ((r₂.num * (r₁.den : ℤ) : ℤ) : ℚ) := by
        dsimp [n]
        push_cast
        calc r₂ * ((r₁.den : ℚ) * (r₂.den : ℚ)) = (r₂ * (r₂.den : ℚ)) * (r₁.den : ℚ) := by ring
          _ = (r₂.num : ℚ) * (r₁.den : ℚ) := by rw [hr_mul r₂]
      have h1c : (r₁ : ℂ) * (n : ℂ) = ((r₁.num * (r₂.den : ℤ) : ℤ) : ℂ) := by
        have := congr_arg (Rat.cast (K := ℂ)) h1q
        simpa using this
      have h2c : (r₂ : ℂ) * (n : ℂ) = ((r₂.num * (r₁.den : ℤ) : ℤ) : ℂ) := by
        have := congr_arg (Rat.cast (K := ℂ)) h2q
        simpa using this
      refine ⟨((r₁.num * (r₂.den : ℤ) : ℤ) : ℂ) +
          ((r₂.num * (r₁.den : ℤ) : ℤ) : ℂ) * quadOmega D,
        (n : ℂ), ?_, natCast_mem _ n, Nat.cast_ne_zero.mpr hn_pos.ne', ?_⟩
      · exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) hω_mem_order)
      · rw [eq_div_iff (Nat.cast_ne_zero.mpr hn_pos.ne')]
        have hrew : (p : ℂ) + (q : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
            (r₁ : ℂ) + (r₂ : ℂ) * quadOmega D := by
          dsimp [r₁, r₂, quadOmega]
          push_cast
          ring
        rw [hrew, add_mul, h1c, mul_right_comm, h2c]
    · rintro ⟨x, y, hx, hy, -, rfl⟩
      exact div_mem (hsub hx) (hsub hy)
  have hpart1_equiv : ∃ e : FractionRing (quadOrder D) ≃+* quadField D,
      ∀ x : quadOrder D,
        (e (algebraMap (quadOrder D) (FractionRing (quadOrder D)) x) : ℂ) = (x : ℂ) := by
    let ι : quadOrder D →+* quadField D :=
      { toFun := fun x => ⟨x.1, hsub x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hunit : ∀ y : nonZeroDivisors (quadOrder D), IsUnit (ι y) := by
      intro y
      refine isUnit_iff_ne_zero.mpr ?_
      intro hy0
      have hy_val : (y : ℂ) = 0 := congr_arg Subtype.val hy0
      exact nonZeroDivisors.ne_zero y.2 (Subtype.ext hy_val)
    let f : FractionRing (quadOrder D) →+* quadField D :=
      IsLocalization.lift (M := nonZeroDivisors (quadOrder D)) hunit
    have hf_surj : Function.Surjective f := by
      intro z
      obtain ⟨x, y, hx, hy, hy0, hxy⟩ := (hfrac z.1).mp z.2
      let x' : quadOrder D := ⟨x, hx⟩
      let y' : quadOrder D := ⟨y, hy⟩
      refine ⟨algebraMap (quadOrder D) (FractionRing (quadOrder D)) x' /
        algebraMap (quadOrder D) (FractionRing (quadOrder D)) y', ?_⟩
      rw [map_div₀, IsLocalization.lift_eq, IsLocalization.lift_eq]
      exact Subtype.ext hxy.symm
    refine ⟨RingEquiv.ofBijective f ⟨f.injective, hf_surj⟩, fun x => ?_⟩
    change (f (algebraMap (quadOrder D) (FractionRing (quadOrder D)) x) : ℂ) = (x : ℂ)
    rw [IsLocalization.lift_eq]
    rfl
  have hprincipal : ∀ ξ : quadOrder D, ξ ≠ 0 →
      Finite (quadOrder D ⧸ Ideal.span {ξ}) ∧
      0 < idealNorm D (Ideal.span {ξ}) ∧
      (∃ a b : ℤ,
        (ξ : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
        4 * (idealNorm D (Ideal.span {ξ}) : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2) ∧
      ∀ a b : ℤ,
        (ξ : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 →
        4 * (idealNorm D (Ideal.span {ξ}) : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2 := by
    intro ξ hξ
    obtain ⟨x, y, hxy⟩ := (mem_quadOrder_iff_int_omega D hD ξ.1).mp ξ.2
    let kD : ℕ := D * (D + 1) / 4
    have hdvd4 : 4 ∣ D * (D + 1) := by
      rcases hD.2 with h0 | h3
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    have hkD : 4 * (kD : ℤ) = (D : ℤ) * ((D : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd4
    have hω_sq : quadOmega D ^ 2 = (D : ℂ) * quadOmega D - (kD : ℂ) := quadOmega_sq D hD
    let p : ℤ := x
    let q : ℤ := -y * (kD : ℤ)
    let r : ℤ := y
    let s : ℤ := x + y * (D : ℤ)
    let a₀ : ℤ := 2 * x + y * (D : ℤ)
    let b₀ : ℤ := y
    have h4det : 4 * (p * s - q * r) = a₀ ^ 2 + (D : ℤ) * b₀ ^ 2 := by
      dsimp [p, q, r, s, a₀, b₀]
      linear_combination y ^ 2 * hkD
    have hdet_pos : 0 < p * s - q * r := by
      have hD_pos : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD.1
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          intro hx0
          apply hξ
          apply Subtype.ext
          simp [hxy, hx0, hy]
        have ha₀ : a₀ ≠ 0 := by
          dsimp [a₀]
          rw [hy]
          omega
        have : 0 < a₀ ^ 2 := sq_pos_of_ne_zero ha₀
        nlinarith [sq_nonneg b₀]
      · have : 0 < b₀ ^ 2 := sq_pos_of_ne_zero hy
        nlinarith [sq_nonneg a₀]
    let φ : ℤ × ℤ →+ ℤ × ℤ :=
      { toFun := fun v => (p * v.1 + q * v.2, r * v.1 + s * v.2)
        map_zero' := by simp
        map_add' := fun u v => by ext <;> dsimp <;> ring }
    obtain ⟨hfin_φ, hcard_φ⟩ := card_quotient_intProd_linearMap p q r s hdet_pos.ne'
    let eOrder := quadOrderAddEquiv D hD
    have hφ_eq : ∀ v : ℤ × ℤ, eOrder (φ v) = ξ * eOrder v := by
      intro v
      apply Subtype.ext
      rw [Subring.coe_mul, quadOrderAddEquiv_coe, quadOrderAddEquiv_coe, hxy]
      dsimp [φ, p, q, r, s]
      push_cast
      linear_combination -(y : ℂ) * (v.2 : ℂ) * hω_sq
    have hmap : φ.range.map eOrder.toAddMonoidHom = (Ideal.span {ξ}).toAddSubgroup := by
      ext w
      simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.mem_range,
        Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨eOrder v, hφ_eq v⟩
      · rintro ⟨z, rfl⟩
        refine ⟨φ (eOrder.symm z), ⟨eOrder.symm z, rfl⟩, ?_⟩
        rw [hφ_eq, AddEquiv.apply_symm_apply]
    let eQuot : ((ℤ × ℤ) ⧸ φ.range) ≃+ (quadOrder D ⧸ Ideal.span {ξ}) :=
      QuotientAddGroup.congr φ.range (Ideal.span {ξ}).toAddSubgroup eOrder hmap
    have hfin_q : Finite (quadOrder D ⧸ Ideal.span {ξ}) :=
      Finite.of_equiv _ eQuot.toEquiv
    have hnorm_eq : idealNorm D (Ideal.span {ξ}) = (p * s - q * r).natAbs := by
      unfold idealNorm
      rw [Nat.card_congr eQuot.symm.toEquiv]
      exact hcard_φ
    have hnorm_pos : 0 < idealNorm D (Ideal.span {ξ}) := by
      rw [hnorm_eq]
      exact Int.natAbs_pos.mpr hdet_pos.ne'
    have hnorm_int : (idealNorm D (Ideal.span {ξ}) : ℤ) = p * s - q * r := by
      rw [hnorm_eq, Int.natAbs_of_nonneg hdet_pos.le]
    have hξ_ab : (ξ : ℂ) = ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      rw [hxy]
      dsimp [a₀, b₀, quadOmega]
      push_cast
      ring
    have h4norm : 4 * (idealNorm D (Ideal.span {ξ}) : ℤ) = a₀ ^ 2 + (D : ℤ) * b₀ ^ 2 := by
      rw [hnorm_int, h4det]
    refine ⟨hfin_q, hnorm_pos, ⟨a₀, b₀, hξ_ab, h4norm⟩, fun a b hab => ?_⟩
    have heq2 : (a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
        (a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := by
      linear_combination 2 * (hξ_ab.symm.trans hab).symm
    obtain ⟨ha, hb⟩ := int_isqrt_unique D hD.1 heq2
    rw [ha, hb, h4norm]
  refine ⟨⟨hfrac, hpart1_equiv⟩,
    fun ξ hξ => (hprincipal ξ hξ).2, ?_, ?_⟩
  · intro m hm
    have hm_ne : (m : quadOrder D) ≠ 0 := by
      intro h0
      have hc : (m : ℂ) = 0 := congr_arg Subtype.val h0
      exact hm.ne' (Nat.cast_eq_zero.mp hc)
    have hm_repr : ((m : quadOrder D) : ℂ) =
        (((2 * (m : ℤ) : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
      change (m : ℂ) = _
      push_cast
      ring
    have h4m := (hprincipal (m : quadOrder D) hm_ne).2.2.2 (2 * (m : ℤ)) 0 hm_repr
    have hmint : (idealNorm D (Ideal.span {(m : quadOrder D)}) : ℤ) = (m : ℤ) ^ 2 := by
      linarith
    exact_mod_cast hmint
  · intro I hI
    obtain ⟨ξ, hξI, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hle : Ideal.span {ξ} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hξI)
    have : Finite (quadOrder D ⧸ Ideal.span {ξ}) := (hprincipal ξ hξ0).1
    have hfinI : Finite (quadOrder D ⧸ I) :=
      Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
    exact ⟨hfinI, Nat.card_pos⟩

end Cl3DhN2Lattice
end
