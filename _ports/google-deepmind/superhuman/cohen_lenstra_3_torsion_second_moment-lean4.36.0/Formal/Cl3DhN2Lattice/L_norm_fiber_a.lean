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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_padic_hensel_sq
import Formal.Cl3DhN2Lattice.L_norm_fiber_general

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma inert_mem_localFundDisc (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) : D ∈ localFundDisc p := by
  unfold IsLocalQuadInert at hD
  unfold localFundDisc
  split_ifs at hD ⊢ with hp2
  · obtain ⟨k, hk⟩ := hD
    exact Or.inl ⟨2 * k, by rw [hk]; ring⟩
  · intro h
    apply hD
    refine ⟨0, ?_⟩
    rw [sq, zero_mul, zero_add]
    exact dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) h

private lemma padicInt_exists_pow_mul_unit (p : ℕ) [Fact p.Prime]
    {z : PadicInt p} (hz : z ≠ 0) :
    ∃ (n : ℕ) (u : (PadicInt p)ˣ), z = (p : PadicInt p) ^ n * (u : PadicInt p) := by
  refine ⟨z.valuation, PadicInt.unitCoeff hz, ?_⟩
  rw [mul_comm]
  exact PadicInt.unitCoeff_spec hz

private lemma padicInt_not_isUnit_iff_p_dvd (p : ℕ) [Fact p.Prime] (z : PadicInt p) :
    ¬ IsUnit z ↔ (p : PadicInt p) ∣ z := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hnu
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    · obtain ⟨n, u, rfl⟩ := padicInt_exists_pow_mul_unit p hz
      cases n with
      | zero =>
        simp only [pow_zero, one_mul] at hnu
        exact absurd u.isUnit hnu
      | succ m =>
        refine ⟨(p : PadicInt p) ^ m * (u : PadicInt p), ?_⟩
        rw [pow_succ']
        ring
  · rintro ⟨w, rfl⟩ hu
    have hp_unit : IsUnit (p : PadicInt p) := isUnit_of_mul_isUnit_left hu
    have hnorm : ‖(p : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp hp_unit
    rw [PadicInt.norm_p] at hnorm
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
    exact hlt.ne hnorm

private lemma inert_coeffs_two (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (hp2 : p = 2) :
    ∃ k : PadicInt p, D = 3 + 8 * k ∧
      localOmega p D = ⟨1 / 2, 1 / 2⟩ ∧
      localOrderTraceCoeff p D = 1 ∧
      localOrderNormCoeff p D = 2 * k + 1 := by
  have hD' : ∃ k : PadicInt p, D = 3 + 8 * k := by
    simpa [IsLocalQuadInert, hp2] using hD
  obtain ⟨k, hk⟩ := hD'
  have h34 : ∃ m : PadicInt p, D = 3 + 4 * m := ⟨2 * k, by rw [hk]; ring⟩
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · simp [localOmega, hp2, h34]
  · simp [localOrderTraceCoeff, hp2, h34]
  · simp only [localOrderNormCoeff, hp2, ↓reduceIte, h34, ↓reduceDIte]
    have hspec := Classical.choose_spec h34
    have h4eq : (4 : PadicInt p) * Classical.choose h34 = (4 : PadicInt p) * (2 * k) := by
      have : (3 : PadicInt p) + 4 * Classical.choose h34 = 3 + 4 * (2 * k) := by
        rw [← hspec, hk]; ring
      exact add_left_cancel this
    have h4ne : (4 : PadicInt p) ≠ 0 := by norm_num
    rw [mul_left_cancel₀ h4ne h4eq]

private lemma zmod2_quad_eq_zero (a b : ZMod 2) (h : a ^ 2 + a * b + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have htwo : (1 : ZMod 2) + 1 = 0 := rfl
  have hor : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    rintro ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  rcases hor a with rfl | rfl <;> rcases hor b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at h
  · simp at h
  · simp [htwo] at h

private lemma inert_dvd_of_dvd_norm_form (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (x y : PadicInt p)
    (h : (p : PadicInt p) ∣
      x ^ 2 + localOrderTraceCoeff p D * x * y + localOrderNormCoeff p D * y ^ 2) :
    (p : PadicInt p) ∣ x ∧ (p : PadicInt p) ∣ y := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨k, _, _, hτ, hν⟩ := inert_coeffs_two 2 D hD rfl
    rw [hτ, hν] at h
    obtain ⟨q, hq⟩ := h
    have hmod : PadicInt.toZMod x ^ 2 + PadicInt.toZMod x * PadicInt.toZMod y +
        PadicInt.toZMod y ^ 2 = 0 := by
      have h0 := congrArg PadicInt.toZMod hq
      have h2 : PadicInt.toZMod (2 : PadicInt 2) = 0 := by
        change PadicInt.toZMod ((2 : ℕ) : PadicInt 2) = 0
        rw [map_natCast]
        rfl
      simp only [map_add, map_mul, map_pow, map_one, Nat.cast_ofNat, h2, zero_mul,
        zero_add, one_mul] at h0
      exact h0
    have hxy : PadicInt.toZMod x = 0 ∧ PadicInt.toZMod y = 0 :=
      zmod2_quad_eq_zero _ _ hmod
    have hto : ∀ z : PadicInt 2, PadicInt.toZMod z = 0 → (2 : PadicInt 2) ∣ z := by
      intro z hz
      rw [show (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) by norm_num,
        ← padicInt_not_isUnit_iff_p_dvd]
      intro hu
      have hu' : IsUnit (PadicInt.toZMod z) := hu.map PadicInt.toZMod
      rw [hz] at hu'
      exact not_isUnit_zero hu'
    exact ⟨by simpa using hto x hxy.1, by simpa using hto y hxy.2⟩
  · have hτ : localOrderTraceCoeff p D = 0 := by simp [localOrderTraceCoeff, hp2]
    have hν : localOrderNormCoeff p D = D := by simp [localOrderNormCoeff, hp2]
    rw [hτ, hν, zero_mul, zero_mul, add_zero] at h
    have hD' : ¬ ∃ w : PadicInt p, (p : PadicInt p) ∣ w ^ 2 + D := by
      simpa [IsLocalQuadInert, hp2] using hD
    have hy : (p : PadicInt p) ∣ y := by
      by_contra hny
      have hyu : IsUnit y := by
        rwa [← padicInt_not_isUnit_iff_p_dvd, not_not] at hny
      obtain ⟨u, rfl⟩ := hyu
      apply hD'
      refine ⟨x * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p), ?_⟩
      obtain ⟨q, hq⟩ := h
      refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * q, ?_⟩
      have huinv : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (u : PadicInt p) = 1 := by
        exact_mod_cast u.inv_mul
      calc (x * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)) ^ 2 + D
          = ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * (x ^ 2 + D * (u : PadicInt p) ^ 2) := by
            have h1 : (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (u : PadicInt p)) ^ 2 = 1 := by
              rw [huinv, one_pow]
            linear_combination -D * h1
        _ = ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * ((p : PadicInt p) * q) := by rw [hq]
        _ = (p : PadicInt p) * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * q) := by ring
    have hx : (p : PadicInt p) ∣ x := by
      have hdy : (p : PadicInt p) ∣ D * y ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hy (by norm_num : 2 ≠ 0)) D
      have hx2 : (p : PadicInt p) ∣ x ^ 2 := (dvd_add_left hdy).mp h
      by_contra hnx
      have hxu : IsUnit x := by
        rwa [← padicInt_not_isUnit_iff_p_dvd, not_not] at hnx
      exact (padicInt_not_isUnit_iff_p_dvd p (x ^ 2)).mpr hx2 (hxu.pow 2)
    exact ⟨hx, hy⟩

private lemma localMaxOrder_norm_eq (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) :
    z.re ^ 2 + localOrderTraceCoeff p D * z.re * z.im +
      localOrderNormCoeff p D * z.im ^ 2 = QuadraticAlgebra.norm z := by
  simp [QuadraticAlgebra.norm]
  ring

private lemma coe_quadraticAlgebra_norm (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (z : localMaxOrder p D) :
    ((QuadraticAlgebra.norm z : PadicInt p) : Padic p) =
      localQuadNorm (localOrderToAlg p D z) := by
  have hnorm_eq := (localOrder_mem_iff p D hD).1.2.2.2.2.2.1 z.re z.im
  have hz : (⟨z.re, z.im⟩ : localMaxOrder p D) = z := by ext <;> rfl
  rw [hz] at hnorm_eq
  rw [hnorm_eq, localMaxOrder_norm_eq]

private lemma localMaxOrder_isUnit_iff_norm (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) :
    IsUnit z ↔ IsUnit (QuadraticAlgebra.norm z) := by
  constructor
  · exact IsUnit.map QuadraticAlgebra.norm
  · rintro ⟨u, hu⟩
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) *
        (z.re + localOrderTraceCoeff p D * z.im),
      -(((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * z.im)⟩, ?_⟩
    have hnorm : z.re ^ 2 + localOrderTraceCoeff p D * z.re * z.im +
        localOrderNormCoeff p D * z.im ^ 2 = (u : PadicInt p) := by
      rw [hu, localMaxOrder_norm_eq]
    have huinv : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (u : PadicInt p) = 1 := by
      exact_mod_cast u.inv_mul
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have hre_eq : z.re * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) *
            (z.re + localOrderTraceCoeff p D * z.im)) +
            -(localOrderNormCoeff p D) * z.im *
              -(((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * z.im) = (1 : PadicInt p) := by
        calc z.re * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) *
              (z.re + localOrderTraceCoeff p D * z.im)) +
              -(localOrderNormCoeff p D) * z.im *
                -(((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * z.im)
            = ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) *
                (z.re ^ 2 + localOrderTraceCoeff p D * z.re * z.im +
                  localOrderNormCoeff p D * z.im ^ 2) := by ring
          _ = ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (u : PadicInt p) := by rw [hnorm]
          _ = 1 := huinv
      simpa using congrArg (fun x : PadicInt p => (x : Padic p)) hre_eq
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring

private lemma algMap_re (p : ℕ) [Fact p.Prime] (D : PadicInt p) (a : Padic p) :
    (algebraMap (Padic p) (localQuadAlg p D) a).re = a := by
  simp

private lemma algMap_im (p : ℕ) [Fact p.Prime] (D : PadicInt p) (a : Padic p) :
    (algebraMap (Padic p) (localQuadAlg p D) a).im = 0 := by
  simp

private def fromBasis (p : ℕ) [Fact p.Prime] (D : PadicInt p) (a b : Padic p) :
    localQuadAlg p D :=
  algebraMap (Padic p) (localQuadAlg p D) a +
    algebraMap (Padic p) (localQuadAlg p D) b * localOmega p D

private lemma fromBasis_surj (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (ξ : localQuadAlg p D) :
    ∃ a b : Padic p, fromBasis p D a b = ξ := by
  by_cases hp2 : p = 2
  · obtain ⟨_, _, hω, _, _⟩ := inert_coeffs_two p D hD hp2
    refine ⟨ξ.re - ξ.im, 2 * ξ.im, ?_⟩
    ext <;> simp [fromBasis, hω] <;> ring
  · have hω : localOmega p D = ⟨0, 1⟩ := by simp [localOmega, hp2]
    refine ⟨ξ.re, ξ.im, ?_⟩
    ext <;> simp [fromBasis, hω]

private lemma fromBasis_inj (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) {a₁ b₁ a₂ b₂ : Padic p}
    (h : fromBasis p D a₁ b₁ = fromBasis p D a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  by_cases hp2 : p = 2
  · obtain ⟨_, _, hω, _, _⟩ := inert_coeffs_two p D hD hp2
    simp only [fromBasis, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, algMap_re, algMap_im,
      zero_mul, mul_zero, add_zero, zero_add] at hre him
    have hb : b₁ = b₂ := by
      have h2 := congrArg (· * (2 : Padic p)) him
      simpa [mul_assoc] using h2
    subst hb
    exact ⟨add_right_cancel hre, rfl⟩
  · have hω : localOmega p D = ⟨0, 1⟩ := by simp [localOmega, hp2]
    simp only [fromBasis, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, algMap_re, algMap_im,
      mul_zero, mul_one, add_zero, zero_add] at hre him
    exact ⟨hre, him⟩

private lemma fromBasis_mem_localMaxOrderSet_iff (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (a b : Padic p) :
    fromBasis p D a b ∈ localMaxOrderSet p D ↔ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz⟩
    have heq : fromBasis p D (z.re : Padic p) (z.im : Padic p) = fromBasis p D a b := hz
    obtain ⟨rfl, rfl⟩ := fromBasis_inj p D hD heq
    exact ⟨PadicInt.norm_le_one z.re, PadicInt.norm_le_one z.im⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩

private lemma localQuadNorm_fromBasis (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (a b : Padic p) :
    localQuadNorm (fromBasis p D a b) =
      a ^ 2 + (localOrderTraceCoeff p D : Padic p) * a * b +
        (localOrderNormCoeff p D : Padic p) * b ^ 2 := by
  by_cases hp2 : p = 2
  · obtain ⟨k, hk, hω, hτ, hν⟩ := inert_coeffs_two p D hD hp2
    have hDcoe : (D : Padic p) = 3 + 8 * (k : Padic p) := by
      have hk' : D = (1 + 1 + 1) + (1 + 1) * (1 + 1) * (1 + 1) * k := by rw [hk]; ring
      rw [hk']; push_cast; ring
    have hνcoe : (localOrderNormCoeff p D : Padic p) = 2 * (k : Padic p) + 1 := by
      have hν' : localOrderNormCoeff p D = (1 + 1) * k + 1 := by rw [hν]; ring
      rw [hν']; push_cast; ring
    have hτcoe : (localOrderTraceCoeff p D : Padic p) = 1 := by
      rw [hτ]; exact PadicInt.coe_one
    simp [localQuadNorm, fromBasis, hω, hDcoe, hτcoe, hνcoe]
    ring
  · have hω : localOmega p D = ⟨0, 1⟩ := by simp [localOmega, hp2]
    have hτ : localOrderTraceCoeff p D = 0 := by simp [localOrderTraceCoeff, hp2]
    have hν : localOrderNormCoeff p D = D := by simp [localOrderNormCoeff, hp2]
    simp [localQuadNorm, fromBasis, hω, hτ, hν]

private lemma norm_localQuadNorm_fromBasis (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (a b : Padic p) :
    ‖localQuadNorm (fromBasis p D a b)‖ = max ‖a‖ ‖b‖ ^ 2 := by
  rw [localQuadNorm_fromBasis p D hD]
  have hp_not_dvd_one : ¬ ((p : PadicInt p) ∣ (1 : PadicInt p)) := by
    rw [← padicInt_not_isUnit_iff_p_dvd, not_not]
    exact isUnit_one
  rcases le_total ‖b‖ ‖a‖ with hba | hab
  · rw [max_eq_left hba]
    by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha, norm_zero] at hba
        exact norm_le_zero_iff.mp hba
      simp [ha, hb]
    · have hyl : ‖b / a‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr ha)).mpr hba
      let y₀ : PadicInt p := ⟨b / a, hyl⟩
      have hfactor : a ^ 2 + (localOrderTraceCoeff p D : Padic p) * a * b +
          (localOrderNormCoeff p D : Padic p) * b ^ 2 =
          a ^ 2 * ((1 ^ 2 + localOrderTraceCoeff p D * 1 * y₀ +
            localOrderNormCoeff p D * y₀ ^ 2 : PadicInt p) : Padic p) := by
        push_cast
        have hy : (y₀ : Padic p) = b / a := rfl
        rw [hy]
        field_simp [ha]
      rw [hfactor, norm_mul, norm_pow]
      have hunit : IsUnit (1 ^ 2 + localOrderTraceCoeff p D * 1 * y₀ +
          localOrderNormCoeff p D * y₀ ^ 2) := by
        rw [← not_not (a := IsUnit _), padicInt_not_isUnit_iff_p_dvd]
        intro hdvd
        exact hp_not_dvd_one (inert_dvd_of_dvd_norm_form p D hD 1 y₀ hdvd).1
      have hn1 : ‖((1 ^ 2 + localOrderTraceCoeff p D * 1 * y₀ +
          localOrderNormCoeff p D * y₀ ^ 2 : PadicInt p) : Padic p)‖ = 1 :=
        PadicInt.isUnit_iff.mp hunit
      rw [hn1, mul_one]
  · rw [max_eq_right hab]
    by_cases hb : b = 0
    · have ha : a = 0 := by
        rw [hb, norm_zero] at hab
        exact norm_le_zero_iff.mp hab
      simp [ha, hb]
    · have hxl : ‖a / b‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hb)).mpr hab
      let x₀ : PadicInt p := ⟨a / b, hxl⟩
      have hfactor : a ^ 2 + (localOrderTraceCoeff p D : Padic p) * a * b +
          (localOrderNormCoeff p D : Padic p) * b ^ 2 =
          b ^ 2 * ((x₀ ^ 2 + localOrderTraceCoeff p D * x₀ * 1 +
            localOrderNormCoeff p D * 1 ^ 2 : PadicInt p) : Padic p) := by
        push_cast
        have hx : (x₀ : Padic p) = a / b := rfl
        rw [hx]
        field_simp [hb]
      rw [hfactor, norm_mul, norm_pow]
      have hunit : IsUnit (x₀ ^ 2 + localOrderTraceCoeff p D * x₀ * 1 +
          localOrderNormCoeff p D * 1 ^ 2) := by
        rw [← not_not (a := IsUnit _), padicInt_not_isUnit_iff_p_dvd]
        intro hdvd
        exact hp_not_dvd_one (inert_dvd_of_dvd_norm_form p D hD x₀ 1 hdvd).2
      have hn1 : ‖((x₀ ^ 2 + localOrderTraceCoeff p D * x₀ * 1 +
          localOrderNormCoeff p D * 1 ^ 2 : PadicInt p) : Padic p)‖ = 1 :=
        PadicInt.isUnit_iff.mp hunit
      rw [hn1, mul_one]

private lemma algebraMap_mul_fromBasis (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (c a b : Padic p) :
    algebraMap (Padic p) (localQuadAlg p D) c * fromBasis p D a b =
      fromBasis p D (c * a) (c * b) := by
  simp only [fromBasis, mul_add, ← mul_assoc, ← map_mul]

private lemma localQuadNorm_p_pow_mul (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (j : ℕ) (z : localQuadAlg p D) :
    localQuadNorm ((p : localQuadAlg p D) ^ j * z) =
      (p : Padic p) ^ (2 * j) * localQuadNorm z := by
  have hpj : (p : localQuadAlg p D) ^ j =
      algebraMap (Padic p) (localQuadAlg p D) ((p : Padic p) ^ j) := by
    rw [map_pow, map_natCast]
  rw [hpj, localQuadNorm, localQuadNorm]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, algMap_re, algMap_im,
    zero_mul, mul_zero, add_zero]
  have hpow : ((p : Padic p) ^ j) ^ 2 = (p : Padic p) ^ (2 * j) := by
    rw [← pow_mul, mul_comm]
  linear_combination (z.re ^ 2 + (D : Padic p) * z.im ^ 2) * hpow

private lemma mem_shell_iff_norm (p : ℕ) [Fact p.Prime] (j : ℕ) (x : Padic p) :
    (∃ u : (PadicInt p)ˣ,
      x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)) ↔
      ‖x‖ = ((p : ℝ) ^ (2 * j))⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ‖((u : PadicInt p) : Padic p)‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, hu, mul_one]
  · intro hx
    have hwn : ‖x / (p : Padic p) ^ (2 * j)‖ = 1 := by
      rw [norm_div, hx, norm_pow, Padic.norm_p, inv_pow]
      exact div_self (inv_ne_zero (pow_ne_zero _ hp_pos.ne'))
    let w : PadicInt p := ⟨x / (p : Padic p) ^ (2 * j), hwn.le⟩
    have hwu : IsUnit w := PadicInt.isUnit_iff.mpr hwn
    obtain ⟨u, hu⟩ := hwu
    refine ⟨u, ?_⟩
    rw [hu]
    change x = (p : Padic p) ^ (2 * j) * (x / (p : Padic p) ^ (2 * j))
    exact (mul_div_cancel₀ x (pow_ne_zero _ hp0)).symm

private lemma padic_valuation_p_pow_mul_unit (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (PadicInt p)ˣ) :
    Padic.valuation ((p : Padic p) ^ n * ((u : PadicInt p) : Padic p)) = (n : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu0 : ((u : PadicInt p) : Padic p) ≠ 0 := fun h => u.ne_zero (PadicInt.ext h)
  have hne : (p : Padic p) ^ n * ((u : PadicInt p) : Padic p) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hp0) hu0
  have hnorm : ‖(p : Padic p) ^ n * ((u : PadicInt p) : Padic p)‖ =
      (p : ℝ) ^ (-(n : ℤ)) := by
    have hun : ‖((u : PadicInt p) : Padic p)‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
    rw [norm_mul, norm_pow, Padic.norm_p, hun, mul_one, inv_pow, zpow_neg, zpow_natCast]
  rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm
  have hinv := (zpow_right_strictMono₀ (Nat.one_lt_cast.mpr hp.one_lt)).injective hnorm
  omega

private lemma inert_unit_norm_surj (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (u : (PadicInt p)ˣ) :
    ∃ α : (localMaxOrder p D)ˣ,
      localQuadNorm (localOrderToAlg p D α.val) = (u.val : Padic p) := by
  have hD_fund : D ∈ localFundDisc p := inert_mem_localFundDisc p D hD
  have hrange := (padicInt_one_add_pow_three_isSquare p).2.2.2 D hD_fund hD
  have hmem : (u.val : Padic p) ∈
      Set.range (fun α : (localMaxOrder p D)ˣ =>
        localQuadNorm (localOrderToAlg p D α.val)) := by
    rw [hrange]
    exact ⟨u, rfl⟩
  exact hmem

private lemma normFiberMeas_inert_1a (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) :
    localMaxOrderSet p D = {ξ : localQuadAlg p D | ‖localQuadNorm ξ‖ ≤ 1} := by
  ext ξ
  obtain ⟨a, b, rfl⟩ := fromBasis_surj p D hD ξ
  simp only [Set.mem_ofPred_eq, fromBasis_mem_localMaxOrderSet_iff p D hD,
    norm_localQuadNorm_fromBasis p D hD, ← max_le_iff]
  have hm : 0 ≤ max ‖a‖ ‖b‖ := le_max_of_le_left (norm_nonneg a)
  constructor <;> intro h <;> nlinarith

private lemma normFiberMeas_inert_1b (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) :
    (fun ξ : localQuadAlg p D => (p : localQuadAlg p D) * ξ) '' localMaxOrderSet p D =
      {ξ ∈ localMaxOrderSet p D | ‖localQuadNorm ξ‖ ≤ ((p : ℝ) ^ 2)⁻¹} := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1a := normFiberMeas_inert_1a p D hD
  have hcast : (p : localQuadAlg p D) =
      algebraMap (Padic p) (localQuadAlg p D) (p : Padic p) := (map_natCast _ p).symm
  ext ξ
  obtain ⟨a, b, rfl⟩ := fromBasis_surj p D hD ξ
  constructor
  · rintro ⟨η, hη, hmul⟩
    obtain ⟨c, d, rfl⟩ := fromBasis_surj p D hD η
    rw [fromBasis_mem_localMaxOrderSet_iff p D hD] at hη
    dsimp only at hmul
    rw [hcast, algebraMap_mul_fromBasis] at hmul
    obtain ⟨rfl, rfl⟩ := fromBasis_inj p D hD hmul
    have ha' : ‖(p : Padic p) * c‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_mul, Padic.norm_p]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) hη.1
    have hb' : ‖(p : Padic p) * d‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_mul, Padic.norm_p]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) hη.2
    have hmax : max ‖(p : Padic p) * c‖ ‖(p : Padic p) * d‖ ≤ (p : ℝ)⁻¹ :=
      max_le ha' hb'
    have hnorm : ‖localQuadNorm (fromBasis p D ((p : Padic p) * c) ((p : Padic p) * d))‖ ≤
        ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_localQuadNorm_fromBasis p D hD, ← inv_pow]
      have hm0 : 0 ≤ max ‖(p : Padic p) * c‖ ‖(p : Padic p) * d‖ :=
        le_max_of_le_left (norm_nonneg _)
      nlinarith
    have hle1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    refine ⟨?_, hnorm⟩
    rw [h1a]
    exact hnorm.trans hle1
  · rintro ⟨_, hnorm⟩
    rw [norm_localQuadNorm_fromBasis p D hD, ← inv_pow] at hnorm
    have hm0 : 0 ≤ max ‖a‖ ‖b‖ := le_max_of_le_left (norm_nonneg a)
    have hinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have hmax : max ‖a‖ ‖b‖ ≤ (p : ℝ)⁻¹ := by nlinarith
    have ha' : ‖a / (p : Padic p)‖ ≤ 1 := by
      rw [norm_div, Padic.norm_p]
      exact (div_le_one (inv_pos.mpr hp_pos)).mpr (le_trans (le_max_left _ _) hmax)
    have hb' : ‖b / (p : Padic p)‖ ≤ 1 := by
      rw [norm_div, Padic.norm_p]
      exact (div_le_one (inv_pos.mpr hp_pos)).mpr (le_trans (le_max_right _ _) hmax)
    refine ⟨fromBasis p D (a / (p : Padic p)) (b / (p : Padic p)),
      (fromBasis_mem_localMaxOrderSet_iff p D hD _ _).mpr ⟨ha', hb'⟩, ?_⟩
    dsimp only
    rw [hcast, algebraMap_mul_fromBasis, mul_div_cancel₀ _ hp0, mul_div_cancel₀ _ hp0]

private lemma normFiberMeas_inert_1c_union (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) :
    (localQuadNorm (p := p) (D := D)) '' (localMaxOrderSet p D \ {0}) =
      (⋃ j : ℕ, {x : Padic p | ∃ u : (PadicInt p)ˣ,
        x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)}) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  ext x
  constructor
  · rintro ⟨ξ, ⟨⟨z, rfl⟩, hne⟩, rfl⟩
    have hne_pair : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      change fromBasis p D (z.re : Padic p) (z.im : Padic p) = 0
      rw [h.1, h.2]
      simp [fromBasis]
    have hmax_exists : ∃ c : PadicInt p, c ≠ 0 ∧
        max ‖(z.re : Padic p)‖ ‖(z.im : Padic p)‖ = ‖(c : Padic p)‖ := by
      rcases le_total ‖(z.im : Padic p)‖ ‖(z.re : Padic p)‖ with hle | hle
      · refine ⟨z.re, ?_, max_eq_left hle⟩
        intro h0
        rw [h0, PadicInt.coe_zero, norm_zero] at hle
        have him0 : z.im = 0 := PadicInt.ext (norm_le_zero_iff.mp hle)
        rcases hne_pair with h1 | h2
        · exact h1 h0
        · exact h2 him0
      · refine ⟨z.im, ?_, max_eq_right hle⟩
        intro h0
        rw [h0, PadicInt.coe_zero, norm_zero] at hle
        have hre0 : z.re = 0 := PadicInt.ext (norm_le_zero_iff.mp hle)
        rcases hne_pair with h1 | h2
        · exact h1 hre0
        · exact h2 h0
    obtain ⟨c, hc0, hcmax⟩ := hmax_exists
    obtain ⟨j, u, hcu⟩ := padicInt_exists_pow_mul_unit p hc0
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    change ∃ u' : (PadicInt p)ˣ,
      localQuadNorm (localOrderToAlg p D z) =
        (p : Padic p) ^ (2 * j) * ((u' : PadicInt p) : Padic p)
    rw [mem_shell_iff_norm]
    change ‖localQuadNorm (fromBasis p D (z.re : Padic p) (z.im : Padic p))‖ =
      ((p : ℝ) ^ (2 * j))⁻¹
    rw [norm_localQuadNorm_fromBasis p D hD, hcmax, hcu]
    have hu : ‖((u : PadicInt p) : Padic p)‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
    push_cast
    rw [norm_mul, norm_pow, Padic.norm_p, hu, mul_one, ← pow_mul, mul_comm j 2, inv_pow]
  · intro hx
    obtain ⟨j, u, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨α, hα⟩ := inert_unit_norm_surj p D hD u
    let ξ : localQuadAlg p D :=
      (p : localQuadAlg p D) ^ j * localOrderToAlg p D α.val
    have hξ_mem : ξ ∈ localMaxOrderSet p D := by
      refine ⟨⟨(p : PadicInt p) ^ j * α.val.re, (p : PadicInt p) ^ j * α.val.im⟩, ?_⟩
      change fromBasis p D (((p : PadicInt p) ^ j * α.val.re : PadicInt p) : Padic p)
          (((p : PadicInt p) ^ j * α.val.im : PadicInt p) : Padic p) =
        (p : localQuadAlg p D) ^ j * fromBasis p D (α.val.re : Padic p) (α.val.im : Padic p)
      have hpj : (p : localQuadAlg p D) ^ j =
          algebraMap (Padic p) (localQuadAlg p D) ((p : Padic p) ^ j) := by
        rw [map_pow, map_natCast]
      rw [hpj, algebraMap_mul_fromBasis]
      push_cast
      rfl
    have hξ_norm : localQuadNorm ξ =
        (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p) := by
      rw [localQuadNorm_p_pow_mul, hα]
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [h0] at hξ_norm
      have hzero : localQuadNorm (0 : localQuadAlg p D) = 0 := by
        simp [localQuadNorm]
      rw [hzero] at hξ_norm
      have hu0 : ((u : PadicInt p) : Padic p) ≠ 0 := fun h => u.ne_zero (PadicInt.ext h)
      exact mul_ne_zero (pow_ne_zero _ hp0) hu0 hξ_norm.symm
    exact ⟨ξ, ⟨hξ_mem, hξ_ne⟩, hξ_norm⟩

private lemma normFiberMeas_inert_1c_disj (p : ℕ) [Fact p.Prime] :
    Pairwise (fun i j : ℕ => Disjoint
      {x : Padic p | ∃ u : (PadicInt p)ˣ,
        x = (p : Padic p) ^ (2 * i) * ((u : PadicInt p) : Padic p)}
      {x : Padic p | ∃ u : (PadicInt p)ˣ,
        x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)}) := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [Set.mem_ofPred_eq, mem_shell_iff_norm] at hxi hxj
  have heq : ((p : ℝ) ^ (2 * i))⁻¹ = ((p : ℝ) ^ (2 * j))⁻¹ := hxi.symm.trans hxj
  have hpow : (p : ℝ) ^ (2 * i) = (p : ℝ) ^ (2 * j) := inv_injective heq
  have h2 : 2 * i = 2 * j := (pow_right_strictMono₀ hp_gt1).injective hpow
  exact hij (by omega)

private lemma normFiberMeas_inert_1d (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (j : ℕ) :
    (localQuadNorm (p := p) (D := D)) ⁻¹'
      {x : Padic p | ∃ u : (PadicInt p)ˣ,
        x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)} =
    {ξ : localQuadAlg p D | ∃ u : (localMaxOrder p D)ˣ,
      ξ = (p : localQuadAlg p D) ^ j *
        localOrderToAlg p D (u : localMaxOrder p D)} := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hD_fund : D ∈ localFundDisc p := inert_mem_localFundDisc p D hD
  ext ξ
  constructor
  · intro hξ
    change ∃ u : (PadicInt p)ˣ,
      localQuadNorm ξ = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p) at hξ
    rw [mem_shell_iff_norm] at hξ
    obtain ⟨a, b, rfl⟩ := fromBasis_surj p D hD ξ
    rw [norm_localQuadNorm_fromBasis p D hD] at hξ
    have hpow : ((p : ℝ) ^ (2 * j))⁻¹ = (((p : ℝ) ^ j)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, mul_comm]
    rw [hpow] at hξ
    have hm0 : 0 ≤ max ‖a‖ ‖b‖ := le_max_of_le_left (norm_nonneg a)
    have hr0 : (0 : ℝ) ≤ ((p : ℝ) ^ j)⁻¹ := by positivity
    have hmax : max ‖a‖ ‖b‖ = ((p : ℝ) ^ j)⁻¹ := by nlinarith
    have hpj_norm : ‖(p : Padic p) ^ j‖ = ((p : ℝ) ^ j)⁻¹ := by
      rw [norm_pow, Padic.norm_p, inv_pow]
    have ha' : ‖a / (p : Padic p) ^ j‖ ≤ 1 := by
      rw [norm_div, hpj_norm]
      exact (div_le_one (by positivity)).mpr (le_trans (le_max_left _ _) hmax.le)
    have hb' : ‖b / (p : Padic p) ^ j‖ ≤ 1 := by
      rw [norm_div, hpj_norm]
      exact (div_le_one (by positivity)).mpr (le_trans (le_max_right _ _) hmax.le)
    let z : localMaxOrder p D :=
      ⟨⟨a / (p : Padic p) ^ j, ha'⟩, ⟨b / (p : Padic p) ^ j, hb'⟩⟩
    have hz_norm : ‖((QuadraticAlgebra.norm z : PadicInt p) : Padic p)‖ = 1 := by
      rw [coe_quadraticAlgebra_norm p D hD_fund]
      change ‖localQuadNorm (fromBasis p D (a / (p : Padic p) ^ j)
        (b / (p : Padic p) ^ j))‖ = 1
      rw [norm_localQuadNorm_fromBasis p D hD, norm_div, norm_div, hpj_norm,
        max_div_div_right (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ j)⁻¹), hmax,
        div_self (by positivity), one_pow]
    have hzu : IsUnit z :=
      (localMaxOrder_isUnit_iff_norm p D z).mpr (PadicInt.isUnit_iff.mpr hz_norm)
    obtain ⟨u, hu⟩ := hzu
    refine ⟨u, ?_⟩
    rw [hu]
    have hpj : (p : localQuadAlg p D) ^ j =
        algebraMap (Padic p) (localQuadAlg p D) ((p : Padic p) ^ j) := by
      rw [map_pow, map_natCast]
    change fromBasis p D a b =
      (p : localQuadAlg p D) ^ j *
        fromBasis p D (a / (p : Padic p) ^ j) (b / (p : Padic p) ^ j)
    rw [hpj, algebraMap_mul_fromBasis,
      mul_div_cancel₀ _ (pow_ne_zero _ hp0),
      mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
  · rintro ⟨u, rfl⟩
    change ∃ v : (PadicInt p)ˣ,
      localQuadNorm ((p : localQuadAlg p D) ^ j * localOrderToAlg p D u.val) =
        (p : Padic p) ^ (2 * j) * ((v : PadicInt p) : Padic p)
    rw [localQuadNorm_p_pow_mul, ← coe_quadraticAlgebra_norm p D hD_fund]
    have hnu : IsUnit (QuadraticAlgebra.norm u.val) :=
      (localMaxOrder_isUnit_iff_norm p D u.val).mp u.isUnit
    obtain ⟨v, hv⟩ := hnu
    exact ⟨v, by rw [hv]⟩

private lemma normFiberMeas_inert_even (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (M : PadicInt p) (hM : M ≠ 0)
    (j : ℕ) (uM : (PadicInt p)ˣ)
    (hMu : M = (p : PadicInt p) ^ (2 * j) * (uM : PadicInt p)) :
    normFiberMeas p D M Set.univ = 1 + (p : ENNReal)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hD_fund : D ∈ localFundDisc p := inert_mem_localFundDisc p D hD
  let E : Set (PadicInt p) :=
    Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ (2 * j) * (u : PadicInt p))
  have hE_eq_norm : E = {x : PadicInt p | ‖x‖ = ((p : ℝ) ^ (2 * j))⁻¹} := by
    ext x
    simp only [E, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      change ‖((p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p))‖ =
        ((p : ℝ) ^ (2 * j))⁻¹
      exact (mem_shell_iff_norm p j _).mp ⟨u, rfl⟩
    · intro hx
      have hx' : ‖(x : Padic p)‖ = ((p : ℝ) ^ (2 * j))⁻¹ := hx
      obtain ⟨u, hu⟩ := (mem_shell_iff_norm p j (x : Padic p)).mpr hx'
      refine ⟨u, PadicInt.ext ?_⟩
      push_cast
      exact hu.symm
  have hE_meas : MeasurableSet E := by
    rw [hE_eq_norm]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet
  have hE_zero : (0 : PadicInt p) ∉ E := by
    rw [hE_eq_norm, Set.mem_ofPred_eq, norm_zero]
    exact (inv_pos.mpr (pow_pos hp_pos _)).ne
  have hgen := normFiberMeas_eq_congruence p D hD_fund Set.univ
    (by rw [Set.preimage_univ]; exact isCompact_univ)
    (by rw [Set.preimage_univ]; exact isOpen_univ)
    (fun u => by
      ext α
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • α, ?_⟩
      rw [smul_smul]
      have : (u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) = 1 := by
        exact_mod_cast u.mul_inv
      rw [this, one_smul])
  have hintegral := hgen.1 E hE_meas hE_zero
  have hconst : ∀ M' ∈ E,
      normFiberMeas p D M' Set.univ = normFiberMeas p D M Set.univ := by
    rintro M' ⟨u', rfl⟩
    dsimp only
    let v : (PadicInt p)ˣ := u' * uM⁻¹
    obtain ⟨ζ, hζ⟩ := inert_unit_norm_surj p D hD v
    have hζ_norm : QuadraticAlgebra.norm ζ.val = v.val := by
      apply PadicInt.ext
      rw [coe_quadraticAlgebra_norm p D hD_fund, hζ]
    have hM'_eq : (p : PadicInt p) ^ (2 * j) * (u' : PadicInt p) =
        QuadraticAlgebra.norm ζ.val * M := by
      rw [hζ_norm, hMu]
      have hvv : (v : PadicInt p) * (uM : PadicInt p) = (u' : PadicInt p) := by
        have : v * uM = u' := by simp [v]
        exact_mod_cast congrArg Units.val this
      calc (p : PadicInt p) ^ (2 * j) * (u' : PadicInt p)
          = (p : PadicInt p) ^ (2 * j) * ((v : PadicInt p) * (uM : PadicInt p)) := by rw [hvv]
        _ = (v : PadicInt p) * ((p : PadicInt p) ^ (2 * j) * (uM : PadicInt p)) := by ring
    rw [hM'_eq]
    exact hgen.2.2.1 ζ (by
      ext α
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨(ζ⁻¹ : (localMaxOrder p D)ˣ).val * α, ?_⟩
      rw [← mul_assoc]
      have : (ζ : localMaxOrder p D) * (ζ⁻¹ : (localMaxOrder p D)ˣ).val = 1 := by
        exact_mod_cast ζ.mul_inv
      rw [this, one_mul]) M hM
  have hE_vol : padicMeas p E =
      ((p : ENNReal) ^ (2 * j))⁻¹ * (1 - (p : ENNReal)⁻¹) :=
    (padicMeas_linear_image p 1 le_rfl).1.2 (2 * j)
  have hrhs : MeasureTheory.lintegral ((padicMeas p).restrict E)
      (fun M' : PadicInt p => normFiberMeas p D M' Set.univ) =
      normFiberMeas p D M Set.univ *
        (((p : ENNReal) ^ (2 * j))⁻¹ * (1 - (p : ENNReal)⁻¹)) := by
    have hae : (fun M' : PadicInt p => normFiberMeas p D M' Set.univ)
        =ᵐ[(padicMeas p).restrict E]
        (fun _ : PadicInt p => normFiberMeas p D M Set.univ) :=
      (MeasureTheory.ae_restrict_mem hE_meas).mono fun M' hM' => hconst M' hM'
    rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_const,
      MeasureTheory.Measure.restrict_apply_univ, hE_vol]
  let B : ℕ → Set (Fin 2 → PadicInt p) := fun r =>
    Set.range (fun x : Fin 2 → PadicInt p => ((p : PadicInt p) ^ r) • x)
  have hB_props : ∀ r : ℕ, MeasurableSet (B r) ∧
      padicMeasPi p 2 (B r) = ((p : ENNReal) ^ (2 * r))⁻¹ := by
    intro r
    have hlin := (padicMeas_linear_image p 2 (by norm_num)).1.1 0 r
    simp only [zero_add] at hlin
    exact ⟨hlin.2.1.measurableSet, hlin.2.2⟩
  have hB_mem : ∀ (r : ℕ) (v : Fin 2 → PadicInt p),
      v ∈ B r ↔ max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
    intro r v
    constructor
    · rintro ⟨w, rfl⟩
      apply max_le
      · change ‖((p : Padic p) ^ r * (w 0 : Padic p))‖ ≤ ((p : ℝ) ^ r)⁻¹
        rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one (w 0))
      · change ‖((p : Padic p) ^ r * (w 1 : Padic p))‖ ≤ ((p : ℝ) ^ r)⁻¹
        rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one (w 1))
    · intro hmax
      have hpr_norm : ‖(p : Padic p) ^ r‖ = ((p : ℝ) ^ r)⁻¹ := by
        rw [norm_pow, Padic.norm_p, inv_pow]
      have hle : ∀ i : Fin 2, ‖(v i : Padic p) / (p : Padic p) ^ r‖ ≤ 1 := by
        intro i
        rw [norm_div, hpr_norm]
        apply (div_le_one (by positivity)).mpr
        fin_cases i
        · exact le_trans (le_max_left _ _) hmax
        · exact le_trans (le_max_right _ _) hmax
      refine ⟨fun i => ⟨(v i : Padic p) / (p : Padic p) ^ r, hle i⟩, ?_⟩
      ext i
      dsimp only [Pi.smul_apply, smul_eq_mul]
      change (p : Padic p) ^ r * ((v i : Padic p) / (p : Padic p) ^ r) = (v i : Padic p)
      exact mul_div_cancel₀ _ (pow_ne_zero _ hp0)
  have hB_sub : B (j + 1) ⊆ B j := by
    rintro v ⟨w, rfl⟩
    refine ⟨(p : PadicInt p) • w, ?_⟩
    dsimp only
    rw [smul_smul, ← pow_succ]
  let T : Set (localMaxOrder p D) :=
    {α₁ ∈ (Set.univ : Set (localMaxOrder p D)) | QuadraticAlgebra.norm α₁ ∈ E}
  have hpre_T : (localOrderEquiv p D) ⁻¹' T = B j \ B (j + 1) := by
    ext v
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      hE_eq_norm, Set.mem_sdiff, hB_mem]
    change ‖((QuadraticAlgebra.norm (⟨v 0, v 1⟩ : localMaxOrder p D) : PadicInt p) : Padic p)‖ =
        ((p : ℝ) ^ (2 * j))⁻¹ ↔
      max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧
        ¬ max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ ≤ ((p : ℝ) ^ (j + 1))⁻¹
    rw [coe_quadraticAlgebra_norm p D hD_fund]
    change ‖localQuadNorm (fromBasis p D (v 0 : Padic p) (v 1 : Padic p))‖ =
        ((p : ℝ) ^ (2 * j))⁻¹ ↔ _
    rw [norm_localQuadNorm_fromBasis p D hD]
    have hpow : ((p : ℝ) ^ (2 * j))⁻¹ = (((p : ℝ) ^ j)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, mul_comm]
    have hm0 : 0 ≤ max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ :=
      le_max_of_le_left (norm_nonneg _)
    have hr0 : (0 : ℝ) ≤ ((p : ℝ) ^ j)⁻¹ := by positivity
    constructor
    · intro heq
      rw [hpow] at heq
      have hmax : max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ = ((p : ℝ) ^ j)⁻¹ := by nlinarith
      refine ⟨hmax.le, ?_⟩
      rw [hmax, not_le]
      exact inv_strictAnti₀ (pow_pos hp_pos _)
        (pow_right_strictMono₀ hp_gt1 (Nat.lt_succ_self j))
    · rintro ⟨hle, hgt⟩
      push Not at hgt
      have hpos : 0 < max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ :=
        lt_trans (by positivity) hgt
      have hmax_c : ∃ c : PadicInt p, c ≠ 0 ∧
          max ‖(v 0 : Padic p)‖ ‖(v 1 : Padic p)‖ = ‖(c : Padic p)‖ := by
        rcases le_total ‖(v 1 : Padic p)‖ ‖(v 0 : Padic p)‖ with h | h
        · rw [max_eq_left h] at hpos ⊢
          exact ⟨v 0, fun h0 => by
            rw [h0, PadicInt.coe_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos, rfl⟩
        · rw [max_eq_right h] at hpos ⊢
          exact ⟨v 1, fun h0 => by
            rw [h0, PadicInt.coe_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos, rfl⟩
      obtain ⟨c, hc0, hcmax⟩ := hmax_c
      obtain ⟨k, uc, hcu⟩ := padicInt_exists_pow_mul_unit p hc0
      have hcn : ‖(c : Padic p)‖ = ((p : ℝ) ^ k)⁻¹ := by
        rw [hcu]; push_cast
        have huc : ‖((uc : PadicInt p) : Padic p)‖ = 1 := PadicInt.isUnit_iff.mp uc.isUnit
        rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, huc, mul_one]
      rw [hcmax, hcn] at hle hgt ⊢
      have hjk : (p : ℝ) ^ j ≤ (p : ℝ) ^ k :=
        (inv_le_inv₀ (pow_pos hp_pos _) (pow_pos hp_pos _)).mp hle
      have hkj1 : (p : ℝ) ^ k < (p : ℝ) ^ (j + 1) :=
        (inv_lt_inv₀ (pow_pos hp_pos _) (pow_pos hp_pos _)).mp hgt
      have h1 : j ≤ k := (pow_right_strictMono₀ hp_gt1).le_iff_le.mp hjk
      have h2 : k < j + 1 := (pow_right_strictMono₀ hp_gt1).lt_iff_lt.mp hkj1
      have hkj : k = j := by omega
      rw [hkj, hpow]
  have hT_meas : MeasurableSet T := by
    refine ⟨B j \ B (j + 1), (hB_props j).1.diff (hB_props (j + 1)).1, ?_⟩
    ext z
    have h1 : (fun w : localMaxOrder p D => ![w.re, w.im]) z =
        (localOrderEquiv p D).symm z := rfl
    simp only [Set.mem_preimage, h1, ← hpre_T, LinearEquiv.apply_symm_apply]
  have hmeas_equiv : Measurable (localOrderEquiv p D) := by
    rintro _ ⟨t, ht, rfl⟩
    have hpre : (localOrderEquiv p D) ⁻¹'
        ((fun z : localMaxOrder p D => ![z.re, z.im]) ⁻¹' t) = t := by
      ext v
      change (localOrderEquiv p D).symm (localOrderEquiv p D v) ∈ t ↔ v ∈ t
      rw [LinearEquiv.symm_apply_apply]
    rw [hpre]
    exact ht
  have hlhs : localOrderMeas p D T =
      ((p : ENNReal) ^ (2 * j))⁻¹ - ((p : ENNReal) ^ (2 * (j + 1)))⁻¹ := by
    rw [localOrderMeas, MeasureTheory.Measure.map_apply hmeas_equiv hT_meas, hpre_T,
      MeasureTheory.measure_sdiff hB_sub (hB_props (j + 1)).1.nullMeasurableSet
        (MeasureTheory.measure_ne_top _ _),
      (hB_props j).2, (hB_props (j + 1)).2]
  have heq : normFiberMeas p D M Set.univ *
      (((p : ENNReal) ^ (2 * j))⁻¹ * (1 - (p : ENNReal)⁻¹)) =
      ((p : ENNReal) ^ (2 * j))⁻¹ - ((p : ENNReal) ^ (2 * (j + 1)))⁻¹ :=
    hrhs.symm.trans (hintegral.symm.trans hlhs)
  have hof_pow : ∀ n : ℕ, ((p : ENNReal) ^ n)⁻¹ = ENNReal.ofReal (((p : ℝ) ^ n)⁻¹) := by
    intro n
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hp_pos n), ENNReal.ofReal_pow hp_pos.le,
      ENNReal.ofReal_natCast]
  have hof_inv : (p : ENNReal)⁻¹ = ENNReal.ofReal ((p : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]
  have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)
  have ha_eq : ((p : ENNReal) ^ (2 * j))⁻¹ * (1 - (p : ENNReal)⁻¹) =
      ENNReal.ofReal (((p : ℝ) ^ (2 * j))⁻¹ * (1 - (p : ℝ)⁻¹)) := by
    rw [hof_pow, hof_inv, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hdiff_eq : ((p : ENNReal) ^ (2 * j))⁻¹ - ((p : ENNReal) ^ (2 * (j + 1)))⁻¹ =
      (1 + (p : ENNReal)⁻¹) * (((p : ENNReal) ^ (2 * j))⁻¹ * (1 - (p : ENNReal)⁻¹)) := by
    rw [ha_eq, hof_pow (2 * j), hof_pow (2 * (j + 1)), hof_inv, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpow_split : (p : ℝ) ^ (2 * (j + 1)) = (p : ℝ) ^ (2 * j) * (p : ℝ) ^ 2 := by
      rw [mul_add, pow_add]
    rw [hpow_split]
    field_simp
    ring
  rw [hdiff_eq] at heq
  set a : ENNReal := ((p : ENNReal) ^ (2 * j))⁻¹ * (1 - (p : ENNReal)⁻¹)
  have ha0 : a ≠ 0 := by
    rw [ha_eq]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) hsub_pos)).ne'
  have hatop : a ≠ ⊤ := by
    rw [ha_eq]
    exact ENNReal.ofReal_ne_top
  have hcancel := congrArg (· * a⁻¹) heq
  simpa [mul_assoc, ENNReal.mul_inv_cancel ha0 hatop] using hcancel

private lemma normFiberMeas_inert_odd (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) (M : PadicInt p) (hM : M ≠ 0)
    (hodd : ¬ ((2 : ℤ) ∣ Padic.valuation (M : Padic p))) :
    normFiberMeas p D M Set.univ = 0 := by
  have h1c_union := normFiberMeas_inert_1c_union p D hD
  have hzero : ∀ (y₁ x₁ : PadicInt p),
      localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ (M : Padic p) := by
    intro y₁ x₁ hnorm
    have hM_coe_ne : (M : Padic p) ≠ 0 := fun h => hM (PadicInt.ext h)
    have hz_ne : localOrderToAlg p D ⟨x₁, y₁⟩ ≠ 0 := by
      intro h0
      rw [h0] at hnorm
      have : localQuadNorm (0 : localQuadAlg p D) = 0 := by simp [localQuadNorm]
      exact hM_coe_ne (this.symm.trans hnorm).symm
    have hmem : (M : Padic p) ∈
        (localQuadNorm (p := p) (D := D)) '' (localMaxOrderSet p D \ {0}) :=
      ⟨localOrderToAlg p D ⟨x₁, y₁⟩, ⟨⟨⟨x₁, y₁⟩, rfl⟩, hz_ne⟩, hnorm⟩
    rw [h1c_union] at hmem
    obtain ⟨j, u, hu⟩ := Set.mem_iUnion.mp hmem
    apply hodd
    rw [hu, padic_valuation_p_pow_mul_unit p (2 * j) u]
    exact ⟨(j : ℤ), by push_cast; ring⟩
  unfold normFiberMeas
  trans MeasureTheory.lintegral (padicMeas p) (fun _ : PadicInt p => (0 : ENNReal))
  · congr 1
    funext y₁
    rw [tsum_congr (fun x₁ => if_neg (fun h => hzero y₁ x₁ h.2.2)), tsum_zero]
  · exact MeasureTheory.lintegral_zero

theorem normFiberMeas_inert (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadInert p D) :
    (localMaxOrderSet p D = {ξ : localQuadAlg p D | ‖localQuadNorm ξ‖ ≤ 1} ∧
      (fun ξ : localQuadAlg p D => (p : localQuadAlg p D) * ξ) '' localMaxOrderSet p D =
        {ξ ∈ localMaxOrderSet p D | ‖localQuadNorm ξ‖ ≤ ((p : ℝ) ^ 2)⁻¹} ∧
      (localQuadNorm (p := p) (D := D)) '' (localMaxOrderSet p D \ {0}) =
        (⋃ j : ℕ, {x : Padic p | ∃ u : (PadicInt p)ˣ,
          x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)}) ∧
      Pairwise (fun i j : ℕ => Disjoint
        {x : Padic p | ∃ u : (PadicInt p)ˣ,
          x = (p : Padic p) ^ (2 * i) * ((u : PadicInt p) : Padic p)}
        {x : Padic p | ∃ u : (PadicInt p)ˣ,
          x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)}) ∧
      (∀ j : ℕ,
        (localQuadNorm (p := p) (D := D)) ⁻¹'
          {x : Padic p | ∃ u : (PadicInt p)ˣ,
            x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)} =
        {ξ : localQuadAlg p D | ∃ u : (localMaxOrder p D)ˣ,
          ξ = (p : localQuadAlg p D) ^ j *
            localOrderToAlg p D (u : localMaxOrder p D)})) ∧
    (∀ M : PadicInt p, M ≠ 0 →
      ((2 : ℤ) ∣ Padic.valuation (M : Padic p) →
        normFiberMeas p D M Set.univ = 1 + (p : ENNReal)⁻¹) ∧
      (¬ ((2 : ℤ) ∣ Padic.valuation (M : Padic p)) →
        normFiberMeas p D M Set.univ = 0)) := by
  refine ⟨⟨normFiberMeas_inert_1a p D hD,
    normFiberMeas_inert_1b p D hD,
    normFiberMeas_inert_1c_union p D hD,
    normFiberMeas_inert_1c_disj p,
    normFiberMeas_inert_1d p D hD⟩, ?_⟩
  intro M hM
  refine ⟨?_, normFiberMeas_inert_odd p D hD M hM⟩
  intro heven
  obtain ⟨m, uM, hMu⟩ := padicInt_exists_pow_mul_unit p hM
  have hM_val : Padic.valuation (M : Padic p) = (m : ℤ) := by
    have hcoe : (M : Padic p) = (p : Padic p) ^ m * ((uM : PadicInt p) : Padic p) := by
      rw [hMu]; push_cast; rfl
    rw [hcoe]
    exact padic_valuation_p_pow_mul_unit p m uM
  rw [hM_val] at heven
  obtain ⟨j_int, hj_int⟩ := heven
  let j : ℕ := j_int.toNat
  have hm_eq : m = 2 * j := by omega
  subst hm_eq
  exact normFiberMeas_inert_even p D hD M hM j uM hMu

end Cl3DhN2Lattice
end
