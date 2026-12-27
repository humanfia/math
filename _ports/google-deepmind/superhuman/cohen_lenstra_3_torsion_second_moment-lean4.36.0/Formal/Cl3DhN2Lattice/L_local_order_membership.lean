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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_eq_of_coe {p : ℕ} [Fact p.Prime] {x y : PadicInt p}
    (h : (x : Padic p) = (y : Padic p)) : x = y :=
  Subtype.ext h

private lemma padicInt_coe_two (p : ℕ) [Fact p.Prime] :
    ((2 : PadicInt p) : Padic p) = 2 := by
  rw [show (2 : PadicInt p) = 1 + 1 by ring]
  push_cast
  ring

private lemma padicInt_coe_four (p : ℕ) [Fact p.Prime] :
    ((4 : PadicInt p) : Padic p) = 4 := by
  rw [show (4 : PadicInt p) = 2 * 2 by ring]
  push_cast
  rw [padicInt_coe_two]
  ring

private lemma qa_re_algebraMap {R : Type*} [CommRing R] {a b : R} (r : R) :
    (algebraMap R (QuadraticAlgebra R a b) r).re = r := by
  rw [Algebra.algebraMap_eq_smul_one]
  change r * (1 : QuadraticAlgebra R a b).re = r
  exact mul_one r

private lemma qa_im_algebraMap {R : Type*} [CommRing R] {a b : R} (r : R) :
    (algebraMap R (QuadraticAlgebra R a b) r).im = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  change r * (1 : QuadraticAlgebra R a b).im = 0
  exact mul_zero r

private lemma qa_re_smul {R : Type*} [CommRing R] {a b : R} (r : R)
    (z : QuadraticAlgebra R a b) : (r • z).re = r * z.re := rfl

private lemma qa_im_smul {R : Type*} [CommRing R] {a b : R} (r : R)
    (z : QuadraticAlgebra R a b) : (r • z).im = r * z.im := rfl

private lemma qa_re_two {R : Type*} [CommRing R] {a b : R} :
    (2 : QuadraticAlgebra R a b).re = 2 := by
  rw [show (2 : QuadraticAlgebra R a b) = 1 + 1 by ring, QuadraticAlgebra.re_add]
  change (1 : R) + 1 = 2
  ring

private lemma qa_im_two {R : Type*} [CommRing R] {a b : R} :
    (2 : QuadraticAlgebra R a b).im = 0 := by
  rw [show (2 : QuadraticAlgebra R a b) = 1 + 1 by ring, QuadraticAlgebra.im_add]
  change (0 : R) + 0 = 0
  ring

private lemma qa_re_natCast {R : Type*} [CommRing R] {a b : R} (n : ℕ) :
    ((n : QuadraticAlgebra R a b)).re = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, QuadraticAlgebra.re_add, ih, Nat.cast_succ]
    rfl

private lemma qa_im_natCast {R : Type*} [CommRing R] {a b : R} (n : ℕ) :
    ((n : QuadraticAlgebra R a b)).im = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, QuadraticAlgebra.im_add, ih]
    change (0 : R) + 0 = 0
    ring

private lemma padicInt_dvd_of_not_isUnit (p : ℕ) [Fact p.Prime] {y : PadicInt p}
    (hy : ¬ IsUnit y) : (p : PadicInt p) ∣ y := by
  by_cases h0 : y = 0
  · exact h0 ▸ dvd_zero _
  · have hspec := PadicInt.unitCoeff_spec h0
    cases hv : y.valuation with
    | zero =>
      rw [hv, pow_zero, mul_one] at hspec
      exfalso
      exact hy (hspec ▸ Units.isUnit _)
    | succ n =>
      rw [hv, pow_succ] at hspec
      exact ⟨(PadicInt.unitCoeff h0 : PadicInt p) * (p : PadicInt p) ^ n, hspec.trans (by ring)⟩

private lemma padicInt_not_dvd_one (p : ℕ) [Fact p.Prime] : ¬ ((p : PadicInt p) ∣ 1) := by
  rintro ⟨k, hk⟩
  have h := congrArg PadicInt.toZMod hk
  simp only [map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h
  exact one_ne_zero h

private lemma padicInt_exists_fin_dvd_sub (p : ℕ) [Fact p.Prime] (x : PadicInt p) :
    ∃ n : Fin p, (p : PadicInt p) ∣ x - (n.val : PadicInt p) := by
  refine ⟨⟨(PadicInt.toZMod x).val, ZMod.val_lt _⟩, ?_⟩
  have hmem : x - ((PadicInt.toZMod x).val : PadicInt p) ∈
      RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
  exact padicInt_dvd_of_not_isUnit p hmem

private lemma padicInt_exists_two_inv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ u : PadicInt p, (2 : PadicInt p) * u = 1 := by
  by_cases hu : IsUnit (2 : PadicInt p)
  · exact hu.exists_right_inv
  · exfalso
    rcases padicInt_dvd_of_not_isUnit p hu with ⟨k, hk⟩
    have hz := congrArg PadicInt.toZMod hk
    simp only [map_ofNat, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hz
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by simpa using hz
    rw [ZMod.natCast_eq_zero_iff] at h2z
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h2z)

private lemma localOrder_params_2_mod4 (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hp : p = 2) (h3 : ∃ k : PadicInt p, D = 3 + 4 * k) :
    localOmega p D = ⟨1 / 2, 1 / 2⟩ ∧
    localOrderTraceCoeff p D = 1 ∧
    D + 1 = 4 * localOrderNormCoeff p D := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [localOmega, if_pos hp, if_pos h3]
  · simp only [localOrderTraceCoeff, if_pos hp, if_pos h3]
  · simp only [localOrderNormCoeff, if_pos hp, dif_pos h3]
    have hk := Classical.choose_spec h3
    linear_combination hk

private lemma localOrder_params_2_dvd4 (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hp : p = 2) (h3 : ¬ ∃ k : PadicInt p, D = 3 + 4 * k) :
    localOmega p D = ⟨0, 1 / 2⟩ ∧
    localOrderTraceCoeff p D = 0 ∧
    D = 4 * localOrderNormCoeff p D := by
  have h4 : ∃ k : PadicInt p, D = 4 * k := by
    simp only [localFundDisc, if_pos hp, Set.mem_setOf_eq] at hD
    rcases hD with h | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd h h3
    · exact ⟨1 + 4 * k, by ring⟩
    · exact ⟨2 + 4 * k, by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [localOmega, if_pos hp, if_neg h3]
  · simp only [localOrderTraceCoeff, if_pos hp, if_neg h3]
  · simp only [localOrderNormCoeff, if_pos hp, dif_neg h3, dif_pos h4]
    exact Classical.choose_spec h4

private lemma localOrder_params_odd (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hp : p ≠ 2) :
    localOmega p D = ⟨0, 1⟩ ∧
    localOrderTraceCoeff p D = 0 ∧
    localOrderNormCoeff p D = D := by
  simp only [localOmega, localOrderTraceCoeff, localOrderNormCoeff, if_neg hp, and_self]

private lemma localQuadNorm_linear (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (x : Padic p) (y₁ : PadicInt p) :
    localQuadNorm (D := D)
      (algebraMap (Padic p) (localQuadAlg p D) x +
        algebraMap (Padic p) (localQuadAlg p D) (y₁ : Padic p) * localOmega p D) =
    x ^ 2 + (localOrderTraceCoeff p D : Padic p) * x * (y₁ : Padic p) +
      (localOrderNormCoeff p D : Padic p) * (y₁ : Padic p) ^ 2 := by
  have h2 : (2 : Padic p) ≠ 0 := by norm_num
  by_cases hp : p = 2
  · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
    · obtain ⟨hω, hτ, hν⟩ := localOrder_params_2_mod4 p D hp h3
      have hν' : (D : Padic p) + 1 = 4 * (localOrderNormCoeff p D : Padic p) := by
        have h := congrArg (fun t : PadicInt p => (t : Padic p)) hν
        push_cast at h
        rw [padicInt_coe_four] at h
        exact h
      rw [hω, hτ]
      simp only [localQuadNorm, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
        zero_mul, add_zero, zero_add, mul_zero, PadicInt.coe_one]
      rw [show (D : Padic p) = 4 * (localOrderNormCoeff p D : Padic p) - 1 by
        linear_combination hν']
      field_simp
      ring
    · obtain ⟨hω, hτ, hν⟩ := localOrder_params_2_dvd4 p D hD hp h3
      have hν' : (D : Padic p) = 4 * (localOrderNormCoeff p D : Padic p) := by
        have h := congrArg (fun t : PadicInt p => (t : Padic p)) hν
        push_cast at h
        rw [padicInt_coe_four] at h
        exact h
      rw [hω, hτ]
      simp only [localQuadNorm, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
        zero_mul, add_zero, zero_add, mul_zero, PadicInt.coe_zero]
      rw [hν']
      field_simp
      ring
  · obtain ⟨hω, hτ, hν⟩ := localOrder_params_odd p D hp
    rw [hω, hτ, hν]
    simp only [localQuadNorm, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
      PadicInt.coe_zero]
    ring

private lemma localQuadTrace_localOrderToAlg (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (x₁ y₁ : PadicInt p) :
    localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) =
      ((2 * x₁ + localOrderTraceCoeff p D * y₁ : PadicInt p) : Padic p) := by
  have h2 : (2 : Padic p) ≠ 0 := by norm_num
  by_cases hp : p = 2
  · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
    · obtain ⟨hω, hτ, _⟩ := localOrder_params_2_mod4 p D hp h3
      rw [localOrderToAlg, hω, hτ]
      simp only [localQuadTrace, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        qa_re_algebraMap, qa_im_algebraMap]
      push_cast
      rw [padicInt_coe_two]
      field_simp
      ring
    · have hω : localOmega p D = ⟨0, 1 / 2⟩ := by simp only [localOmega, if_pos hp, if_neg h3]
      have hτ : localOrderTraceCoeff p D = 0 := by
        simp only [localOrderTraceCoeff, if_pos hp, if_neg h3]
      rw [localOrderToAlg, hω, hτ]
      simp only [localQuadTrace, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        qa_re_algebraMap, qa_im_algebraMap]
      push_cast
      rw [padicInt_coe_two]
      ring
  · obtain ⟨hω, hτ, _⟩ := localOrder_params_odd p D hp
    rw [localOrderToAlg, hω, hτ]
    simp only [localQuadTrace, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      qa_re_algebraMap, qa_im_algebraMap]
    push_cast
    rw [padicInt_coe_two]
    ring

private lemma localOrderToAlg_ringHom (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) :
    ∃ φ : localMaxOrder p D →+* localQuadAlg p D,
      ∀ z : localMaxOrder p D, φ z = localOrderToAlg p D z := by
  have h2 : (2 : Padic p) ≠ 0 := by norm_num
  refine ⟨{
    toFun := localOrderToAlg p D
    map_one' := by
      have hre : (1 : localMaxOrder p D).re = 1 := rfl
      have him : (1 : localMaxOrder p D).im = 0 := rfl
      simp [localOrderToAlg, hre, him]
    map_zero' := by
      have hre : (0 : localMaxOrder p D).re = 0 := rfl
      have him : (0 : localMaxOrder p D).im = 0 := rfl
      simp [localOrderToAlg, hre, him]
    map_add' := fun z w => by
      simp only [localOrderToAlg, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        PadicInt.coe_add, map_add]
      ring
    map_mul' := fun z w => by
      by_cases hp : p = 2
      · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
        · obtain ⟨hω, hτ, hν⟩ := localOrder_params_2_mod4 p D hp h3
          have hν' : (D : Padic p) = 4 * (localOrderNormCoeff p D : Padic p) - 1 := by
            have h := congrArg (fun t : PadicInt p => (t : Padic p)) hν
            push_cast at h
            rw [padicInt_coe_four] at h
            linear_combination h
          have hτ' : (localOrderTraceCoeff p D : Padic p) = 1 := by
            rw [hτ]; exact PadicInt.coe_one
          ext <;> simp only [localOrderToAlg, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap] <;>
            push_cast <;> (try rw [hτ']) <;> (try rw [hν']) <;> field_simp <;> ring
        · obtain ⟨hω, hτ, hν⟩ := localOrder_params_2_dvd4 p D hD hp h3
          have hν' : (D : Padic p) = 4 * (localOrderNormCoeff p D : Padic p) := by
            have h := congrArg (fun t : PadicInt p => (t : Padic p)) hν
            push_cast at h
            rw [padicInt_coe_four] at h
            exact h
          have hτ' : (localOrderTraceCoeff p D : Padic p) = 0 := by
            rw [hτ]; exact PadicInt.coe_zero
          ext <;> simp only [localOrderToAlg, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap] <;>
            push_cast <;> (try rw [hτ']) <;> (try rw [hν']) <;> field_simp <;> ring
      · obtain ⟨hω, hτ, hν⟩ := localOrder_params_odd p D hp
        have hν' : (localOrderNormCoeff p D : Padic p) = (D : Padic p) := by rw [hν]
        have hτ' : (localOrderTraceCoeff p D : Padic p) = 0 := by
          rw [hτ]; exact PadicInt.coe_zero
        ext <;> simp only [localOrderToAlg, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap] <;>
          push_cast <;> (try rw [hτ']) <;> (try rw [hν']) <;> ring
  }, fun _ => rfl⟩

private lemma localOrderToAlg_injective (p : ℕ) [Fact p.Prime] (D : PadicInt p) :
    Function.Injective (localOrderToAlg p D) := by
  intro z w h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  by_cases hp : p = 2
  · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
    · have hω : localOmega p D = ⟨1 / 2, 1 / 2⟩ := by simp only [localOmega, if_pos hp, if_pos h3]
      simp only [localOrderToAlg, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
        zero_mul, add_zero, zero_add, mul_zero] at hre him
      have hhalf : (1 / 2 : Padic p) ≠ 0 := by norm_num
      have him' : (z.im : Padic p) = (w.im : Padic p) := mul_right_cancel₀ hhalf him
      rw [him'] at hre
      have hre' : (z.re : Padic p) = (w.re : Padic p) := add_right_cancel hre
      exact QuadraticAlgebra.ext (padicInt_eq_of_coe hre') (padicInt_eq_of_coe him')
    · have hω : localOmega p D = ⟨0, 1 / 2⟩ := by simp only [localOmega, if_pos hp, if_neg h3]
      simp only [localOrderToAlg, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
        zero_mul, add_zero, zero_add, mul_zero] at hre him
      have hhalf : (1 / 2 : Padic p) ≠ 0 := by norm_num
      have him' : (z.im : Padic p) = (w.im : Padic p) := mul_right_cancel₀ hhalf him
      exact QuadraticAlgebra.ext (padicInt_eq_of_coe hre) (padicInt_eq_of_coe him')
  · have hω : localOmega p D = ⟨0, 1⟩ := by simp only [localOmega, if_neg hp]
    simp only [localOrderToAlg, hω, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
      zero_mul, add_zero, zero_add, mul_zero, mul_one] at hre him
    exact QuadraticAlgebra.ext (padicInt_eq_of_coe hre) (padicInt_eq_of_coe him)

private lemma localQuadConj_mem_localMaxOrderSet (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localQuadAlg p D) (hz : z ∈ localMaxOrderSet p D) :
    localQuadConj z ∈ localMaxOrderSet p D := by
  rcases hz with ⟨⟨x₁, y₁⟩, rfl⟩
  refine ⟨⟨x₁ + localOrderTraceCoeff p D * y₁, -y₁⟩, ?_⟩
  by_cases hp : p = 2
  · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
    · obtain ⟨hω, hτ, _⟩ := localOrder_params_2_mod4 p D hp h3
      have h2 : (2 : Padic p) ≠ 0 := by norm_num
      ext <;> simp only [localOrderToAlg, localQuadConj, hω, hτ, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        qa_re_algebraMap, qa_im_algebraMap] <;>
        push_cast <;> field_simp <;> ring
    · have hω : localOmega p D = ⟨0, 1 / 2⟩ := by simp only [localOmega, if_pos hp, if_neg h3]
      have hτ : localOrderTraceCoeff p D = 0 := by
        simp only [localOrderTraceCoeff, if_pos hp, if_neg h3]
      ext <;> simp only [localOrderToAlg, localQuadConj, hω, hτ, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        qa_re_algebraMap, qa_im_algebraMap] <;>
        push_cast <;> ring
  · obtain ⟨hω, hτ, _⟩ := localOrder_params_odd p D hp
    ext <;> simp only [localOrderToAlg, localQuadConj, hω, hτ, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      qa_re_algebraMap, qa_im_algebraMap] <;>
      push_cast <;> ring

private lemma half_mem_localMaxOrderSet_two (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hp : p = 2) (a b : PadicInt p) :
    (2 : Padic p)⁻¹ •
        (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
          algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) ∈
      localMaxOrderSet p D ↔
      (2 : PadicInt p) ∣ (a - b * D) := by
  have h2 : (2 : Padic p) ≠ 0 := by norm_num
  by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
  · obtain ⟨hω, _, _⟩ := localOrder_params_2_mod4 p D hp h3
    rcases h3 with ⟨k, rfl⟩
    constructor
    · rintro ⟨⟨x₁, y₁⟩, h⟩
      have hre := congrArg QuadraticAlgebra.re h
      have him := congrArg QuadraticAlgebra.im h
      simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul,
        zero_mul, add_zero, zero_add, mul_zero, mul_one] at hre him
      have hb : (y₁ : Padic p) = (b : Padic p) := by
        have h' := congrArg ((2 : Padic p) * ·) him
        field_simp at h'
        exact h'
      have ha : (2 : Padic p) * (x₁ : Padic p) + (y₁ : Padic p) = (a : Padic p) := by
        have h' := congrArg ((2 : Padic p) * ·) hre
        field_simp at h'
        linear_combination h'
      have hb' : y₁ = b := padicInt_eq_of_coe hb
      have ha' : 2 * x₁ + y₁ = a := padicInt_eq_of_coe (by
        push_cast; rw [padicInt_coe_two]; exact ha)
      refine ⟨x₁ - b - 2 * b * k, ?_⟩
      linear_combination -ha' + hb'
    · rintro ⟨m, hm⟩
      refine ⟨⟨m + b + 2 * b * k, b⟩, ?_⟩
      have ha : a = 2 * (m + b + 2 * b * k) + b := by linear_combination hm
      have ha' : (a : Padic p) = 2 * ((m : Padic p) + b + 2 * b * k) + b := by
        have h := congrArg (fun t : PadicInt p => (t : Padic p)) ha
        push_cast at h
        rw [padicInt_coe_two] at h
        exact h
      ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul,
        zero_mul, add_zero, zero_add, mul_zero, mul_one] <;>
        push_cast <;> (try rw [ha']) <;> (try simp only [padicInt_coe_two]) <;> field_simp <;> ring
  · obtain ⟨hω, _, hν⟩ := localOrder_params_2_dvd4 p D hD hp h3
    constructor
    · rintro ⟨⟨x₁, y₁⟩, h⟩
      have hre := congrArg QuadraticAlgebra.re h
      simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_mul, qa_re_algebraMap, qa_im_algebraMap, qa_re_smul,
        zero_mul, add_zero, zero_add, mul_zero] at hre
      have ha : (2 : Padic p) * (x₁ : Padic p) = (a : Padic p) := by
        rw [hre, mul_inv_cancel_left₀ h2]
      have ha' : 2 * x₁ = a := padicInt_eq_of_coe (by
        push_cast; rw [padicInt_coe_two]; exact ha)
      refine ⟨x₁ - 2 * b * localOrderNormCoeff p D, ?_⟩
      linear_combination -ha' - b * hν
    · rintro ⟨m, hm⟩
      refine ⟨⟨m + 2 * b * localOrderNormCoeff p D, b⟩, ?_⟩
      have ha : a = 2 * (m + 2 * b * localOrderNormCoeff p D) := by
        linear_combination hm + b * hν
      have ha' : (a : Padic p) = 2 * ((m : Padic p) + 2 * b * localOrderNormCoeff p D) := by
        have h := congrArg (fun t : PadicInt p => (t : Padic p)) ha
        push_cast at h
        rw [padicInt_coe_two] at h
        exact h
      ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul,
        zero_mul, add_zero, zero_add, mul_zero, mul_one] <;>
        push_cast <;> (try rw [ha']) <;> (try simp only [padicInt_coe_two]) <;> field_simp <;> ring

private lemma padicInt_coset_props (p : ℕ) [Fact p.Prime] (a : PadicInt p) (r : ℕ) :
    IsCompact {x : PadicInt p | ∃ k : PadicInt p, x = a + (p : PadicInt p) ^ r * k} ∧
    IsOpen {x : PadicInt p | ∃ k : PadicInt p, x = a + (p : PadicInt p) ^ r * k} ∧
    padicMeas p {x : PadicInt p | ∃ k : PadicInt p, x = a + (p : PadicInt p) ^ r * k} =
      ((p : ENNReal) ^ r)⁻¹ := by
  let S : Set (PadicInt p) := {x : PadicInt p | ∃ k : PadicInt p, x = a + (p : PadicInt p) ^ r * k}
  let T : Set (Fin 1 → PadicInt p) :=
    Set.range (fun x : Fin 1 → PadicInt p => (fun _ => a) + ((p : PadicInt p) ^ r) • x)
  obtain ⟨hcomp, hopen, hmeas⟩ := (padicMeas_linear_image p 1 le_rfl).1.1 (fun _ => a) r
  let e : (Fin 1 → PadicInt p) ≃ₜ PadicInt p := Homeomorph.funUnique (Fin 1) (PadicInt p)
  have himg : e '' T = S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x 0, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(fun _ => a) + ((p : PadicInt p) ^ r) • (fun _ => k), ⟨fun _ => k, rfl⟩, rfl⟩
  have hpi : T = Set.univ.pi (fun _ : Fin 1 => S) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩ i _
      exact ⟨x i, rfl⟩
    · intro hv
      rcases hv 0 (Set.mem_univ _) with ⟨k, hk⟩
      refine ⟨fun _ => k, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, hk]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · change IsCompact S
    rw [← himg]
    exact hcomp.image e.continuous
  · change IsOpen S
    rw [← himg]
    exact e.isOpenMap T hopen
  · have hmpi : padicMeasPi p 1 T = padicMeas p S := by
      rw [hpi, padicMeasPi, MeasureTheory.Measure.pi_pi]
      simp
    rw [← hmpi, hmeas, one_mul]

private lemma localFundDisc_part3 (p : ℕ) [Fact p.Prime] :
    localFundDisc p =
        {D' : PadicInt p | IsLocalQuadInert p D'} ∪
          {D' : PadicInt p | IsLocalQuadSplit p D'} ∪
          {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      Disjoint {D' : PadicInt p | IsLocalQuadInert p D'}
        {D' : PadicInt p | IsLocalQuadSplit p D'} ∧
      Disjoint {D' : PadicInt p | IsLocalQuadInert p D'}
        {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      Disjoint {D' : PadicInt p | IsLocalQuadSplit p D'}
        {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      IsCompact {D' : PadicInt p | IsLocalQuadInert p D'} ∧
      IsOpen {D' : PadicInt p | IsLocalQuadInert p D'} ∧
      IsCompact {D' : PadicInt p | IsLocalQuadSplit p D'} ∧
      IsOpen {D' : PadicInt p | IsLocalQuadSplit p D'} ∧
      IsCompact {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      IsOpen {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      (if p = 2 then (2 : ENNReal) else 1) * padicMeas p (localFundDisc p) =
        1 - ((p : ENNReal) ^ 2)⁻¹ := by
  by_cases hp : p = 2
  · subst hp
    have hndvd : ¬ ((2 : PadicInt 2) ∣ 1) := by
      simpa using padicInt_not_dvd_one 2
    have hI_eq : {D' : PadicInt 2 | IsLocalQuadInert 2 D'} =
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 3 + ((2 : ℕ) : PadicInt 2) ^ 3 * k} := by
      ext D'; simp [IsLocalQuadInert]; norm_num
    have hS_eq : {D' : PadicInt 2 | IsLocalQuadSplit 2 D'} =
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 7 + ((2 : ℕ) : PadicInt 2) ^ 3 * k} := by
      ext D'; simp [IsLocalQuadSplit]; norm_num
    have hR4_eq : {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + 16 * k} =
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + ((2 : ℕ) : PadicInt 2) ^ 4 * k} := by
      ext D'; norm_num
    have hR8_eq : {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + 16 * k} =
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + ((2 : ℕ) : PadicInt 2) ^ 4 * k} := by
      ext D'; norm_num
    have h34_eq : {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 3 + 4 * k} =
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 3 + ((2 : ℕ) : PadicInt 2) ^ 2 * k} := by
      ext D'; norm_num
    obtain ⟨hIc, hIo, _⟩ := padicInt_coset_props 2 3 3
    obtain ⟨hSc, hSo, _⟩ := padicInt_coset_props 2 7 3
    obtain ⟨h4c, h4o, h4m⟩ := padicInt_coset_props 2 4 4
    obtain ⟨h8c, h8o, h8m⟩ := padicInt_coset_props 2 8 4
    obtain ⟨_, h34o, h34m⟩ := padicInt_coset_props 2 3 2
    have hR_eq : {D' : PadicInt 2 | IsLocalQuadRamified 2 D'} =
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + 16 * k} ∪
        {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + 16 * k} := by
      ext D'; simp [IsLocalQuadRamified]
    refine ⟨?_, ?_, ?_, ?_, hI_eq ▸ hIc, hI_eq ▸ hIo, hS_eq ▸ hSc, hS_eq ▸ hSo,
      hR_eq ▸ (hR4_eq ▸ h4c).union (hR8_eq ▸ h8c),
      hR_eq ▸ (hR4_eq ▸ h4o).union (hR8_eq ▸ h8o), ?_⟩
    · ext D'
      simp only [localFundDisc, IsLocalQuadInert, IsLocalQuadSplit, IsLocalQuadRamified,
        ite_true, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨k, rfl⟩ | h4 | h8)
        · rcases padicInt_exists_fin_dvd_sub 2 k with ⟨n, m, hm⟩
          fin_cases n
          · left; left; refine ⟨m, ?_⟩
            have hk : k = 2 * m := by
              have : k - 0 = 2 * m := by simpa using hm
              linear_combination this
            rw [hk]; ring
          · left; right; refine ⟨m, ?_⟩
            have hk : k = 1 + 2 * m := by
              have : k - 1 = 2 * m := by simpa using hm
              linear_combination this
            rw [hk]; ring
        · right; left; exact h4
        · right; right; exact h8
      · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | (h4 | h8))
        · left; exact ⟨2 * k, by ring⟩
        · left; exact ⟨1 + 2 * k, by ring⟩
        · right; left; exact h4
        · right; right; exact h8
    · rw [Set.disjoint_left]
      rintro D' hI hS
      simp only [IsLocalQuadInert, IsLocalQuadSplit, ite_true, Set.mem_setOf_eq] at hI hS
      rcases hI with ⟨k₁, rfl⟩
      rcases hS with ⟨k₂, h⟩
      have h4 : (4 : PadicInt 2) * (1 - 2 * (k₁ - k₂)) = 0 := by linear_combination -h
      have h1 : (1 : PadicInt 2) - 2 * (k₁ - k₂) = 0 :=
        (mul_eq_zero.mp h4).resolve_left (by norm_num)
      exact hndvd ⟨k₁ - k₂, by linear_combination h1⟩
    · rw [Set.disjoint_left]
      rintro D' hI hR
      simp only [IsLocalQuadInert, IsLocalQuadRamified, ite_true, Set.mem_setOf_eq] at hI hR
      rcases hI with ⟨k₁, rfl⟩
      rcases hR with ⟨k₂, h⟩ | ⟨k₂, h⟩
      · exact hndvd ⟨4 * k₁ - 8 * k₂, by linear_combination -h⟩
      · exact hndvd ⟨4 * k₁ - 8 * k₂ - 2, by linear_combination -h⟩
    · rw [Set.disjoint_left]
      rintro D' hS hR
      simp only [IsLocalQuadSplit, IsLocalQuadRamified, ite_true, Set.mem_setOf_eq] at hS hR
      rcases hS with ⟨k₁, rfl⟩
      rcases hR with ⟨k₂, h⟩ | ⟨k₂, h⟩
      · exact hndvd ⟨8 * k₂ - 4 * k₁ - 1, by linear_combination h⟩
      · exact hndvd ⟨4 * k₁ - 8 * k₂, by linear_combination -h⟩
    · simp only [ite_true]
      have hD_eq : localFundDisc 2 =
          {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 3 + 4 * k} ∪
          ({D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + 16 * k} ∪
           {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + 16 * k}) := by
        ext D'; simp [localFundDisc, or_assoc]
      have hdisj48 : Disjoint {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + 16 * k}
          {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + 16 * k} := by
        rw [Set.disjoint_left]
        rintro _ ⟨k₁, rfl⟩ ⟨k₂, h⟩
        have h4 : (4 : PadicInt 2) * (1 - 4 * (k₁ - k₂)) = 0 := by linear_combination -h
        have h1 : (1 : PadicInt 2) - 4 * (k₁ - k₂) = 0 :=
          (mul_eq_zero.mp h4).resolve_left (by norm_num)
        exact hndvd ⟨2 * (k₁ - k₂), by linear_combination h1⟩
      have hdisj34 : Disjoint {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 3 + 4 * k}
          {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + 16 * k} := by
        rw [Set.disjoint_left]
        rintro _ ⟨k₁, rfl⟩ ⟨k₂, h⟩
        exact hndvd ⟨2 * k₁ - 8 * k₂, by linear_combination -h⟩
      have hdisj38 : Disjoint {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 3 + 4 * k}
          {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + 16 * k} := by
        rw [Set.disjoint_left]
        rintro _ ⟨k₁, rfl⟩ ⟨k₂, h⟩
        exact hndvd ⟨2 * k₁ - 8 * k₂ - 2, by linear_combination -h⟩
      have hm4 : MeasurableSet {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 4 + 16 * k} :=
        (hR4_eq ▸ h4o).measurableSet
      have hm8 : MeasurableSet {D' : PadicInt 2 | ∃ k : PadicInt 2, D' = 8 + 16 * k} :=
        (hR8_eq ▸ h8o).measurableSet
      rw [hD_eq, MeasureTheory.measure_union (hdisj34.union_right hdisj38) (hm4.union hm8),
        MeasureTheory.measure_union hdisj48 hm8, h34_eq, hR4_eq, hR8_eq, h34m, h4m, h8m]
      symm
      apply ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num))
      rw [← ENNReal.mul_right_inj (a := (16 : ENNReal)) (by norm_num) (by norm_num)]
      have hc4 : (16 : ENNReal) * ((2 : ENNReal) ^ 2)⁻¹ = 4 := by
        rw [show (16 : ENNReal) = 4 * (2 : ENNReal) ^ 2 by norm_num, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      have hc16 : (16 : ENNReal) * ((2 : ENNReal) ^ 4)⁻¹ = 1 := by
        rw [show (2 : ENNReal) ^ 4 = (16 : ENNReal) by norm_num,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      calc (16 : ENNReal) * 1
          = 2 * (4 + (1 + 1)) + 4 := by norm_num
        _ = 2 * ((16 : ENNReal) * ((2 : ENNReal) ^ 2)⁻¹ +
              ((16 : ENNReal) * ((2 : ENNReal) ^ 4)⁻¹ + (16 : ENNReal) * ((2 : ENNReal) ^ 4)⁻¹)) +
              (16 : ENNReal) * ((2 : ENNReal) ^ 2)⁻¹ := by rw [hc4, hc16]
        _ = 16 * (2 * (((2 : ENNReal) ^ 2)⁻¹ + (((2 : ENNReal) ^ 4)⁻¹ + ((2 : ENNReal) ^ 4)⁻¹)) +
              ((2 : ENNReal) ^ 2)⁻¹) := by ring
  · let P1 : Set (PadicInt p) := {D' : PadicInt p | (p : PadicInt p) ∣ D'}
    let P2 : Set (PadicInt p) := {D' : PadicInt p | (p : PadicInt p) ^ 2 ∣ D'}
    let A : Set (PadicInt p) := {D' : PadicInt p | ∃ x : PadicInt p, (p : PadicInt p) ∣ x ^ 2 + D'}
    have hP1_eq : P1 = {D' : PadicInt p | ∃ k : PadicInt p, D' = 0 + (p : PadicInt p) ^ 1 * k} := by
      ext D'; simp [P1, dvd_iff_exists_eq_mul_right]
    have hP2_eq : P2 = {D' : PadicInt p | ∃ k : PadicInt p, D' = 0 + (p : PadicInt p) ^ 2 * k} := by
      ext D'; simp [P2, dvd_iff_exists_eq_mul_right]
    obtain ⟨hP1c, hP1o, _⟩ := padicInt_coset_props p 0 1
    obtain ⟨hP2c, hP2o, hP2m⟩ := padicInt_coset_props p 0 2
    rw [← hP1_eq] at hP1c hP1o
    rw [← hP2_eq] at hP2c hP2o hP2m
    have hA_eq : A = ⋃ n : Fin p,
        {D' : PadicInt p | ∃ k : PadicInt p,
          D' = -((n.val : PadicInt p) ^ 2) + (p : PadicInt p) ^ 1 * k} := by
      ext D'
      simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, pow_one]
      constructor
      · rintro ⟨x, k, hk⟩
        rcases padicInt_exists_fin_dvd_sub p x with ⟨n, m, hm⟩
        refine ⟨n, k - (x + (n.val : PadicInt p)) * m, ?_⟩
        linear_combination hk - (x + (n.val : PadicInt p)) * hm
      · rintro ⟨n, k, rfl⟩
        exact ⟨(n.val : PadicInt p), k, by ring⟩
    have hAc : IsCompact A := by
      rw [hA_eq]
      exact isCompact_iUnion (fun n => (padicInt_coset_props p (-((n.val : PadicInt p) ^ 2)) 1).1)
    have hAo : IsOpen A := by
      rw [hA_eq]
      exact isOpen_iUnion (fun n => (padicInt_coset_props p (-((n.val : PadicInt p) ^ 2)) 1).2.1)
    have hI_eq : {D' : PadicInt p | IsLocalQuadInert p D'} = Aᶜ := by
      ext D'; simp [IsLocalQuadInert, if_neg hp, A]
    have hS_eq : {D' : PadicInt p | IsLocalQuadSplit p D'} = P1ᶜ ∩ A := by
      ext D'; simp [IsLocalQuadSplit, if_neg hp, P1, A]
    have hR_eq : {D' : PadicInt p | IsLocalQuadRamified p D'} = P1 ∩ P2ᶜ := by
      ext D'; simp [IsLocalQuadRamified, if_neg hp, P1, P2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext D'
      simp only [localFundDisc, IsLocalQuadInert, IsLocalQuadSplit, IsLocalQuadRamified,
        if_neg hp, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hnd
        by_cases h1 : (p : PadicInt p) ∣ D'
        · right; exact ⟨h1, hnd⟩
        · by_cases hsq : ∃ x : PadicInt p, (p : PadicInt p) ∣ x ^ 2 + D'
          · left; right; exact ⟨h1, hsq⟩
          · left; left; exact hsq
      · rintro ((hI | ⟨h1, _⟩) | ⟨_, h2⟩)
        · intro h2
          apply hI
          refine ⟨0, ?_⟩
          rw [zero_pow (by norm_num), zero_add]
          exact dvd_trans (dvd_pow_self _ (by norm_num)) h2
        · intro h2
          exact h1 (dvd_trans (dvd_pow_self _ (by norm_num)) h2)
        · exact h2
    · rw [Set.disjoint_left]
      rintro D' hI hS
      simp only [IsLocalQuadInert, IsLocalQuadSplit, if_neg hp, Set.mem_setOf_eq] at hI hS
      exact hI hS.2
    · rw [Set.disjoint_left]
      rintro D' hI hR
      simp only [IsLocalQuadInert, IsLocalQuadRamified, if_neg hp, Set.mem_setOf_eq] at hI hR
      exact hI ⟨0, by simpa using hR.1⟩
    · rw [Set.disjoint_left]
      rintro D' hS hR
      simp only [IsLocalQuadSplit, IsLocalQuadRamified, if_neg hp, Set.mem_setOf_eq] at hS hR
      exact hS.1 hR.1
    · rw [hI_eq]; exact hAo.isClosed_compl.isCompact
    · rw [hI_eq]; exact hAc.isClosed.isOpen_compl
    · rw [hS_eq]; exact (hP1o.isClosed_compl.inter hAc.isClosed).isCompact
    · rw [hS_eq]; exact hP1c.isClosed.isOpen_compl.inter hAo
    · rw [hR_eq]; exact (hP1c.isClosed.inter hP2o.isClosed_compl).isCompact
    · rw [hR_eq]; exact hP1o.inter hP2c.isClosed.isOpen_compl
    · rw [if_neg hp, one_mul]
      have hD_eq : localFundDisc p = P2ᶜ := by
        ext D'; simp [localFundDisc, if_neg hp, P2]
      rw [hD_eq, MeasureTheory.prob_compl_eq_one_sub hP2o.measurableSet, hP2m]

theorem localOrder_mem_iff (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) :
    (Function.Injective (localOrderToAlg p D) ∧
      (∃ φ : localMaxOrder p D →+* localQuadAlg p D,
        ∀ z : localMaxOrder p D, φ z = localOrderToAlg p D z) ∧
      (∃ R : Subring (localQuadAlg p D),
        (R : Set (localQuadAlg p D)) = localMaxOrderSet p D) ∧
      (∀ z : localQuadAlg p D,
        z ∈ localMaxOrderSet p D → localQuadConj z ∈ localMaxOrderSet p D) ∧
      (localOrderTraceCoeff p D = 0 ∨ localOrderTraceCoeff p D = 1) ∧
      (∀ x₁ y₁ : PadicInt p,
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) =
          ((x₁ ^ 2 + localOrderTraceCoeff p D * x₁ * y₁ +
            localOrderNormCoeff p D * y₁ ^ 2 : PadicInt p) : Padic p)) ∧
      (∀ x₁ y₁ : PadicInt p,
        localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) =
            ((2 * x₁ + localOrderTraceCoeff p D * y₁ : PadicInt p) : Padic p) ∧
          HasDerivAt
            (fun x : Padic p =>
              localQuadNorm (D := D)
                (algebraMap (Padic p) (localQuadAlg p D) x +
                  algebraMap (Padic p) (localQuadAlg p D) (y₁ : Padic p) * localOmega p D))
            (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩))
            (x₁ : Padic p))) ∧
    ((∀ a b : PadicInt p,
        (p ≠ 2 →
          (2 : Padic p)⁻¹ •
              (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
                algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) ∈
            localMaxOrderSet p D ∧
          ((2 : Padic p)⁻¹ •
              (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
                algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) ∈
            ((p : localQuadAlg p D) * ·) '' localMaxOrderSet p D ↔
            (p : PadicInt p) ∣ a ∧ (p : PadicInt p) ∣ b)) ∧
        (p = 2 →
          ((2 : Padic p)⁻¹ •
              (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
                algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) ∈
            localMaxOrderSet p D ↔
            (2 : PadicInt p) ∣ (a - b * D)) ∧
          ((2 : Padic p)⁻¹ •
              (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
                algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) ∈
            ((2 : localQuadAlg p D) * ·) '' localMaxOrderSet p D ↔
            ∃ a' b' : PadicInt p,
              a = 2 * a' ∧ b = 2 * b' ∧ (2 : PadicInt p) ∣ (a' - b' * D)))) ∧
      (∀ z : localQuadAlg p D, z ∈ localMaxOrderSet p D → ∃ a b : PadicInt p,
        z = (2 : Padic p)⁻¹ •
          (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
            algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D))) ∧
    (localFundDisc p =
        {D' : PadicInt p | IsLocalQuadInert p D'} ∪
          {D' : PadicInt p | IsLocalQuadSplit p D'} ∪
          {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      Disjoint {D' : PadicInt p | IsLocalQuadInert p D'}
        {D' : PadicInt p | IsLocalQuadSplit p D'} ∧
      Disjoint {D' : PadicInt p | IsLocalQuadInert p D'}
        {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      Disjoint {D' : PadicInt p | IsLocalQuadSplit p D'}
        {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      IsCompact {D' : PadicInt p | IsLocalQuadInert p D'} ∧
      IsOpen {D' : PadicInt p | IsLocalQuadInert p D'} ∧
      IsCompact {D' : PadicInt p | IsLocalQuadSplit p D'} ∧
      IsOpen {D' : PadicInt p | IsLocalQuadSplit p D'} ∧
      IsCompact {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      IsOpen {D' : PadicInt p | IsLocalQuadRamified p D'} ∧
      (if p = 2 then (2 : ENNReal) else 1) * padicMeas p (localFundDisc p) =
        1 - ((p : ENNReal) ^ 2)⁻¹) := by
  refine ⟨?_, ?_, localFundDisc_part3 p⟩
  · -- Part 1
    obtain ⟨φ, hφ⟩ := localOrderToAlg_ringHom p D hD
    refine ⟨localOrderToAlg_injective p D, ⟨φ, hφ⟩, ?_,
      localQuadConj_mem_localMaxOrderSet p D, ?_, ?_, ?_⟩
    · refine ⟨φ.range, ?_⟩
      ext z
      simp [localMaxOrderSet, hφ]
    · unfold localOrderTraceCoeff
      split_ifs <;> simp
    · intro x₁ y₁
      rw [localOrderToAlg, localQuadNorm_linear p D hD]
      push_cast
      rfl
    · intro x₁ y₁
      have htr := localQuadTrace_localOrderToAlg p D x₁ y₁
      refine ⟨htr, ?_⟩
      have hfun : (fun x : Padic p =>
          localQuadNorm (D := D)
            (algebraMap (Padic p) (localQuadAlg p D) x +
              algebraMap (Padic p) (localQuadAlg p D) (y₁ : Padic p) * localOmega p D)) =
          (fun x : Padic p =>
            x ^ 2 + (localOrderTraceCoeff p D : Padic p) * x * (y₁ : Padic p) +
              (localOrderNormCoeff p D : Padic p) * (y₁ : Padic p) ^ 2) :=
        funext (fun x => localQuadNorm_linear p D hD x y₁)
      rw [hfun, htr]
      have hd1 : HasDerivAt (fun x : Padic p => x ^ 2)
          (((2 : ℕ) : Padic p) * (x₁ : Padic p) ^ (2 - 1)) (x₁ : Padic p) :=
        hasDerivAt_pow 2 (x₁ : Padic p)
      have hd2 : HasDerivAt
          (fun x : Padic p => (localOrderTraceCoeff p D : Padic p) * x * (y₁ : Padic p))
          ((localOrderTraceCoeff p D : Padic p) * 1 * (y₁ : Padic p)) (x₁ : Padic p) :=
        ((hasDerivAt_id (x₁ : Padic p)).const_mul (localOrderTraceCoeff p D : Padic p)).mul_const
          (y₁ : Padic p)
      have hd3 : HasDerivAt
          (fun _ : Padic p => (localOrderNormCoeff p D : Padic p) * (y₁ : Padic p) ^ 2)
          0 (x₁ : Padic p) :=
        hasDerivAt_const (x₁ : Padic p) _
      have hder : ((2 : ℕ) : Padic p) * (x₁ : Padic p) ^ (2 - 1) +
          (localOrderTraceCoeff p D : Padic p) * 1 * (y₁ : Padic p) + 0 =
          ((2 * x₁ + localOrderTraceCoeff p D * y₁ : PadicInt p) : Padic p) := by
        push_cast
        simp only [Nat.reduceSub, pow_one, padicInt_coe_two]
        ring
      rw [← hder]
      exact (hd1.add hd2).add hd3
  · -- Part 2
    have h2 : (2 : Padic p) ≠ 0 := by norm_num
    refine ⟨fun a b => ⟨fun hp => ?_, fun hp => ?_⟩, fun z hz => ?_⟩
    · -- p ≠ 2
      obtain ⟨hω, _, _⟩ := localOrder_params_odd p D hp
      obtain ⟨u, hu⟩ := padicInt_exists_two_inv p hp
      have hu' : (u : Padic p) = (2 : Padic p)⁻¹ := by
        have h2u : (2 : Padic p) * (u : Padic p) = 1 := by
          have h := congrArg (fun t : PadicInt p => (t : Padic p)) hu
          push_cast at h
          rw [padicInt_coe_two] at h
          exact h
        exact mul_left_cancel₀ h2 (by rw [h2u, mul_inv_cancel₀ h2])
      refine ⟨?_, ?_⟩
      · refine ⟨⟨u * a, u * b⟩, ?_⟩
        ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul] <;>
          push_cast <;> rw [hu'] <;> ring
      · constructor
        · rintro ⟨_, ⟨⟨x₁, y₁⟩, rfl⟩, h⟩
          have hre := congrArg QuadraticAlgebra.re h
          have him := congrArg QuadraticAlgebra.im h
          simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul, qa_re_natCast,
            qa_im_natCast, zero_mul, add_zero, zero_add, mul_zero, mul_one] at hre him
          have ha : (a : Padic p) = (p : Padic p) * (2 * (x₁ : Padic p)) := by
            calc (a : Padic p) = 2 * ((2 : Padic p)⁻¹ * (a : Padic p)) := by
                  rw [mul_inv_cancel_left₀ h2]
              _ = 2 * ((p : Padic p) * (x₁ : Padic p)) := by rw [← hre]
              _ = (p : Padic p) * (2 * (x₁ : Padic p)) := by ring
          have hb : (b : Padic p) = (p : Padic p) * (2 * (y₁ : Padic p)) := by
            calc (b : Padic p) = 2 * ((2 : Padic p)⁻¹ * (b : Padic p)) := by
                  rw [mul_inv_cancel_left₀ h2]
              _ = 2 * ((p : Padic p) * (y₁ : Padic p)) := by rw [← him]
              _ = (p : Padic p) * (2 * (y₁ : Padic p)) := by ring
          exact ⟨⟨2 * x₁, padicInt_eq_of_coe (by
              push_cast; rw [padicInt_coe_two]; exact ha)⟩,
            ⟨2 * y₁, padicInt_eq_of_coe (by
              push_cast; rw [padicInt_coe_two]; exact hb)⟩⟩
        · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
          refine ⟨localOrderToAlg p D ⟨u * a', u * b'⟩, ⟨⟨u * a', u * b'⟩, rfl⟩, ?_⟩
          ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul, qa_re_natCast,
            qa_im_natCast] <;> push_cast <;> rw [hu'] <;> ring
    · -- p = 2
      refine ⟨half_mem_localMaxOrderSet_two p D hD hp a b, ?_⟩
      constructor
      · rintro ⟨_, ⟨⟨x₁, y₁⟩, rfl⟩, h⟩
        have hre := congrArg QuadraticAlgebra.re h
        have him := congrArg QuadraticAlgebra.im h
        by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
        · obtain ⟨hω, _, _⟩ := localOrder_params_2_mod4 p D hp h3
          rcases h3 with ⟨k, rfl⟩
          simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul, qa_re_two,
            qa_im_two, zero_mul, add_zero, zero_add, mul_zero, mul_one] at hre him
          have ha : (a : Padic p) = 2 * (2 * (x₁ : Padic p) + (y₁ : Padic p)) := by
            have h' := congrArg ((2 : Padic p) * ·) hre
            field_simp at h'
            linear_combination -h'
          have hb : (b : Padic p) = 2 * (y₁ : Padic p) := by
            have h' := congrArg ((2 : Padic p) * ·) him
            field_simp at h'
            linear_combination -h'
          refine ⟨2 * x₁ + y₁, y₁,
            padicInt_eq_of_coe (by push_cast; simp only [padicInt_coe_two]; exact ha),
            padicInt_eq_of_coe (by push_cast; simp only [padicInt_coe_two]; exact hb),
            ⟨x₁ - y₁ - 2 * y₁ * k, by ring⟩⟩
        · obtain ⟨hω, _, hν⟩ := localOrder_params_2_dvd4 p D hD hp h3
          simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul, qa_re_two,
            qa_im_two, zero_mul, add_zero, zero_add, mul_zero, mul_one] at hre him
          have ha : (a : Padic p) = 2 * (2 * (x₁ : Padic p)) := by
            rw [← mul_inv_cancel_left₀ h2 (a : Padic p), ← hre]
          have hb : (b : Padic p) = 2 * (y₁ : Padic p) := by
            have h' := congrArg ((2 : Padic p) * ·) him
            field_simp at h'
            linear_combination -h'
          refine ⟨2 * x₁, y₁,
            padicInt_eq_of_coe (by push_cast; simp only [padicInt_coe_two]; exact ha),
            padicInt_eq_of_coe (by push_cast; simp only [padicInt_coe_two]; exact hb),
            ⟨x₁ - 2 * y₁ * localOrderNormCoeff p D, by linear_combination -y₁ * hν⟩⟩
      · rintro ⟨a', b', rfl, rfl, hdvd⟩
        have hmem := (half_mem_localMaxOrderSet_two p D hD hp a' b').mpr hdvd
        refine ⟨_, hmem, ?_⟩
        ext <;> simp only [localQuadGen, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qa_re_algebraMap, qa_im_algebraMap,
          qa_re_smul, qa_im_smul, qa_re_two, qa_im_two] <;>
          push_cast <;> simp only [padicInt_coe_two] <;> ring
    · -- Surjectivity: every z ∈ O_{K_p} has the form (a + b √(-D)) / 2
      rcases hz with ⟨⟨x₁, y₁⟩, rfl⟩
      by_cases hp : p = 2
      · by_cases h3 : ∃ k : PadicInt p, D = 3 + 4 * k
        · obtain ⟨hω, _, _⟩ := localOrder_params_2_mod4 p D hp h3
          refine ⟨2 * x₁ + y₁, y₁, ?_⟩
          ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul] <;>
            push_cast <;> (try simp only [padicInt_coe_two]) <;> field_simp <;> ring
        · obtain ⟨hω, _, _⟩ := localOrder_params_2_dvd4 p D hD hp h3
          refine ⟨2 * x₁, y₁, ?_⟩
          ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul] <;>
            push_cast <;> (try simp only [padicInt_coe_two]) <;> field_simp <;> ring
      · obtain ⟨hω, _, _⟩ := localOrder_params_odd p D hp
        refine ⟨2 * x₁, 2 * y₁, ?_⟩
        ext <;> simp only [localOrderToAlg, localQuadGen, hω, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          qa_re_algebraMap, qa_im_algebraMap, qa_re_smul, qa_im_smul] <;>
          push_cast <;> (try simp only [padicInt_coe_two]) <;> field_simp <;> ring

end Cl3DhN2Lattice
end
