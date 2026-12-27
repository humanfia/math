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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem localValidSet_of_coprime_two_mul
    (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) (hp : ¬ (p ∣ 2 * s)) :
    localValidSet p s =
      {x : Fin 4 → PadicInt p |
        ∃ D : PadicInt p,
          (D : Padic p) = syzygyD (fun i => (x i : Padic p)) (s : Padic p) ∧
          ¬ ((p : PadicInt p) ^ 2 ∣ D)} ∧
    localValidSet p s =
      {x : Fin 4 → PadicInt p | ¬ ((p : PadicInt p) ^ 2 ∣ Dnum x)} := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp (dvd_mul_right 2 s)
  have hps : ¬ (p ∣ s) := fun h => hp (dvd_mul_of_dvd_right h 2)
  have hs_ne : s ≠ 0 := by omega
  have hsQ_ne : (s : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hs_ne
  have hs_unit : IsUnit (s : PadicInt p) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    intro hlt
    have hcop : Nat.Coprime p s := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hps
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p s + (s : ℤ) * Nat.gcdB p s := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p s
    have hbezP : (1 : PadicInt p) =
        (p : PadicInt p) * (Nat.gcdA p s : PadicInt p) +
        (s : PadicInt p) * (Nat.gcdB p s : PadicInt p) := by
      exact_mod_cast hbez
    have hp_lt : ‖(p : PadicInt p)‖ < 1 := by
      rw [PadicInt.norm_p]
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      exact inv_lt_one_of_one_lt₀ hp_gt
    have ht1 : ‖(p : PadicInt p) * (Nat.gcdA p s : PadicInt p)‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg (p : PadicInt p), norm_nonneg (Nat.gcdA p s : PadicInt p),
        PadicInt.norm_le_one (Nat.gcdA p s : PadicInt p), hp_lt]
    have ht2 : ‖(s : PadicInt p) * (Nat.gcdB p s : PadicInt p)‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg (s : PadicInt p), norm_nonneg (Nat.gcdB p s : PadicInt p),
        PadicInt.norm_le_one (Nat.gcdB p s : PadicInt p), hlt]
    have h1_le : (1 : ℝ) ≤
        max ‖(p : PadicInt p) * (Nat.gcdA p s : PadicInt p)‖
            ‖(s : PadicInt p) * (Nat.gcdB p s : PadicInt p)‖ := by
      calc (1 : ℝ) = ‖(1 : PadicInt p)‖ := norm_one.symm
        _ = ‖(p : PadicInt p) * (Nat.gcdA p s : PadicInt p) +
              (s : PadicInt p) * (Nat.gcdB p s : PadicInt p)‖ := by rw [← hbezP]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    linarith [max_lt ht1 ht2]
  obtain ⟨su, hsu⟩ := hs_unit
  let sinv : PadicInt p := ((su⁻¹ : (PadicInt p)ˣ) : PadicInt p)
  have hsinv_mul : (s : PadicInt p) * sinv = 1 := by
    rw [← hsu]
    exact su.mul_inv
  have hsinv_coe : (sinv : Padic p) = (s : Padic p)⁻¹ := by
    have h1 : (s : Padic p) * (sinv : Padic p) = 1 := by
      simpa using congrArg (fun z : PadicInt p => (z : Padic p)) hsinv_mul
    exact eq_inv_of_mul_eq_one_right h1
  have hcoe_nat : ∀ n : ℕ, ((n : PadicInt p) : Padic p) = n := fun n => by simp
  have hcoe2 : ((2 : PadicInt p) : Padic p) = 2 := by simpa using hcoe_nat 2
  have hcoe3 : ((3 : PadicInt p) : Padic p) = 3 := by simpa using hcoe_nat 3
  have hcoe4 : ((4 : PadicInt p) : Padic p) = 4 := by simpa using hcoe_nat 4
  have hcoe6 : ((6 : PadicInt p) : Padic p) = 6 := by simpa using hcoe_nat 6
  have hdiv : ∀ (a : PadicInt p) (k : ℕ),
      ((a * sinv ^ k : PadicInt p) : Padic p) = (a : Padic p) / (s : Padic p) ^ k := by
    intro a k
    push_cast
    rw [hsinv_coe, div_eq_mul_inv, inv_pow]
  have h1 : localValidSet p s =
      {x : Fin 4 → PadicInt p |
        ∃ D : PadicInt p,
          (D : Padic p) = syzygyD (fun i => (x i : Padic p)) (s : Padic p) ∧
          ¬ ((p : PadicInt p) ^ 2 ∣ D)} := by
    ext x
    constructor
    · rintro ⟨y, z, r, D, u₁, u₂, w₁, w₂, _, _, _, hD_eq, _, _, _, _, hD_mem, _⟩
      refine ⟨D, hD_eq, ?_⟩
      simpa [localFundDisc, hp2] using hD_mem
    · rintro ⟨D, hD_eq, hD_ndvd⟩
      let xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
      let sQ : Padic p := (s : Padic p)
      let y : PadicInt p := (x 0 ^ 2 + x 1 * x 2) * sinv ^ 2
      let z : PadicInt p := (x 1 ^ 2 + x 0 * x 3) * sinv ^ 2
      let r : PadicInt p := (x 2 * x 3 - x 0 * x 1) * sinv ^ 2
      let u₁ : PadicInt p := (z * x 2 + y * x 1) * sinv
      let u₂ : PadicInt p := (y * x 3 + z * x 0) * sinv
      let w₁ : PadicInt p := (x 2 ^ 2 * x 3 - 3 * x 2 * x 0 * x 1 - 2 * x 0 ^ 3) * sinv ^ 3
      let w₂ : PadicInt p := (x 2 * x 3 ^ 2 - 3 * x 3 * x 0 * x 1 - 2 * x 1 ^ 3) * sinv ^ 3
      have hy : (y : Padic p) = syzygyY xQ sQ := by
        show (((x 0 ^ 2 + x 1 * x 2) * sinv ^ 2 : PadicInt p) : Padic p) = _
        rw [hdiv]
        simp [syzygyY, xQ, sQ]
      have hz : (z : Padic p) = syzygyZ xQ sQ := by
        show (((x 1 ^ 2 + x 0 * x 3) * sinv ^ 2 : PadicInt p) : Padic p) = _
        rw [hdiv]
        simp [syzygyZ, xQ, sQ]
      have hr : (r : Padic p) = syzygyR xQ sQ := by
        show (((x 2 * x 3 - x 0 * x 1) * sinv ^ 2 : PadicInt p) : Padic p) = _
        rw [hdiv]
        simp [syzygyR, xQ, sQ]
      have hu₁ : (u₁ : Padic p) = syzygyU1 xQ sQ := by
        show (((z * x 2 + y * x 1) * sinv : PadicInt p) : Padic p) = _
        simp [syzygyU1, xQ, sQ, hy, hz, hsinv_coe, div_eq_mul_inv]
      have hu₂ : (u₂ : Padic p) = syzygyU2 xQ sQ := by
        show (((y * x 3 + z * x 0) * sinv : PadicInt p) : Padic p) = _
        simp [syzygyU2, xQ, sQ, hy, hz, hsinv_coe, div_eq_mul_inv]
      have hw₁ : (w₁ : Padic p) = syzygyW1 xQ sQ := by
        show (((x 2 ^ 2 * x 3 - 3 * x 2 * x 0 * x 1 - 2 * x 0 ^ 3) * sinv ^ 3 : PadicInt p) :
          Padic p) = _
        rw [hdiv]
        simp [syzygyW1, xQ, sQ, hcoe2, hcoe3]
      have hw₂ : (w₂ : Padic p) = syzygyW2 xQ sQ := by
        show (((x 2 * x 3 ^ 2 - 3 * x 3 * x 0 * x 1 - 2 * x 1 ^ 3) * sinv ^ 3 : PadicInt p) :
          Padic p) = _
        rw [hdiv]
        simp [syzygyW2, xQ, sQ, hcoe2, hcoe3]
      have hD_mem : D ∈ localFundDisc p := by
        simpa [localFundDisc, hp2] using hD_ndvd
      have hmem : ∀ a b : PadicInt p,
          (⟨(a : Padic p) / 2, (b : Padic p) / 2⟩ : localQuadAlg p D) ∈
            localMaxOrderSet p D := by
        intro a b
        have h := (((localOrder_mem_iff p D hD_mem).2.1.1 a b).1 hp2).1
        first
          | (simpa [localQuadGen, div_eq_mul_inv] using h)
          | (convert h using 1
             all_goals
               first
               | (ext <;> simp [localQuadGen, div_eq_mul_inv] <;> ring)
               | (ext <;> simp [localQuadGen, div_eq_mul_inv, hcoe2] <;> ring)
               | (simp [localQuadGen, div_eq_mul_inv] <;> ring)
               | (ext <;> simp [localQuadGen, div_eq_mul_inv] <;> ring_nf)
               | (ext <;> simp [localQuadGen, div_eq_mul_inv]))
      refine ⟨y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, hr, hD_eq, hu₁, hu₂, hw₁, hw₂, hD_mem,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [syzygyAlpha1]
        rw [← hu₁]
        exact hmem u₁ (x 0)
      · dsimp [syzygyAlpha2]
        rw [← hu₂]
        exact hmem u₂ (x 1)
      · dsimp [syzygyGamma, sQ]
        rw [← hr]
        simpa using hmem r (s : PadicInt p)
      · dsimp [syzygyBeta1]
        rw [← hw₁]
        exact hmem w₁ (x 2)
      · dsimp [syzygyBeta2]
        rw [← hw₂]
        exact hmem w₂ (x 3)
      · have hpad : padicValNat p s = 0 := by
          have hm := padicValNat.eq_zero_of_not_dvd hps
          simp [padicValNat, hm, hs_ne, if_neg]
        have hnot : ¬ (1 ≤ padicValNat p s) := by
          rw [hpad]
          intro h
          omega
        exact fun h => absurd h hnot
  have hDnum_coe : ∀ x : Fin 4 → PadicInt p,
      ((Dnum x : PadicInt p) : Padic p) = Dnum (fun i => (x i : Padic p)) := by
    intro x
    simp [Dnum, hcoe3, hcoe4, hcoe6]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext x
  have hfwd := (syzygy_forward (fun i => (x i : Padic p)) (s : Padic p) hsQ_ne).2.2.1
  constructor
  · rintro ⟨D, hD_eq, hD_ndvd⟩ hdvd
    have hDs : D * (s : PadicInt p) ^ 6 = Dnum x := by
      apply Subtype.ext
      change ((D * (s : PadicInt p) ^ 6 : PadicInt p) : Padic p) =
        ((Dnum x : PadicInt p) : Padic p)
      push_cast
      rw [hD_eq, hfwd, hDnum_coe]
    have hmul : Dnum x * sinv ^ 6 = D := by
      calc Dnum x * sinv ^ 6
          = (D * (s : PadicInt p) ^ 6) * sinv ^ 6 := by rw [hDs]
        _ = D * ((s : PadicInt p) * sinv) ^ 6 := by ring
        _ = D := by rw [hsinv_mul, one_pow, mul_one]
    apply hD_ndvd
    rw [← hmul]
    exact dvd_mul_of_dvd_left hdvd _
  · intro hDnum
    refine ⟨Dnum x * sinv ^ 6, ?_, ?_⟩
    · rw [hdiv, div_eq_iff (pow_ne_zero 6 hsQ_ne), hfwd, hDnum_coe]
    · intro hdvd
      have hmul : (Dnum x * sinv ^ 6) * (s : PadicInt p) ^ 6 = Dnum x := by
        calc (Dnum x * sinv ^ 6) * (s : PadicInt p) ^ 6
            = Dnum x * ((s : PadicInt p) * sinv) ^ 6 := by ring
          _ = Dnum x := by rw [hsinv_mul, one_pow, mul_one]
      apply hDnum
      rw [← hmul]
      exact dvd_mul_of_dvd_left hdvd _

end Cl3DhN2Lattice
end
