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
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem syzygy_forward {F : Type*} [Field F] [CharZero F]
    (x : Fin 4 → F) (s : F) (hs : s ≠ 0) :
    syzygyU1 x s = (x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3) / s ^ 3 ∧
    syzygyU2 x s = (x 0 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 3 + x 1 * x 2 * x 3) / s ^ 3 ∧
    syzygyD x s * s ^ 6 = Dnum x ∧
    syzygyAlpha1 x s * syzygyAlpha2 x s =
      (syzygyY x s * syzygyZ x s) • syzygyGamma x s ∧
    syzygyConj (syzygyAlpha1 x s) * syzygyGamma x s =
      syzygyY x s • syzygyAlpha2 x s ∧
    syzygyConj (syzygyAlpha2 x s) * syzygyGamma x s =
      syzygyZ x s • syzygyAlpha1 x s ∧
    syzygyAlpha1 x s * syzygyGamma x s = syzygyZ x s • syzygyBeta1 x s ∧
    syzygyAlpha2 x s * syzygyGamma x s = syzygyY x s • syzygyBeta2 x s ∧
    syzygyBeta1 x s * syzygyBeta2 x s = syzygyGamma x s ^ 3 ∧
    syzygyNorm (syzygyAlpha1 x s) = syzygyY x s ^ 2 * syzygyZ x s ∧
    syzygyNorm (syzygyAlpha2 x s) = syzygyY x s * syzygyZ x s ^ 2 ∧
    syzygyNorm (syzygyGamma x s) = syzygyY x s * syzygyZ x s ∧
    syzygyNorm (syzygyBeta1 x s) = syzygyY x s ^ 3 ∧
    syzygyNorm (syzygyBeta2 x s) = syzygyZ x s ^ 3 ∧
    syzygyZ x s * x 2 - syzygyY x s * x 1 = x 0 * syzygyR x s ∧
    syzygyY x s * x 3 - syzygyZ x s * x 0 = x 1 * syzygyR x s := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hy : syzygyY x s * s ^ 2 = x 0 ^ 2 + x 1 * x 2 := by
    unfold syzygyY; field_simp
  have hz : syzygyZ x s * s ^ 2 = x 1 ^ 2 + x 0 * x 3 := by
    unfold syzygyZ; field_simp
  have hr : syzygyR x s * s ^ 2 = x 2 * x 3 - x 0 * x 1 := by
    unfold syzygyR; field_simp
  have hD : syzygyD x s * s ^ 2 = 4 * syzygyY x s * syzygyZ x s - syzygyR x s ^ 2 := by
    unfold syzygyD; field_simp
  have hu1s : syzygyU1 x s * s = syzygyZ x s * x 2 + syzygyY x s * x 1 := by
    unfold syzygyU1; field_simp
  have hu2s : syzygyU2 x s * s = syzygyY x s * x 3 + syzygyZ x s * x 0 := by
    unfold syzygyU2; field_simp
  have hu1 : syzygyU1 x s =
      (x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3) / s ^ 3 := by
    unfold syzygyU1 syzygyY syzygyZ; field_simp; ring
  have hu2 : syzygyU2 x s =
      (x 0 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 3 + x 1 * x 2 * x 3) / s ^ 3 := by
    unfold syzygyU2 syzygyY syzygyZ; field_simp; ring
  have hDnum : syzygyD x s * s ^ 6 = Dnum x := by
    unfold syzygyD syzygyY syzygyZ syzygyR Dnum; field_simp; ring
  have hrel1 : syzygyZ x s * x 2 - syzygyY x s * x 1 = x 0 * syzygyR x s := by
    unfold syzygyY syzygyZ syzygyR; field_simp; ring
  have hrel2 : syzygyY x s * x 3 - syzygyZ x s * x 0 = x 1 * syzygyR x s := by
    unfold syzygyY syzygyZ syzygyR; field_simp; ring
  have hw1s : syzygyW1 x s * s = x 2 * syzygyR x s - 2 * syzygyY x s * x 0 := by
    unfold syzygyW1 syzygyR syzygyY; field_simp; ring
  have hw2s : syzygyW2 x s * s = x 3 * syzygyR x s - 2 * syzygyZ x s * x 1 := by
    unfold syzygyW2 syzygyR syzygyZ; field_simp; ring
  have haux : syzygyY x s * x 0 * x 3 + syzygyZ x s * x 1 * x 2 =
      syzygyY x s * syzygyZ x s * s ^ 2 + x 0 * x 1 * syzygyR x s := by
    linear_combination x 0 * hrel2 - syzygyZ x s * hy
  refine ⟨hu1, hu2, hDnum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel1, hrel2⟩
  · -- α₁ * α₂ = (y * z) • γ
    ext <;> simp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, zero_mul, add_zero]
    · have h : (syzygyU1 x s * s) * (syzygyU2 x s * s) - (syzygyD x s * s ^ 2) * x 0 * x 1 =
          2 * syzygyY x s * syzygyZ x s * syzygyR x s * s ^ 2 := by
        rw [hu1s, hu2s, hD]
        have ht1 : syzygyZ x s * x 2 = syzygyY x s * x 1 + x 0 * syzygyR x s := by
          linear_combination hrel1
        have ht2 : syzygyY x s * x 3 = syzygyZ x s * x 0 + x 1 * syzygyR x s := by
          linear_combination hrel2
        rw [ht1, ht2]
        linear_combination -2 * syzygyR x s * x 0 * hrel2 - 2 * syzygyR x s * syzygyY x s * hz
      have h' : syzygyU1 x s * syzygyU2 x s - syzygyD x s * x 0 * x 1 =
          2 * syzygyY x s * syzygyZ x s * syzygyR x s :=
        mul_right_cancel₀ hs2 (by linear_combination h)
      linear_combination h' / 4
    · have h : (syzygyU1 x s * s) * x 1 + x 0 * (syzygyU2 x s * s) =
          2 * syzygyY x s * syzygyZ x s * s ^ 2 := by
        rw [hu1s, hu2s]
        linear_combination -syzygyZ x s * hy - syzygyY x s * hz
      have h' : syzygyU1 x s * x 1 + x 0 * syzygyU2 x s = 2 * syzygyY x s * syzygyZ x s * s :=
        mul_right_cancel₀ hs (by linear_combination h)
      linear_combination h' / 4
  · -- conj α₁ * γ = y • α₂
    ext <;> simp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyConj,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, zero_mul, add_zero]
    · have h : (syzygyU1 x s * s) * syzygyR x s + (syzygyD x s * s ^ 2) * x 0 =
          2 * syzygyY x s * (syzygyU2 x s * s) := by
        rw [hu1s, hu2s, hD]
        linear_combination syzygyR x s * hrel1 - 2 * syzygyY x s * hrel2
      have h' : syzygyU1 x s * syzygyR x s + syzygyD x s * x 0 * s =
          2 * syzygyY x s * syzygyU2 x s :=
        mul_right_cancel₀ hs (by linear_combination h)
      linear_combination h' / 4
    · have h : syzygyU1 x s * s - x 0 * syzygyR x s = 2 * syzygyY x s * x 1 := by
        rw [hu1s]
        linear_combination hrel1
      linear_combination h / 4
  · -- conj α₂ * γ = z • α₁
    ext <;> simp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyConj,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, zero_mul, add_zero]
    · have h : (syzygyU2 x s * s) * syzygyR x s + (syzygyD x s * s ^ 2) * x 1 =
          2 * syzygyZ x s * (syzygyU1 x s * s) := by
        rw [hu1s, hu2s, hD]
        linear_combination syzygyR x s * hrel2 - 2 * syzygyZ x s * hrel1
      have h' : syzygyU2 x s * syzygyR x s + syzygyD x s * x 1 * s =
          2 * syzygyZ x s * syzygyU1 x s :=
        mul_right_cancel₀ hs (by linear_combination h)
      linear_combination h' / 4
    · have h : syzygyU2 x s * s - x 1 * syzygyR x s = 2 * syzygyZ x s * x 0 := by
        rw [hu2s]
        linear_combination hrel2
      linear_combination h / 4
  · -- α₁ * γ = z • β₁
    ext <;> simp only [syzygyAlpha1, syzygyBeta1, syzygyGamma,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, zero_mul, add_zero]
    · have h : (syzygyU1 x s * s) * syzygyR x s - (syzygyD x s * s ^ 2) * x 0 =
          2 * syzygyZ x s * (syzygyW1 x s * s) := by
        rw [hu1s, hw1s, hD]
        linear_combination -syzygyR x s * hrel1
      have h' : syzygyU1 x s * syzygyR x s - syzygyD x s * x 0 * s =
          2 * syzygyZ x s * syzygyW1 x s :=
        mul_right_cancel₀ hs (by linear_combination h)
      linear_combination h' / 4
    · have h : syzygyU1 x s * s + x 0 * syzygyR x s = 2 * syzygyZ x s * x 2 := by
        rw [hu1s]
        linear_combination -hrel1
      linear_combination h / 4
  · -- α₂ * γ = y • β₂
    ext <;> simp only [syzygyAlpha2, syzygyBeta2, syzygyGamma,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul, zero_mul, add_zero]
    · have h : (syzygyU2 x s * s) * syzygyR x s - (syzygyD x s * s ^ 2) * x 1 =
          2 * syzygyY x s * (syzygyW2 x s * s) := by
        rw [hu2s, hw2s, hD]
        linear_combination -syzygyR x s * hrel2
      have h' : syzygyU2 x s * syzygyR x s - syzygyD x s * x 1 * s =
          2 * syzygyY x s * syzygyW2 x s :=
        mul_right_cancel₀ hs (by linear_combination h)
      linear_combination h' / 4
    · have h : syzygyU2 x s * s + x 1 * syzygyR x s = 2 * syzygyY x s * x 3 := by
        rw [hu2s]
        linear_combination -hrel2
      linear_combination h / 4
  · -- β₁ * β₂ = γ ^ 3
    ext <;> simp only [syzygyBeta1, syzygyBeta2, syzygyGamma, pow_succ, pow_zero, one_mul,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    · have h : 2 * ((syzygyW1 x s * s) * (syzygyW2 x s * s) - (syzygyD x s * s ^ 2) * x 2 * x 3) =
          (syzygyR x s ^ 3 - 3 * syzygyR x s * (syzygyD x s * s ^ 2)) * s ^ 2 := by
        rw [hw1s, hw2s, hD]
        linear_combination (-4 * syzygyR x s ^ 2 + 8 * syzygyY x s * syzygyZ x s) * hr -
          4 * syzygyR x s * haux
      have h' : 2 * (syzygyW1 x s * syzygyW2 x s - syzygyD x s * x 2 * x 3) =
          syzygyR x s ^ 3 - 3 * syzygyR x s * syzygyD x s * s ^ 2 :=
        mul_right_cancel₀ hs2 (by linear_combination h)
      linear_combination h' / 8
    · have h : 2 * ((syzygyW1 x s * s) * x 3 + x 2 * (syzygyW2 x s * s)) =
          (3 * syzygyR x s ^ 2 - syzygyD x s * s ^ 2) * s ^ 2 := by
        rw [hw1s, hw2s, hD]
        linear_combination -4 * syzygyR x s * hr - 4 * haux
      have h' : 2 * (syzygyW1 x s * x 3 + x 2 * syzygyW2 x s) =
          3 * syzygyR x s ^ 2 * s - syzygyD x s * s ^ 3 :=
        mul_right_cancel₀ hs (by linear_combination h)
      linear_combination h' / 8
  · -- N(α₁) = y² z
    simp only [syzygyNorm, syzygyConj, syzygyAlpha1, QuadraticAlgebra.re_mul]
    have h : (syzygyU1 x s * s) ^ 2 + (syzygyD x s * s ^ 2) * x 0 ^ 2 =
        4 * syzygyY x s ^ 2 * syzygyZ x s * s ^ 2 := by
      rw [hu1s, hD]
      linear_combination (syzygyZ x s * x 2 - syzygyY x s * x 1 + x 0 * syzygyR x s) * hrel1 -
        4 * syzygyY x s * syzygyZ x s * hy
    have h' : syzygyU1 x s ^ 2 + syzygyD x s * x 0 ^ 2 = 4 * syzygyY x s ^ 2 * syzygyZ x s :=
      mul_right_cancel₀ hs2 (by linear_combination h)
    linear_combination h' / 4
  · -- N(α₂) = y z²
    simp only [syzygyNorm, syzygyConj, syzygyAlpha2, QuadraticAlgebra.re_mul]
    have h : (syzygyU2 x s * s) ^ 2 + (syzygyD x s * s ^ 2) * x 1 ^ 2 =
        4 * syzygyY x s * syzygyZ x s ^ 2 * s ^ 2 := by
      rw [hu2s, hD]
      linear_combination (syzygyY x s * x 3 - syzygyZ x s * x 0 + x 1 * syzygyR x s) * hrel2 -
        4 * syzygyY x s * syzygyZ x s * hz
    have h' : syzygyU2 x s ^ 2 + syzygyD x s * x 1 ^ 2 = 4 * syzygyY x s * syzygyZ x s ^ 2 :=
      mul_right_cancel₀ hs2 (by linear_combination h)
    linear_combination h' / 4
  · -- N(γ) = y z
    simp only [syzygyNorm, syzygyConj, syzygyGamma, QuadraticAlgebra.re_mul]
    linear_combination hD / 4
  · -- N(β₁) = y³
    simp only [syzygyNorm, syzygyConj, syzygyBeta1, QuadraticAlgebra.re_mul]
    have h : (syzygyW1 x s * s) ^ 2 + (syzygyD x s * s ^ 2) * x 2 ^ 2 =
        4 * syzygyY x s ^ 3 * s ^ 2 := by
      rw [hw1s, hD]
      linear_combination 4 * syzygyY x s * x 2 * hrel1 - 4 * syzygyY x s ^ 2 * hy
    have h' : syzygyW1 x s ^ 2 + syzygyD x s * x 2 ^ 2 = 4 * syzygyY x s ^ 3 :=
      mul_right_cancel₀ hs2 (by linear_combination h)
    linear_combination h' / 4
  · -- N(β₂) = z³
    simp only [syzygyNorm, syzygyConj, syzygyBeta2, QuadraticAlgebra.re_mul]
    have h : (syzygyW2 x s * s) ^ 2 + (syzygyD x s * s ^ 2) * x 3 ^ 2 =
        4 * syzygyZ x s ^ 3 * s ^ 2 := by
      rw [hw2s, hD]
      linear_combination 4 * syzygyZ x s * x 3 * hrel2 - 4 * syzygyZ x s ^ 2 * hz
    have h' : syzygyW2 x s ^ 2 + syzygyD x s * x 3 ^ 2 = 4 * syzygyZ x s ^ 3 :=
      mul_right_cancel₀ hs2 (by linear_combination h)
    linear_combination h' / 4

end Cl3DhN2Lattice
end
