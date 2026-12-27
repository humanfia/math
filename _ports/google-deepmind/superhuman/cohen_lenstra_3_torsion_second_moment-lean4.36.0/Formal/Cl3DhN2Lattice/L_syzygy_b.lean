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
import Formal.Cl3DhN2Lattice.L_syzygy_a

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem syzygy_converse {F : Type*} [Field F] [CharZero F]
    (y z r D u₁ u₂ w₁ w₂ : F) (x : Fin 4 → F) (s : F)
    (hne : y * z * s * x 0 ≠ 0)
    (h1 : syzygyConj (⟨u₁ / 2, x 0 / 2⟩ : SyzygyAlgebra D) * (⟨r / 2, s / 2⟩ : SyzygyAlgebra D) =
      y • (⟨u₂ / 2, x 1 / 2⟩ : SyzygyAlgebra D))
    (h2 : syzygyConj (⟨u₂ / 2, x 1 / 2⟩ : SyzygyAlgebra D) * (⟨r / 2, s / 2⟩ : SyzygyAlgebra D) =
      z • (⟨u₁ / 2, x 0 / 2⟩ : SyzygyAlgebra D))
    (h3 : (⟨u₁ / 2, x 0 / 2⟩ : SyzygyAlgebra D) * (⟨r / 2, s / 2⟩ : SyzygyAlgebra D) =
      z • (⟨w₁ / 2, x 2 / 2⟩ : SyzygyAlgebra D))
    (h4 : (⟨u₂ / 2, x 1 / 2⟩ : SyzygyAlgebra D) * (⟨r / 2, s / 2⟩ : SyzygyAlgebra D) =
      y • (⟨w₂ / 2, x 3 / 2⟩ : SyzygyAlgebra D))
    (h5 : syzygyNorm (⟨r / 2, s / 2⟩ : SyzygyAlgebra D) = y * z)
    (h6 : syzygyNorm (⟨u₁ / 2, x 0 / 2⟩ : SyzygyAlgebra D) = y ^ 2 * z)
    (h7 : syzygyNorm (⟨u₂ / 2, x 1 / 2⟩ : SyzygyAlgebra D) = y * z ^ 2) :
    y = syzygyY x s ∧ z = syzygyZ x s ∧ r = syzygyR x s ∧ D = syzygyD x s ∧
      u₁ = syzygyU1 x s ∧ u₂ = syzygyU2 x s ∧ w₁ = syzygyW1 x s ∧ w₂ = syzygyW2 x s := by
  have hy : y ≠ 0 := by intro h; apply hne; simp [h]
  have hz : z ≠ 0 := by intro h; apply hne; simp [h]
  have hs : s ≠ 0 := by intro h; apply hne; simp [h]
  have hv1 : x 0 ≠ 0 := by intro h; apply hne; simp [h]
  have h4yz : (4 : F) * y * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hy) hz
  have h1_im := congrArg QuadraticAlgebra.im h1
  have h2_im := congrArg QuadraticAlgebra.im h2
  have h3_im := congrArg QuadraticAlgebra.im h3
  have h4_im := congrArg QuadraticAlgebra.im h4
  simp [syzygyConj] at h1_im h2_im h3_im h4_im
  simp [syzygyNorm, syzygyConj] at h5 h6 h7
  have hu1s : u₁ * s = z * x 2 + y * x 1 := by
    linear_combination 2 * h3_im + 2 * h1_im
  have hv1r : x 0 * r = z * x 2 - y * x 1 := by
    linear_combination 2 * h3_im - 2 * h1_im
  have hu2s : u₂ * s = y * x 3 + z * x 0 := by
    linear_combination 2 * h4_im + 2 * h2_im
  have hv2r : x 1 * r = y * x 3 - z * x 0 := by
    linear_combination 2 * h4_im - 2 * h2_im
  have hn5 : r ^ 2 + D * s ^ 2 = 4 * y * z := by
    linear_combination 4 * h5
  have hn6 : u₁ ^ 2 + D * x 0 ^ 2 = 4 * y ^ 2 * z := by
    linear_combination 4 * h6
  have hn7 : u₂ ^ 2 + D * x 1 ^ 2 = 4 * y * z ^ 2 := by
    linear_combination 4 * h7
  have hysq : y * s ^ 2 = x 0 ^ 2 + x 1 * x 2 := by
    apply mul_left_cancel₀ h4yz
    linear_combination -s ^ 2 * hn6 + x 0 ^ 2 * hn5 +
      (u₁ * s + z * x 2 + y * x 1) * hu1s - (x 0 * r + z * x 2 - y * x 1) * hv1r
  have hy_eq : y = syzygyY x s := by
    rw [syzygyY, eq_div_iff (pow_ne_zero 2 hs)]
    exact hysq
  have hzsq : z * s ^ 2 = x 1 ^ 2 + x 0 * x 3 := by
    apply mul_left_cancel₀ h4yz
    linear_combination -s ^ 2 * hn7 + x 1 ^ 2 * hn5 +
      (u₂ * s + y * x 3 + z * x 0) * hu2s - (x 1 * r + y * x 3 - z * x 0) * hv2r
  have hz_eq : z = syzygyZ x s := by
    rw [syzygyZ, eq_div_iff (pow_ne_zero 2 hs)]
    exact hzsq
  have hrsq : r * s ^ 2 = x 2 * x 3 - x 0 * x 1 := by
    apply mul_left_cancel₀ hv1
    linear_combination s ^ 2 * hv1r + x 2 * hzsq - x 1 * hysq
  have hr_eq : r = syzygyR x s := by
    rw [syzygyR, eq_div_iff (pow_ne_zero 2 hs)]
    exact hrsq
  have hD_eq : D = syzygyD x s := by
    rw [syzygyD, eq_div_iff (pow_ne_zero 2 hs), ← hy_eq, ← hz_eq, ← hr_eq]
    linear_combination hn5
  have hu1_eq : u₁ = syzygyU1 x s := by
    rw [syzygyU1, eq_div_iff hs, ← hy_eq, ← hz_eq]
    exact hu1s
  have hu2_eq : u₂ = syzygyU2 x s := by
    rw [syzygyU2, eq_div_iff hs, ← hy_eq, ← hz_eq]
    exact hu2s
  obtain ⟨_, _, _, _, _, _, hf7, hf8, _⟩ := syzygy_forward x s hs
  have h3_re : u₁ * r - D * x 0 * s = 2 * z * w₁ := by
    have := congrArg QuadraticAlgebra.re h3
    simp at this
    linear_combination 4 * this
  have hf7_re : syzygyU1 x s * syzygyR x s - syzygyD x s * x 0 * s =
      2 * syzygyZ x s * syzygyW1 x s := by
    have := congrArg QuadraticAlgebra.re hf7
    simp [syzygyAlpha1, syzygyGamma, syzygyBeta1] at this
    linear_combination 4 * this
  have hw1_eq : w₁ = syzygyW1 x s := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hz)
    rw [← h3_re, hu1_eq, hr_eq, hD_eq, hf7_re, ← hz_eq]
  have h4_re : u₂ * r - D * x 1 * s = 2 * y * w₂ := by
    have := congrArg QuadraticAlgebra.re h4
    simp at this
    linear_combination 4 * this
  have hf8_re : syzygyU2 x s * syzygyR x s - syzygyD x s * x 1 * s =
      2 * syzygyY x s * syzygyW2 x s := by
    have := congrArg QuadraticAlgebra.re hf8
    simp [syzygyAlpha2, syzygyGamma, syzygyBeta2] at this
    linear_combination 4 * this
  have hw2_eq : w₂ = syzygyW2 x s := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hy)
    rw [← h4_re, hu2_eq, hr_eq, hD_eq, hf8_re, ← hy_eq]
  exact ⟨hy_eq, hz_eq, hr_eq, hD_eq, hu1_eq, hu2_eq, hw1_eq, hw2_eq⟩

end Cl3DhN2Lattice
end
