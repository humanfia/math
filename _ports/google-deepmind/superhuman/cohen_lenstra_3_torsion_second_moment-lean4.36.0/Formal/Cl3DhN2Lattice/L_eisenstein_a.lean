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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_eisenstein_inv

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private theorem complex_norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = w.re ^ 2 + w.im ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have h_star : star w * w = (r : ℂ) := by
    apply Complex.ext
    · simp; rw [hr]; ring
    · simp <;> ring
  have h_norm : ‖star w * w‖ = ‖(r : ℂ)‖ := congrArg norm h_star
  simp [abs_of_nonneg hr0] at h_norm
  nlinarith [hr, h_norm]

theorem eisenstein_eq_zero_of_ge {T : ℝ} {z : UpperHalfPlane}
    (hT : 4 ≤ T) (hz : z ∈ fundDom) :
    (2 * T ≤ z.im → eisenstein T z = 0) ∧
    psiT T z.im = 0 ∧
    (∀ (m : ℕ) (n : ℤ), 1 ≤ m → Nat.Coprime m n.natAbs →
      psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2) ≠ 0 →
      (m : ℝ) < Real.sqrt (2 * T / z.im)) := by
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have hy_pos : 0 < z.im := z.im_pos
  have hy_ne : z.im ≠ 0 := ne_of_gt hy_pos
  obtain ⟨_, _, _, _, _, hpsiT⟩ := psi_integral_eq
  have hpsiT_supp : ∀ u : ℝ, u ∉ Set.Ioo (1 / (2 * T)) (2 / T) → psiT T u = 0 :=
    (hpsiT T hT_pos).2
  have h_psi_im : psiT T z.im = 0 := by
    obtain ⟨hz_re, hz_norm⟩ := hz
    rw [abs_le] at hz_re
    have hz_im_gt : 1 / 2 < z.im := by
      nlinarith [hz_re.1, hz_re.2, hz_norm, hy_pos]
    have h_eq_2T : 2 / T * T = 2 := by field_simp <;> ring
    have h2T_le : 2 / T ≤ 1 / 2 := by nlinarith [h_eq_2T, hT]
    apply hpsiT_supp
    intro hmem
    linarith [hmem.2]
  have h_summand : ∀ (m : ℕ) (n : ℤ), 1 ≤ m → Nat.Coprime m n.natAbs →
      psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2) ≠ 0 →
      (m : ℝ) < Real.sqrt (2 * T / z.im) := by
    intro m n hm _hcop hne
    set w : ℂ := (m : ℂ) * (z : ℂ) + (n : ℂ)
    have hw_im : w.im = (m : ℝ) * z.im := by simp [w]
    have hw_norm : ((m : ℝ) * z.im) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [complex_norm_sq_eq w, hw_im]
      nlinarith [sq_nonneg w.re]
    have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hw_pos : 0 < ‖w‖ ^ 2 := by
      have : 0 < ((m : ℝ) * z.im) ^ 2 := by positivity
      linarith
    have hw_ne : ‖w‖ ≠ 0 := by
      intro h0
      simp [h0] at hw_pos
    have hu_mem : z.im / ‖w‖ ^ 2 ∈ Set.Ioo (1 / (2 * T)) (2 / T) := by
      by_contra hnot
      exact hne (hpsiT_supp _ hnot)
    have hu_gt : 1 / (2 * T) < z.im / ‖w‖ ^ 2 := hu_mem.1
    have h_prod_pos : 0 < (2 * T) * ‖w‖ ^ 2 := by positivity
    have h_mul := mul_lt_mul_of_pos_right hu_gt h_prod_pos
    have h_lhs : 1 / (2 * T) * ((2 * T) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
      field_simp <;> ring
    have h_rhs : z.im / ‖w‖ ^ 2 * ((2 * T) * ‖w‖ ^ 2) = 2 * T * z.im := by
      field_simp <;> ring
    rw [h_lhs, h_rhs] at h_mul
    have h_my_sq : ((m : ℝ) * z.im) ^ 2 < 2 * T * z.im := lt_of_le_of_lt hw_norm h_mul
    have h_my : (m : ℝ) ^ 2 * z.im < 2 * T := by nlinarith
    have h_div_eq : 2 * T / z.im * z.im = 2 * T := by
      field_simp <;> ring
    have h_msq : (m : ℝ) ^ 2 < 2 * T / z.im := by nlinarith
    have h_sq_sqrt : Real.sqrt (2 * T / z.im) ^ 2 = 2 * T / z.im :=
      Real.sq_sqrt (by positivity)
    have h_sqrt_nn : 0 ≤ Real.sqrt (2 * T / z.im) := Real.sqrt_nonneg _
    nlinarith
  have h_vanish : 2 * T ≤ z.im → eisenstein T z = 0 := by
    intro hy
    have h_div_eq : 2 * T / z.im * z.im = 2 * T := by
      field_simp <;> ring
    have h_div_le : 2 * T / z.im ≤ 1 := by nlinarith
    have h_sq_sqrt : Real.sqrt (2 * T / z.im) ^ 2 = 2 * T / z.im :=
      Real.sq_sqrt (by positivity)
    unfold eisenstein
    rw [h_psi_im, zero_add]
    have h_outer : ∀ m : ℕ,
        (if 1 ≤ m then
          (∑' n : ℤ, if Nat.Coprime m n.natAbs then
            psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2)
          else 0)
        else 0) = 0 := by
      intro m
      split_ifs with hm
      · have h_inner : ∀ n : ℤ,
            (if Nat.Coprime m n.natAbs then
              psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2)
            else 0) = 0 := by
          intro n
          split_ifs with hcop
          · by_contra hne
            have hlt := h_summand m n hm hcop hne
            have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have hs_gt : 1 < Real.sqrt (2 * T / z.im) := lt_of_le_of_lt hm_cast hlt
            nlinarith
          · rfl
        simp only [h_inner, tsum_zero]
      · rfl
    simp only [h_outer, tsum_zero]
  exact ⟨h_vanish, h_psi_im, h_summand⟩

end Cl3DhN2Lattice
end
