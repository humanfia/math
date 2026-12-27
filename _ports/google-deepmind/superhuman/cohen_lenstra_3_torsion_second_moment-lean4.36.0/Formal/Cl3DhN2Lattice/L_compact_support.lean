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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma syzygyNorm_im_sq_le {D : ℝ} (u v rhs : ℝ)
    (h : syzygyNorm (⟨u / 2, v / 2⟩ : SyzygyAlgebra D) = rhs) :
    D * v ^ 2 ≤ 4 * rhs := by
  have hnorm : syzygyNorm (⟨u / 2, v / 2⟩ : SyzygyAlgebra D) = (u ^ 2 + D * v ^ 2) / 4 := by
    simp [syzygyNorm, syzygyConj]
    ring
  rw [hnorm] at h
  linarith [sq_nonneg u]

theorem rescaledWeight_support_bound
    (X T : ℝ) (s : ℕ) (η : ℝ → ℝ)
    (hX : 0 < X) (hT : 0 < T) (hs : 1 ≤ s)
    (hη_nonneg : ∀ u : ℝ, 0 ≤ η u)
    (hη_supp : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0) :
    (∀ V : Fin 4 → ℝ,
      rescaledWeight (T / (s : ℝ)) η V =
        T ^ 2 * archWeight X T s η (((s : ℝ) ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) • V)) ∧
    (2 * T ≤ (s : ℝ) → archWeight X T s η = 0) ∧
    (∀ V : Fin 4 → ℝ, rescaledWeight (T / (s : ℝ)) η V ≠ 0 →
      ‖V‖ < 3 * (T / (s : ℝ)) ^ (3 / 2 : ℝ)) ∧
    (∀ x : Fin 4 → ℝ, archWeight X T s η x ≠ 0 →
      ‖x‖ < 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hsX_pos : 0 < (s : ℝ) * Real.sqrt X := mul_pos hs_pos hsqrtX_pos
  let c : ℝ := (s : ℝ) ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hs32_sq : ((s : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (s : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((s : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hs_pos.le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hX14_sq : (X ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt X := by
    rw [← Real.rpow_natCast (X ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hX.le, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hc_sq : c ^ 2 = (s : ℝ) ^ 3 * Real.sqrt X := by
    dsimp only [c]
    rw [mul_pow, hs32_sq, hX14_sq]
  have hpart1 : ∀ V : Fin 4 → ℝ,
      rescaledWeight (T / (s : ℝ)) η V =
        T ^ 2 * archWeight X T s η (c • V) := by
    intro V
    have hsyzY : syzygyY (c • V) (s : ℝ) = (s : ℝ) * Real.sqrt X * tildeY V := by
      simp only [syzygyY, tildeY, Pi.smul_apply, smul_eq_mul]
      have hnum : (c * V 0) ^ 2 + c * V 1 * (c * V 2) = c ^ 2 * (V 0 ^ 2 + V 1 * V 2) := by ring
      rw [hnum, hc_sq]
      field_simp <;> ring
    have hsyzZ : syzygyZ (c • V) (s : ℝ) = (s : ℝ) * Real.sqrt X * tildeZ V := by
      simp only [syzygyZ, tildeZ, Pi.smul_apply, smul_eq_mul]
      have hnum : (c * V 1) ^ 2 + c * V 0 * (c * V 3) = c ^ 2 * (V 1 ^ 2 + V 0 * V 3) := by ring
      rw [hnum, hc_sq]
      field_simp <;> ring
    have hsyzR : syzygyR (c • V) (s : ℝ) = (s : ℝ) * Real.sqrt X * tildeR V := by
      simp only [syzygyR, tildeR, Pi.smul_apply, smul_eq_mul]
      have hnum : c * V 2 * (c * V 3) - c * V 0 * (c * V 1) =
          c ^ 2 * (V 2 * V 3 - V 0 * V 1) := by ring
      rw [hnum, hc_sq]
      field_simp <;> ring
    have hsyzD : syzygyD (c • V) (s : ℝ) = X * tildeD V := by
      simp only [syzygyD, tildeD, hsyzY, hsyzZ, hsyzR]
      have hnum : 4 * ((s : ℝ) * Real.sqrt X * tildeY V) * ((s : ℝ) * Real.sqrt X * tildeZ V) -
          ((s : ℝ) * Real.sqrt X * tildeR V) ^ 2 =
          (s : ℝ) ^ 2 * Real.sqrt X ^ 2 * (4 * tildeY V * tildeZ V - tildeR V ^ 2) := by ring
      rw [hnum, Real.sq_sqrt hX.le]
      field_simp <;> ring
    have hcond :
        (0 < (s : ℝ) * Real.sqrt X * tildeY V ∧
          0 < (s : ℝ) * Real.sqrt X * tildeZ V ∧
          0 < X * tildeD V) ↔
        (0 < tildeY V ∧ 0 < tildeZ V ∧ 0 < tildeD V) := by
      rw [mul_pos_iff_of_pos_left hsX_pos, mul_pos_iff_of_pos_left hsX_pos,
        mul_pos_iff_of_pos_left hX]
    simp only [rescaledWeight, archWeight, hsyzY, hsyzZ, hsyzD]
    by_cases hpos : 0 < tildeY V ∧ 0 < tildeZ V ∧ 0 < tildeD V
    · rcases hpos with ⟨hy, hz, hD⟩
      have hpos' : 0 < (s : ℝ) * Real.sqrt X * tildeY V ∧
          0 < (s : ℝ) * Real.sqrt X * tildeZ V ∧ 0 < X * tildeD V :=
        hcond.mpr ⟨hy, hz, hD⟩
      rw [if_pos ⟨hy, hz, hD⟩, if_pos hpos']
      simp only [psiT]
      rw [mul_div_cancel_left₀ _ hX.ne', Real.sqrt_mul hX.le]
      have hargY : T * (Real.sqrt X * Real.sqrt (tildeD V) /
          (2 * ((s : ℝ) * Real.sqrt X * tildeY V))) =
          T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeY V) := by
        field_simp <;> ring
      have hargZ : T * (Real.sqrt X * Real.sqrt (tildeD V) /
          (2 * ((s : ℝ) * Real.sqrt X * tildeZ V))) =
          T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeZ V) := by
        field_simp <;> ring
      rw [hargY, hargZ]
      field_simp <;> ring
    · have hpos' : ¬ (0 < (s : ℝ) * Real.sqrt X * tildeY V ∧
          0 < (s : ℝ) * Real.sqrt X * tildeZ V ∧ 0 < X * tildeD V) :=
        fun h => hpos (hcond.mp h)
      rw [if_neg hpos, if_neg hpos', mul_zero]
  have hpsi_mem : ∀ u : ℝ, psi u ≠ 0 → 1 / 2 < u ∧ u < 2 := by
    intro u hu
    have hmem : u ∈ Set.Icc (3 / 4 : ℝ) (7 / 4) :=
      psi_integral_eq.2.1.1 (subset_tsupport psi hu)
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hrescaled_ne : ∀ V : Fin 4 → ℝ, rescaledWeight (T / (s : ℝ)) η V ≠ 0 →
      0 < tildeY V ∧ 0 < tildeZ V ∧ 0 < tildeD V ∧ tildeD V ≤ 2 ∧
      tildeY V < T / (s : ℝ) * Real.sqrt (tildeD V) ∧
      tildeZ V < T / (s : ℝ) * Real.sqrt (tildeD V) ∧
      1 / 2 < T / (s : ℝ) := by
    intro V hV
    simp only [rescaledWeight] at hV
    by_cases hpos : 0 < tildeY V ∧ 0 < tildeZ V ∧ 0 < tildeD V
    · rw [if_pos hpos] at hV
      rcases hpos with ⟨hy, hz, hD⟩
      have h12 : η (tildeD V) * psi (T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeY V)) ≠ 0 :=
        left_ne_zero_of_mul hV
      have hη_ne : η (tildeD V) ≠ 0 := left_ne_zero_of_mul h12
      have hψ1_ne : psi (T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeY V)) ≠ 0 :=
        right_ne_zero_of_mul h12
      have hψ2_ne : psi (T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeZ V)) ≠ 0 :=
        right_ne_zero_of_mul hV
      have hD_mem : tildeD V ∈ Set.Ioc (0 : ℝ) 2 := by
        by_contra h
        exact hη_ne (hη_supp _ h)
      have ha : 1 / 2 < T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeY V) :=
        (hpsi_mem _ hψ1_ne).1
      have hb : 1 / 2 < T / (s : ℝ) * Real.sqrt (tildeD V) / (2 * tildeZ V) :=
        (hpsi_mem _ hψ2_ne).1
      have hy_lt : tildeY V < T / (s : ℝ) * Real.sqrt (tildeD V) := by
        rw [lt_div_iff₀ (by positivity)] at ha
        linarith
      have hz_lt : tildeZ V < T / (s : ℝ) * Real.sqrt (tildeD V) := by
        rw [lt_div_iff₀ (by positivity)] at hb
        linarith
      have hR_gt : 1 / 2 < T / (s : ℝ) := by
        have hR_pos : 0 < T / (s : ℝ) := div_pos hT hs_pos
        have hD_le_4yz : tildeD V ≤ 4 * tildeY V * tildeZ V := by
          unfold tildeD
          linarith [sq_nonneg (tildeR V)]
        have hprod : 1 * (tildeY V * tildeZ V) <
            (4 * (T / (s : ℝ)) ^ 2) * (tildeY V * tildeZ V) := by
          calc 1 * (tildeY V * tildeZ V)
              = tildeY V * tildeZ V := one_mul _
            _ < (T / (s : ℝ) * Real.sqrt (tildeD V)) * tildeZ V :=
                mul_lt_mul_of_pos_right hy_lt hz
            _ < (T / (s : ℝ) * Real.sqrt (tildeD V)) * (T / (s : ℝ) * Real.sqrt (tildeD V)) :=
                mul_lt_mul_of_pos_left hz_lt (by positivity)
            _ = (T / (s : ℝ)) ^ 2 * Real.sqrt (tildeD V) ^ 2 := by ring
            _ = (T / (s : ℝ)) ^ 2 * tildeD V := by rw [Real.sq_sqrt hD.le]
            _ ≤ (T / (s : ℝ)) ^ 2 * (4 * tildeY V * tildeZ V) :=
                mul_le_mul_of_nonneg_left hD_le_4yz (sq_nonneg _)
            _ = (4 * (T / (s : ℝ)) ^ 2) * (tildeY V * tildeZ V) := by ring
        have h4R2 : 1 < 4 * (T / (s : ℝ)) ^ 2 :=
          lt_of_mul_lt_mul_right hprod (mul_pos hy hz).le
        nlinarith
      exact ⟨hy, hz, hD, hD_mem.2, hy_lt, hz_lt, hR_gt⟩
    · rw [if_neg hpos] at hV
      exact absurd rfl hV
  have hpart2 : 2 * T ≤ (s : ℝ) → archWeight X T s η = 0 := by
    intro hle
    funext x
    rw [Pi.zero_apply]
    by_contra hx
    let V : Fin 4 → ℝ := c⁻¹ • x
    have hV_eq : c • V = x := smul_inv_smul₀ hc_pos.ne' x
    have hres_ne : rescaledWeight (T / (s : ℝ)) η V ≠ 0 := by
      rw [hpart1 V, hV_eq]
      exact mul_ne_zero (pow_ne_zero 2 hT.ne') hx
    have hR_gt : 1 / 2 < T / (s : ℝ) := (hrescaled_ne V hres_ne).2.2.2.2.2.2
    rw [lt_div_iff₀ hs_pos] at hR_gt
    linarith
  have hpart3 : ∀ V : Fin 4 → ℝ, rescaledWeight (T / (s : ℝ)) η V ≠ 0 →
      ‖V‖ < 3 * (T / (s : ℝ)) ^ (3 / 2 : ℝ) := by
    intro V hV
    rcases hrescaled_ne V hV with ⟨hy, hz, hD, hD_le, hy_lt, hz_lt, _⟩
    let R : ℝ := T / (s : ℝ)
    have hR_pos : 0 < R := div_pos hT hs_pos
    have hbound_pos : 0 < 3 * R ^ (3 / 2 : ℝ) := by positivity
    rw [pi_norm_lt_iff hbound_pos]
    let M : ℝ := max (tildeY V) (tildeZ V)
    have hM_pos : 0 < M := lt_max_of_lt_left hy
    have hyM : tildeY V ≤ M := le_max_left _ _
    have hzM : tildeZ V ≤ M := le_max_right _ _
    have hM_lt : M < R * Real.sqrt (tildeD V) := max_lt hy_lt hz_lt
    have h4M3_lt : 4 * M ^ 3 < tildeD V * (9 * R ^ 3) := by
      have hpow : M ^ 3 < (R * Real.sqrt (tildeD V)) ^ 3 :=
        pow_lt_pow_left₀ hM_lt hM_pos.le (by norm_num)
      have h4sqrt : 4 * Real.sqrt (tildeD V) < 9 := by
        nlinarith [Real.sq_sqrt hD.le, Real.sqrt_nonneg (tildeD V)]
      calc 4 * M ^ 3
          < 4 * (R * Real.sqrt (tildeD V)) ^ 3 := by linarith
        _ = Real.sqrt (tildeD V) ^ 2 * (4 * Real.sqrt (tildeD V) * R ^ 3) := by ring
        _ = tildeD V * (4 * Real.sqrt (tildeD V) * R ^ 3) := by rw [Real.sq_sqrt hD.le]
        _ < tildeD V * (9 * R ^ 3) := by gcongr
    have hY1 : syzygyY V 1 = tildeY V := by simp [syzygyY, tildeY]
    have hZ1 : syzygyZ V 1 = tildeZ V := by simp [syzygyZ, tildeZ]
    have hR1 : syzygyR V 1 = tildeR V := by simp [syzygyR, tildeR]
    have hD1 : syzygyD V 1 = tildeD V := by simp [syzygyD, tildeD, hY1, hZ1, hR1]
    rcases syzygy_forward V (1 : ℝ) one_ne_zero with
      ⟨_, _, _, _, _, _, _, _, _, hN1, hN2, _, hN3, hN4, _, _⟩
    have hcoord_sq : ∀ i : Fin 4, tildeD V * V i ^ 2 ≤ 4 * M ^ 3 := by
      intro i
      fin_cases i
      · have h0 := syzygyNorm_im_sq_le (D := syzygyD V 1) (syzygyU1 V 1) (V 0) _ hN1
        rw [hD1, hY1, hZ1] at h0
        calc tildeD V * V 0 ^ 2 ≤ 4 * (tildeY V ^ 2 * tildeZ V) := h0
          _ ≤ 4 * (M ^ 2 * M) := by gcongr
          _ = 4 * M ^ 3 := by ring
      · have h1 := syzygyNorm_im_sq_le (D := syzygyD V 1) (syzygyU2 V 1) (V 1) _ hN2
        rw [hD1, hY1, hZ1] at h1
        calc tildeD V * V 1 ^ 2 ≤ 4 * (tildeY V * tildeZ V ^ 2) := h1
          _ ≤ 4 * (M * M ^ 2) := by gcongr
          _ = 4 * M ^ 3 := by ring
      · have h2 := syzygyNorm_im_sq_le (D := syzygyD V 1) (syzygyW1 V 1) (V 2) _ hN3
        rw [hD1, hY1] at h2
        calc tildeD V * V 2 ^ 2 ≤ 4 * tildeY V ^ 3 := h2
          _ ≤ 4 * M ^ 3 := by gcongr
      · have h3 := syzygyNorm_im_sq_le (D := syzygyD V 1) (syzygyW2 V 1) (V 3) _ hN4
        rw [hD1, hZ1] at h3
        calc tildeD V * V 3 ^ 2 ≤ 4 * tildeZ V ^ 3 := h3
          _ ≤ 4 * M ^ 3 := by gcongr
    have h3R_sq : (3 * R ^ (3 / 2 : ℝ)) ^ 2 = 9 * R ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (R ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hR_pos.le,
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    intro i
    rw [Real.norm_eq_abs]
    have hDVi : tildeD V * V i ^ 2 < tildeD V * (9 * R ^ 3) :=
      lt_of_le_of_lt (hcoord_sq i) h4M3_lt
    have hVi_sq : |V i| ^ 2 < (3 * R ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [sq_abs, h3R_sq]
      exact lt_of_mul_lt_mul_left hDVi hD.le
    by_contra hge
    have hle : 3 * R ^ (3 / 2 : ℝ) ≤ |V i| := le_of_not_gt hge
    have hsq : (3 * R ^ (3 / 2 : ℝ)) ^ 2 ≤ |V i| ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hle hle hbound_pos.le (abs_nonneg _)
    exact not_lt_of_ge hsq hVi_sq
  have hpart4 : ∀ x : Fin 4 → ℝ, archWeight X T s η x ≠ 0 →
      ‖x‖ < 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by
    intro x hx
    let V : Fin 4 → ℝ := c⁻¹ • x
    have hV_eq : c • V = x := smul_inv_smul₀ hc_pos.ne' x
    have hres_ne : rescaledWeight (T / (s : ℝ)) η V ≠ 0 := by
      rw [hpart1 V, hV_eq]
      exact mul_ne_zero (pow_ne_zero 2 hT.ne') hx
    have hV_lt : ‖V‖ < 3 * (T / (s : ℝ)) ^ (3 / 2 : ℝ) := hpart3 V hres_ne
    have hs32_ne : (s : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    have hmul : c * (3 * (T / (s : ℝ)) ^ (3 / 2 : ℝ)) =
        3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by
      dsimp only [c]
      rw [Real.div_rpow hT.le hs_pos.le]
      calc (s : ℝ) ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) *
            (3 * (T ^ (3 / 2 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ)))
          = 3 * ((s : ℝ) ^ (3 / 2 : ℝ) * (T ^ (3 / 2 : ℝ) / (s : ℝ) ^ (3 / 2 : ℝ))) *
              X ^ (1 / 4 : ℝ) := by ring
        _ = 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by
            rw [mul_div_cancel₀ _ hs32_ne]
    calc ‖x‖ = ‖c • V‖ := by rw [hV_eq]
      _ = ‖c‖ * ‖V‖ := norm_smul c V
      _ = c * ‖V‖ := by rw [Real.norm_of_nonneg hc_pos.le]
      _ < c * (3 * (T / (s : ℝ)) ^ (3 / 2 : ℝ)) := mul_lt_mul_of_pos_left hV_lt hc_pos
      _ = 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := hmul
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end Cl3DhN2Lattice
end
