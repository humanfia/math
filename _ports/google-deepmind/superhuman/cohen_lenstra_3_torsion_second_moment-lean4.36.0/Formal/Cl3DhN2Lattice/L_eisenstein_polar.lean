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
import Formal.Cl3DhN2Lattice.L_psi_props

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem eisenstein_polar_integral :
    ∫ α in Set.Ioi (0 : ℝ), ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2)) = Real.pi ^ 2 / 6 := by
  have hpsi_cont : Continuous psi := psi_integral_eq.1.1.continuous
  have hpsi_supp : ∀ u : ℝ, psi u ≠ 0 → u ∈ Set.Icc (3 / 4 : ℝ) (7 / 4) := by
    intro u hu
    exact psi_integral_eq.2.1.1 (subset_tsupport psi (Function.mem_support.mpr hu))
  have hpsi_int : (∫ u in Set.Ioi (0 : ℝ), psi u / u ^ 2) = Real.pi / 3 :=
    psi_integral_eq.2.2.1
  let F : ℝ × ℝ → ℝ := fun p => psi (1 / (p.1 ^ 2 + p.2 ^ 2))
  let H : Set (ℝ × ℝ) := {p | 0 < p.2}
  let G : ℝ × ℝ → ℝ := H.indicator F
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 = 0
    · let U : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1 / 2}
      have hU_open : IsOpen U :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hpU : p ∈ U := by
        show p.1 ^ 2 + p.2 ^ 2 < 1 / 2
        linarith
      have hF_zero : ∀ q ∈ U, F q = 0 := by
        intro q hq
        change psi (1 / (q.1 ^ 2 + q.2 ^ 2)) = 0
        by_contra hne
        have hmem := hpsi_supp _ hne
        have h_lo : (3 / 4 : ℝ) ≤ 1 / (q.1 ^ 2 + q.2 ^ 2) := hmem.1
        have h_hi : 1 / (q.1 ^ 2 + q.2 ^ 2) ≤ 7 / 4 := hmem.2
        have hnn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
        have hne0 : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
          intro h0
          rw [h0] at h_lo
          norm_num at h_lo
        have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_le_of_ne hnn hne0.symm
        have h1 : (1 / (q.1 ^ 2 + q.2 ^ 2)) * (q.1 ^ 2 + q.2 ^ 2) = 1 := by
          rw [one_div, inv_mul_cancel₀ hne0]
        have hmul := mul_le_mul_of_nonneg_right h_hi hpos.le
        have hq' : q.1 ^ 2 + q.2 ^ 2 < 1 / 2 := hq
        linarith
      exact continuousAt_const.congr
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hpU) (fun q hq => (hF_zero q hq).symm))
    · exact hpsi_cont.continuousAt.comp
        (continuousAt_const.div (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt) hp)
  have hF_supp : HasCompactSupport F := by
    let K : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hsub : Function.support F ⊆ K := by
      intro p hp
      have hmem := hpsi_supp _ (Function.mem_support.mp hp)
      have h_lo : (3 / 4 : ℝ) ≤ 1 / (p.1 ^ 2 + p.2 ^ 2) := hmem.1
      have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      have hne0 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
        intro h0
        rw [h0] at h_lo
        norm_num at h_lo
      have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne hnn hne0.symm
      have h1 : (1 / (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) = 1 := by
        rw [one_div, inv_mul_cancel₀ hne0]
      have hmul := mul_le_mul_of_nonneg_right h_lo hpos.le
      have hsum_le : p.1 ^ 2 + p.2 ^ 2 ≤ 4 / 3 := by linarith
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · by_contra h
        have ha : p.1 + 2 < 0 := by linarith
        have hb : p.1 - 2 < 0 := by linarith
        nlinarith [sq_nonneg p.2]
      · by_contra h
        have ha : 0 < p.1 + 2 := by linarith
        have hb : 0 < p.1 - 2 := by linarith
        nlinarith [sq_nonneg p.2]
      · by_contra h
        have ha : p.2 + 2 < 0 := by linarith
        have hb : p.2 - 2 < 0 := by linarith
        nlinarith [sq_nonneg p.1]
      · by_contra h
        have ha : 0 < p.2 + 2 := by linarith
        have hb : 0 < p.2 - 2 := by linarith
        nlinarith [sq_nonneg p.1]
    exact hK.of_isClosed_subset (isClosed_tsupport F) (closure_minimal hsub hK.isClosed)
  have hH_meas : MeasurableSet H := (isOpen_lt continuous_const continuous_snd).measurableSet
  have hG_int : MeasureTheory.Integrable G :=
    (hF_cont.integrable_of_hasCompactSupport hF_supp).indicator hH_meas
  have h_lhs : (∫ α in Set.Ioi (0 : ℝ), ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2))) = ∫ p : ℝ × ℝ, G p := by
    have h_slice : (fun α : ℝ => ∫ w : ℝ, G (w, α)) =
        (Set.Ioi (0 : ℝ)).indicator (fun α => ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2))) := by
      ext α
      by_cases hα : 0 < α
      · have hα_mem : α ∈ Set.Ioi (0 : ℝ) := hα
        have hw_eq : (fun w : ℝ => G (w, α)) = (fun w : ℝ => psi (1 / (w ^ 2 + α ^ 2))) := by
          ext w
          have hw : (w, α) ∈ H := hα
          simp [G, F, hw]
        simp [hα_mem, hw_eq]
      · have hα_not : α ∉ Set.Ioi (0 : ℝ) := hα
        have hw_zero : (fun w : ℝ => G (w, α)) = (fun _ : ℝ => (0 : ℝ)) := by
          ext w
          have hw : (w, α) ∉ H := hα
          simp [G, hw]
        simp [hα_not, hw_zero]
    calc (∫ α in Set.Ioi (0 : ℝ), ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2)))
      _ = ∫ α : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun α => ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2))) α :=
          (MeasureTheory.integral_indicator measurableSet_Ioi).symm
      _ = ∫ α : ℝ, ∫ w : ℝ, G (w, α) := by rw [← h_slice]
      _ = ∫ p : ℝ × ℝ, G p := (MeasureTheory.integral_prod_symm G hG_int).symm
  let I₁ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun r => r * psi (1 / r ^ 2))
  let I₂ : ℝ → ℝ := (Set.Ioo (0 : ℝ) Real.pi).indicator (fun _ => (1 : ℝ))
  have h_target_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have ind_pos : ∀ {α : Type} {s : Set α} {f : α → ℝ} {x : α}, x ∈ s → s.indicator f x = f x := by
    intro α s f x hx
    simp [hx]
  have ind_neg : ∀ {α : Type} {s : Set α} {f : α → ℝ} {x : α}, x ∉ s → s.indicator f x = 0 := by
    intro α s f x hx
    simp [hx]
  have h_pt : (fun p : ℝ × ℝ => polarCoord.target.indicator (fun q => q.1 • G (polarCoord.symm q)) p) =
      (fun p : ℝ × ℝ => I₁ p.1 * I₂ p.2) := by
    ext ⟨r, θ⟩
    dsimp only
    by_cases hr : 0 < r
    · have hr_mem : r ∈ Set.Ioi (0 : ℝ) := hr
      by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
      · have hθ_pi : θ ∈ Set.Ioo (-Real.pi) Real.pi :=
          ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
        have h_in_target : (r, θ) ∈ polarCoord.target := by
          rw [polarCoord_target]
          exact ⟨hr, hθ_pi⟩
        have h_sin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have h_in_H : polarCoord.symm (r, θ) ∈ H := by
          change 0 < (polarCoord.symm (r, θ)).2
          rw [polarCoord_symm_apply]
          exact mul_pos hr h_sin_pos
        have h_rad : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
            _ = r ^ 2 := mul_one _
        rw [ind_pos h_in_target]
        dsimp only [G, F, I₁, I₂]
        rw [ind_pos h_in_H, ind_pos hr_mem, ind_pos hθ, polarCoord_symm_apply]
        dsimp only
        rw [smul_eq_mul, h_rad, mul_one]
      · by_cases h_in_target : (r, θ) ∈ polarCoord.target
        · have hθ_pi : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
            rw [polarCoord_target] at h_in_target
            exact h_in_target.2
          have hθ_le : θ ≤ 0 := by
            by_contra hpos
            exact hθ ⟨not_le.mp hpos, hθ_pi.2⟩
          have h_not_H : polarCoord.symm (r, θ) ∉ H := by
            change ¬ 0 < (polarCoord.symm (r, θ)).2
            rw [polarCoord_symm_apply, not_lt]
            dsimp only
            rcases lt_or_eq_of_le hθ_le with hlt | rfl
            · have h_sin_neg : Real.sin θ < 0 := by
                have h1 : 0 < -θ := by linarith
                have h2 : -θ < Real.pi := by linarith [hθ_pi.1]
                have h3 : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi h1 h2
                rw [Real.sin_neg] at h3
                linarith
              exact (mul_neg_of_pos_of_neg hr h_sin_neg).le
            · simp
          rw [ind_pos h_in_target]
          dsimp only [G, I₂]
          rw [ind_neg h_not_H, ind_neg hθ, smul_zero, mul_zero]
        · dsimp only [I₂]
          rw [ind_neg h_in_target, ind_neg hθ, mul_zero]
    · have h_not_target : (r, θ) ∉ polarCoord.target := by
        rw [polarCoord_target]
        intro hm
        exact hr hm.1
      have hr_not : r ∉ Set.Ioi (0 : ℝ) := hr
      dsimp only [I₁]
      rw [ind_neg h_not_target, ind_neg hr_not, zero_mul]
  have h_polar : (∫ p : ℝ × ℝ, G p) =
      (∫ r in Set.Ioi (0 : ℝ), r * psi (1 / r ^ 2)) * (∫ θ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ)) := by
    calc (∫ p : ℝ × ℝ, G p)
      _ = ∫ p in polarCoord.target, p.1 • G (polarCoord.symm p) :=
          (integral_comp_polarCoord_symm G).symm
      _ = ∫ p : ℝ × ℝ, polarCoord.target.indicator (fun q => q.1 • G (polarCoord.symm q)) p :=
          (MeasureTheory.integral_indicator h_target_meas).symm
      _ = ∫ p : ℝ × ℝ, I₁ p.1 * I₂ p.2 := by rw [h_pt]
      _ = (∫ r : ℝ, I₁ r) * (∫ θ : ℝ, I₂ θ) :=
          MeasureTheory.integral_prod_mul I₁ I₂
      _ = (∫ r in Set.Ioi (0 : ℝ), r * psi (1 / r ^ 2)) *
            (∫ θ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ)) := by
          dsimp only [I₁, I₂]
          rw [MeasureTheory.integral_indicator measurableSet_Ioi,
              MeasureTheory.integral_indicator measurableSet_Ioo]
  have h_radial2 : 2 * (∫ r in Set.Ioi (0 : ℝ), r * psi (1 / r ^ 2)) = Real.pi / 3 := by
    rw [← MeasureTheory.integral_const_mul]
    have h_rpow := MeasureTheory.integral_comp_rpow_Ioi
      (fun u : ℝ => psi u / u ^ 2) (by norm_num : (-2 : ℝ) ≠ 0)
    rw [← hpsi_int, ← h_rpow]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr_pos : 0 < r := hr
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr2 : r ^ (-2 : ℝ) = 1 / r ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hr_pos.le, Real.rpow_natCast, ← one_div]
    have hr3 : r ^ ((-2 : ℝ) - 1) = 1 / r ^ 3 := by
      rw [show (-2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hr_pos.le, Real.rpow_natCast, ← one_div]
    simp only [smul_eq_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), hr2, hr3]
    generalize psi (1 / r ^ 2) = c
    have hu : (1 / r ^ 2) * r ^ 2 = 1 := by
      rw [one_div, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)]
    have hu4 : (1 / r ^ 2) ^ 2 * r ^ 4 = 1 := by
      calc (1 / r ^ 2) ^ 2 * r ^ 4
        _ = ((1 / r ^ 2) * r ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hu]; norm_num
    have hu2_ne : (1 / r ^ 2) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hu4
      norm_num at hu4
    have hdiv : c / (1 / r ^ 2) ^ 2 = c * r ^ 4 := by
      rw [div_eq_mul_inv]
      calc c * ((1 / r ^ 2) ^ 2)⁻¹
        _ = c * ((1 / r ^ 2) ^ 2)⁻¹ * ((1 / r ^ 2) ^ 2 * r ^ 4) := by rw [hu4, mul_one]
        _ = c * (((1 / r ^ 2) ^ 2)⁻¹ * (1 / r ^ 2) ^ 2) * r ^ 4 := by ring
        _ = c * 1 * r ^ 4 := by rw [inv_mul_cancel₀ hu2_ne]
        _ = c * r ^ 4 := by ring
    have hv : (1 / r ^ 3) * r ^ 3 = 1 := by
      rw [one_div, inv_mul_cancel₀ (pow_ne_zero 3 hr_ne)]
    calc 2 * (r * c)
      _ = 2 * (r * c) * ((1 / r ^ 3) * r ^ 3) := by rw [hv, mul_one]
      _ = 2 * (1 / r ^ 3) * (c * r ^ 4) := by ring
      _ = 2 * (1 / r ^ 3) * (c / (1 / r ^ 2) ^ 2) := by rw [hdiv]
  have h_radial : (∫ r in Set.Ioi (0 : ℝ), r * psi (1 / r ^ 2)) = Real.pi / 6 := by
    linarith [h_radial2]
  have h_angular : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ)) = Real.pi := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_const]
    simp
  rw [h_lhs, h_polar, h_radial, h_angular]
  ring

end Cl3DhN2Lattice
end
