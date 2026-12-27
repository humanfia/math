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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem psi_integral_eq :
    (ContDiff ℝ (⊤ : ℕ∞) psi ∧ ∀ u : ℝ, 0 ≤ psi u) ∧
    (tsupport psi ⊆ Set.Icc (3 / 4 : ℝ) (7 / 4) ∧
      Set.Icc (3 / 4 : ℝ) (7 / 4) ⊂ Set.Ioo (1 / 2 : ℝ) 2 ∧
      HasCompactSupport psi) ∧
    (∫ u in Set.Ioi (0 : ℝ), psi u / u ^ 2) = Real.pi / 3 ∧
    0 < sSup (Set.range psi) ∧
    (∀ u : ℝ, 0 ≤ psi u ∧ psi u ≤ sSup (Set.range psi)) ∧
    (∀ T : ℝ, 0 < T →
      (∀ u : ℝ, 0 ≤ psiT T u ∧ psiT T u ≤ sSup (Set.range psi) / T) ∧
      (∀ u : ℝ, u ∉ Set.Ioo (1 / (2 * T)) (2 / T) → psiT T u = 0)) := by
  have hbump_zero : ∀ u : ℝ, u ∉ Set.Icc (3 / 4 : ℝ) (7 / 4) → psiBump u = 0 := by
    intro u hu
    apply psiBump.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist u (5 / 4)
    rw [Real.dist_eq, le_abs]
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    rcases hu with h | h
    · right; linarith
    · left; linarith
  have hbump_one : ∀ u : ℝ, u ∈ Set.Icc (1 : ℝ) (3 / 2) → psiBump u = 1 := by
    intro u hu
    apply psiBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall]
    change dist u (5 / 4) ≤ (1 / 4 : ℝ)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  let g : ℝ → ℝ := fun u => psiBump u / u ^ 2
  have hg_cont : ContinuousOn g (Set.Icc (3 / 4 : ℝ) (7 / 4)) := by
    refine psiBump.continuous.continuousOn.div (continuousOn_pow 2) ?_
    intro u hu
    have : (0 : ℝ) < u := by linarith [hu.1]
    positivity
  have hg_icc : MeasureTheory.IntegrableOn g (Set.Icc (3 / 4 : ℝ) (7 / 4)) :=
    hg_cont.integrableOn_compact isCompact_Icc
  have hg_ind : Set.indicator (Set.Icc (3 / 4 : ℝ) (7 / 4)) g = g := by
    ext u
    by_cases hu : u ∈ Set.Icc (3 / 4 : ℝ) (7 / 4)
    · simp [hu]
    · simp [hu, g, hbump_zero u hu]
  have hg_int : MeasureTheory.Integrable g := by
    rw [← hg_ind]
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hg_icc
  have hconst_le :
      (∫ _ in Set.Icc (1 : ℝ) (3 / 2), (4 / 9 : ℝ)) ≤
        ∫ u in Set.Icc (1 : ℝ) (3 / 2), g u := by
    refine MeasureTheory.setIntegral_mono_on
      (continuousOn_const.integrableOn_compact isCompact_Icc)
      hg_int.integrableOn measurableSet_Icc ?_
    intro u hu
    simp only [g, hbump_one u hu]
    have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
    rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]
    nlinarith [hu.1, hu.2]
  have hIcc_le_Ioi : (∫ u in Set.Icc (1 : ℝ) (3 / 2), g u) ≤ psiNormConst := by
    refine MeasureTheory.setIntegral_mono_set hg_int.integrableOn ?_ ?_
    · exact Filter.Eventually.of_forall fun u => div_nonneg psiBump.nonneg (sq_nonneg u)
    · exact Filter.Eventually.of_forall fun u (hu : u ∈ Set.Icc (1 : ℝ) (3 / 2)) =>
        show (0 : ℝ) < u by linarith [hu.1]
  have hconst_int : (∫ _ in Set.Icc (1 : ℝ) (3 / 2), (4 / 9 : ℝ)) = 2 / 9 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    change (MeasureTheory.volume (Set.Icc (1 : ℝ) (3 / 2))).toReal * (4 / 9) = 2 / 9
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hI_pos : 0 < psiNormConst := by linarith
  let c : ℝ := Real.pi / (3 * psiNormConst)
  have hc_pos : 0 < c := by positivity
  have hpsi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun u => c * psiBump u)
    exact contDiff_const.mul psiBump.contDiff
  have hpsi_nonneg : ∀ u : ℝ, 0 ≤ psi u := fun u =>
    mul_nonneg hc_pos.le psiBump.nonneg
  have hpsi_supp : Function.support psi ⊆ Set.Icc (3 / 4 : ℝ) (7 / 4) := by
    intro u hu
    by_contra hnot
    exact hu (by simp only [psi, hbump_zero u hnot, mul_zero])
  have hpsi_tsupp : tsupport psi ⊆ Set.Icc (3 / 4 : ℝ) (7 / 4) :=
    closure_minimal hpsi_supp isClosed_Icc
  have hIcc_ssub_Ioo : Set.Icc (3 / 4 : ℝ) (7 / 4) ⊂ Set.Ioo (1 / 2 : ℝ) 2 := by
    refine ⟨fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun h => ?_⟩
    have hmem : (5 / 8 : ℝ) ∈ Set.Icc (3 / 4 : ℝ) (7 / 4) := h (by norm_num)
    norm_num at hmem
  have hpsi_cpt : HasCompactSupport psi :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hpsi_supp
  have h_int : (∫ u in Set.Ioi (0 : ℝ), psi u / u ^ 2) = Real.pi / 3 := by
    have heq : (fun u : ℝ => psi u / u ^ 2) = fun u => c * (psiBump u / u ^ 2) := by
      ext u
      simp only [psi, c]
      ring
    rw [heq, MeasureTheory.integral_const_mul]
    change (Real.pi / (3 * psiNormConst)) * psiNormConst = Real.pi / 3
    rw [div_mul_eq_mul_div, mul_div_mul_right Real.pi 3 hI_pos.ne']
  have hbdd : BddAbove (Set.range psi) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨u, rfl⟩
    calc psi u = c * psiBump u := rfl
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left psiBump.le_one hc_pos.le
      _ = c := mul_one c
  have hpsi_le : ∀ u : ℝ, psi u ≤ sSup (Set.range psi) := fun u =>
    le_csSup hbdd ⟨u, rfl⟩
  have hsSup_pos : 0 < sSup (Set.range psi) := by
    have h54 : psi (5 / 4) = c := by
      show c * psiBump (5 / 4) = c
      rw [hbump_one (5 / 4) (by norm_num), mul_one]
    linarith [hpsi_le (5 / 4)]
  refine ⟨⟨hpsi_smooth, hpsi_nonneg⟩, ⟨hpsi_tsupp, hIcc_ssub_Ioo, hpsi_cpt⟩,
    h_int, hsSup_pos, fun u => ⟨hpsi_nonneg u, hpsi_le u⟩, ?_⟩
  intro T hT
  refine ⟨fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hT.le) (hpsi_nonneg (T * u))
  · rw [psiT, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hpsi_le (T * u)) (inv_nonneg.mpr hT.le)
  · have hnot : T * u ∉ Set.Icc (3 / 4 : ℝ) (7 / 4) := by
      intro hmem
      apply hu
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have : u * (2 * T) = 2 * (T * u) := by ring
        linarith [hmem.1]
      · rw [lt_div_iff₀ hT, mul_comm]
        linarith [hmem.2]
    simp only [psiT, psi, hbump_zero (T * u) hnot, mul_zero]

end Cl3DhN2Lattice
end
