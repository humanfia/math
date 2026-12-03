/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/Normalization.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.StretchGeometry
import Submission.Obl.br3_fixed_shape_cap_standardization.Localization

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Finset Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_fixed_shape_cap_standardization
  (rescale rectangle_rescale_iff rescale_center)

theorem capMassBound_of_eq_on_support {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ V' A₀' : Fin n → ℂ}
    (hcap : CapMassBound ρ γ L μ V A₀ h)
    (hV : ∀ i, μ i ≠ 0 → V' i = V i)
    (hA₀ : ∀ i, μ i ≠ 0 → A₀' i = A₀ i) :
    CapMassBound ρ γ L μ V' A₀' h := by
  classical
  intro B A R Z W hB hBA hA hR
  convert hcap B A R Z W hB hBA hA hR using 1
  simp only [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : μ i = 0
  · simp [hi]
  · rw [hV i hi, hA₀ i hi]

theorem capMassBound_half {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hμ : ∀ i, 0 ≤ μ i)
    (hcap : CapMassBound ρ γ L μ V A₀ h) :
    CapMassBound ρ γ L μ
      (fun i => rescale 2 0 (V i)) (fun i => rescale 2 0 (A₀ i))
      (h + Real.log 16 / Real.log (1 / ρ)) := by
  classical
  intro B A R Z W hB hBA hA hR
  have hrect (v Z : ℂ) :
      InRectangle (rescale 2 0 v) Z R (ρ ^ B) (ρ ^ A) ↔
        InRectangle v ((2 : ℝ) • Z) R (2 * ρ ^ B) (2 * ρ ^ A) := by
    have hc : rescale 2 0 ((2 : ℝ) • Z) = Z := by
      simpa only [zero_add] using rescale_center (s := (2 : ℝ)) (by norm_num) 0 Z
    simpa only [hc] using rectangle_rescale_iff (s := (2 : ℝ)) (by norm_num) 0 v
      ((2 : ℝ) • Z) R (ρ ^ B) (ρ ^ A)
  have hset : capIndices (fun i => rescale 2 0 (V i)) (fun i => rescale 2 0 (A₀ i))
      R Z W (ρ ^ B) (ρ ^ A) =
      capIndices V A₀ R ((2 : ℝ) • Z) ((2 : ℝ) • W) (2 * ρ ^ B) (2 * ρ ^ A) := by
    ext i
    simp only [capIndices, mem_filter, mem_univ, true_and, hrect]
  have hh := cap_enlargement_bound hμ hcap hB hBA hA R
    ((2 : ℝ) • Z) ((2 : ℝ) • W) hR
  have hfactor : 16 * ρ ^ (apertureWeight γ B A - h) =
      ρ ^ (apertureWeight γ B A - (h + Real.log 16 / Real.log (1 / ρ))) := by
    rw [show apertureWeight γ B A - (h + Real.log 16 / Real.log (1 / ρ)) =
      (apertureWeight γ B A - h) - Real.log 16 / Real.log (1 / ρ) by ring,
      rpow_sub_log_precision hρ hρ1 (by norm_num)]
  rw [hfactor, ← hset] at hh
  simpa only [capIndices, InRectangle, and_assoc, apertureWeight] using hh

theorem capMassBound_div_sixteen {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hμ : ∀ i, 0 ≤ μ i)
    (hcap : CapMassBound ρ γ L μ V A₀ h) :
    CapMassBound ρ γ L μ
      (fun i => rescale 16 0 (V i)) (fun i => rescale 16 0 (A₀ i))
      (h + 4 * Real.log 16 / Real.log (1 / ρ)) := by
  have hh := capMassBound_half hρ hρ1 hμ
    (capMassBound_half hρ hρ1 hμ
      (capMassBound_half hρ hρ1 hμ (capMassBound_half hρ hρ1 hμ hcap)))
  have hpoint (z : ℂ) :
      rescale 2 0 (rescale 2 0 (rescale 2 0 (rescale 2 0 z))) = rescale 16 0 z := by
    simp only [rescale, sub_zero, smul_smul]
    norm_num
  simp_rw [hpoint] at hh
  convert hh using 1 <;> ring

theorem capMassBound_div_128 {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hμ : ∀ i, 0 ≤ μ i)
    (hcap : CapMassBound ρ γ L μ V A₀ h) :
    CapMassBound ρ γ L μ
      (fun i => rescale 128 0 (V i)) (fun i => rescale 128 0 (A₀ i))
      (h + 7 * Real.log 16 / Real.log (1 / ρ)) := by
  have hh := capMassBound_half hρ hρ1 hμ
    (capMassBound_half hρ hρ1 hμ
      (capMassBound_half hρ hρ1 hμ (capMassBound_div_sixteen hρ hρ1 hμ hcap)))
  have hpoint (z : ℂ) :
      rescale 2 0 (rescale 2 0 (rescale 2 0 (rescale 16 0 z))) = rescale 128 0 z := by
    simp only [rescale, sub_zero, smul_smul]
    norm_num
  simp_rw [hpoint] at hh
  convert hh using 1 <;> ring

end Submission.Obl.br3_particle_predictable_angle_localization
