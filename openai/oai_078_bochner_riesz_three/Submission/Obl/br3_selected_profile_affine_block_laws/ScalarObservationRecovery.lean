/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarObservationRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarObservationAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Independent scalar prefixes at arbitrary real depths recover each
other with their dyadic capacity cost, under ANY current finite law. -/
theorem scalarGridObservation_condEnt_recovery
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (value : Ω → ℝ) (d d' : ℝ) :
    Obs.condEnt p (scalarGridObservation ρ d value) (scalarGridObservation ρ d' value) ≤
      |d - d'| * Real.log (1 / ρ) + Real.log 2 := by
  have heq : Obs.condEnt p (scalarGridObservation ρ d value) (scalarGridObservation ρ d' value) =
      Obs.condEnt p (fun ω => scalarDepthBin ρ d (value ω))
        (fun ω => scalarDepthBin ρ d' (value ω)) := by
    apply Obs.condEnt_congr
    · intro ω ω'; exact scalarGridObservation_eq_iff _ _ _ _ _
    · intro ω ω'; exact scalarGridObservation_eq_iff _ _ _ _ _
  rw [heq]
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  by_cases hdd : d ≤ d'
  · rw [obs_condEnt_of_factor p _ _ (fun _ _ h => scalarDepthBin_nesting hρ hρ1.le hdd h)]
    exact add_nonneg (mul_nonneg (abs_nonneg _) hell.le) (Real.log_nonneg (by norm_num))
  · have hle : d' ≤ d := (lt_of_not_ge hdd).le
    have hcap : Obs.condEnt p (fun ω => scalarDepthBin ρ d (value ω))
        (fun ω => scalarDepthBin ρ d' (value ω)) ≤
        Real.log ((2 ^ (parameterDepthLevel ρ d - parameterDepthLevel ρ d') : ℕ) : ℝ) := by
      have hh := Obs.condEnt_le_log_of_card hp
        (fun ω => scalarDepthBin ρ d (value ω)) (fun ω => scalarDepthBin ρ d' (value ω))
        (N := ((2 ^ (parameterDepthLevel ρ d - parameterDepthLevel ρ d') : ℕ) : ℝ))
        (fun ω _ => by
          have hc := scalarDepthBin_children_card_le (univ.filter (fun ω => 0 < p ω))
            value hρ hρ1.le hle (scalarDepthBin ρ d' (value ω))
          exact_mod_cast (show ((univ.filter (fun ω' => 0 < p ω' ∧
              scalarDepthBin ρ d' (value ω') = scalarDepthBin ρ d' (value ω))).image
              (fun ω' => scalarDepthBin ρ d (value ω'))).card ≤ _ by
            simpa only [filter_filter] using hc))
      simpa only [hp1, mul_one] using hh
    exact hcap.trans (by simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using
      scalarDepthBin_log_capacity hρ hρ1.le hle)

theorem scalarGridObservation_normalized_recovery
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (value : Ω → ℝ) (d d' : ℝ) :
    Obs.condEnt p (scalarGridObservation ρ d value) (scalarGridObservation ρ d' value) /
      Real.log (1 / ρ) ≤ |d - d'| + Real.log 2 / Real.log (1 / ρ) := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := div_le_div_of_nonneg_right
    (scalarGridObservation_condEnt_recovery p hp hp1 hρ hρ1 value d d') hell.le
  simpa only [add_div, mul_div_cancel_right₀ _ hell.ne'] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
