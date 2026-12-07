/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalObservationRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

section

variable {Ω S T : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]

private theorem mutualInformation_self_sub (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) :
    mutualInformation μ X X - mutualInformation μ X Y = conditional μ X Y := by
  have hdiag := entropy_comp_injective μ (Measurable.of_discrete : Measurable X)
    (fun x : S => (x, x)) (fun _ _ h => congrArg Prod.fst h)
  change entropy μ (fun ω => (X ω, X ω)) = entropy μ X at hdiag
  unfold mutualInformation conditional
  rw [hdiag]
  ring

end

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- The concrete physical observations recover one another with cost
proportional to their depth distance. The estimate is on ANY current law;
no entropy of the exact particle or raw label alphabet occurs. -/
theorem physicalGridObservation_recovery (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (x y : Fin 5 → ℝ) (hx : x ∈ matchedProfileDomain m) (hy : y ∈ matchedProfileDomain m) :
    conditional μ
        (physicalGridObservation ρ m (depthTimeSplit x).2 (depthTimeSplit x).1 time normal particle V A)
        (physicalGridObservation ρ m (depthTimeSplit y).2 (depthTimeSplit y).1 time normal particle V A) /
      Real.log (1 / ρ) ≤
      (5 + m) * dist x y +
        (6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) := by
  let X := physicalGridObservation ρ m (depthTimeSplit x).2 (depthTimeSplit x).1 time normal particle V A
  let Y := physicalGridObservation ρ m (depthTimeSplit y).2 (depthTimeSplit y).1 time normal particle V A
  have hh := finiteClockProfile_modulus μ X hρ hρ1 hm time normal
    (fun v => matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
    {q | matchedDepthAdmissible m q.1 q.2} (by
      intro L a b ha hab
      have hf := matchedPrefixData_recovery_entropy μ hρ hρ1.le hm ha.1 hab
        time normal (V ∘ particle) (A ∘ particle) L ha.2
      exact ⟨hf.2, hf.1⟩) x y hx hy
  change |mutualInformation μ X X / Real.log (1 / ρ) -
      mutualInformation μ X Y / Real.log (1 / ρ)| ≤ _ at hh
  rw [← sub_div, mutualInformation_self_sub μ X Y] at hh
  rwa [abs_of_nonneg (div_nonneg
    (conditional_nonneg μ (Measurable.of_discrete : Measurable X)
      (Measurable.of_discrete : Measurable Y))
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le)] at hh

/-- Finite-mass version of the same law-independent recovery bound. -/
theorem physicalGridObservation_condEnt_recovery
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (x y : Fin 5 → ℝ) (hx : x ∈ matchedProfileDomain m) (hy : y ∈ matchedProfileDomain m) :
    Obs.condEnt p
        (physicalGridObservation ρ m (depthTimeSplit x).2 (depthTimeSplit x).1 time normal particle V A)
        (physicalGridObservation ρ m (depthTimeSplit y).2 (depthTimeSplit y).1 time normal particle V A) /
      Real.log (1 / ρ) ≤
      (5 + m) * dist x y +
        (6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) := by
  letI : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hp1
  rw [← conditional_tableMeasure_eq_obs p hp hp1]
  exact physicalGridObservation_recovery (tableMeasure p) particle V A hρ hρ1 hm time normal x y hx hy

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
