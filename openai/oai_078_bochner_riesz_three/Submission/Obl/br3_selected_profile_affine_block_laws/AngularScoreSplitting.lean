/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AngularScoreSplitting.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {Ω T G J C C₀ : Type*} [Fintype Ω]
  [DecidableEq T] [DecidableEq G] [DecidableEq J] [DecidableEq C] [DecidableEq C₀]

/-- A coarse observation that records the earlier time has only its
conditional angular/spatial cost beyond that time. -/
theorem coarse_time_conditional_chain (p : Ω → ℝ) (particle : Ω → T)
    (cell : Ω → J) (time₀ : Ω → C₀)
    (htime : ∀ ω ω', cell ω' = cell ω → time₀ ω' = time₀ ω) :
    Obs.condEnt p cell particle = Obs.condEnt p time₀ particle +
      Obs.condEnt p cell (fun ω => (particle ω, time₀ ω)) := by
  have heq : Obs.ent p (fun ω => (cell ω, (particle ω, time₀ ω))) =
      Obs.ent p (fun ω => (cell ω, particle ω)) := by
    refine Obs.ent_congr p _ _ ?_
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · exact fun h => ⟨h.1, h.2, htime ω ω' h.1⟩
  unfold Obs.condEnt
  rw [heq, Obs.ent_pair_comm p time₀ particle]
  ring

/-- Revealing the coarse cell loses at most its entropy given the
particle; no independence of the original time is assumed. -/
theorem conditional_time_localization_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → T) (time : Ω → C) (cell : Ω → J) :
    Obs.condEnt p time particle ≤ Obs.condEnt p time (fun ω => (particle ω, cell ω)) +
      Obs.condEnt p cell particle := by
  have hh := Obs.condMutInf_le_condEnt hp time cell particle
  have heq : Obs.ent p (fun ω => (time ω, cell ω, particle ω)) =
      Obs.ent p (fun ω => (time ω, (particle ω, cell ω))) := by
    refine Obs.ent_congr p _ _ ?_
    intro ω ω'
    simp only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm]
  simp only [Obs.condMutInf, Obs.condEnt] at hh ⊢
  rw [heq, Obs.ent_pair_comm p cell particle] at hh
  rw [Obs.ent_pair_comm p cell particle]
  linarith only [hh]

theorem observation_information_exchange (p : Ω → ℝ) (particle : Ω → T)
    (endpoint : Ω → G) (cell : Ω → J) :
    Obs.mutInf p particle cell + Obs.condMutInf p particle endpoint cell =
      Obs.mutInf p particle endpoint + Obs.condMutInf p particle cell endpoint := by
  have heq : Obs.ent p (fun ω => (particle ω, endpoint ω, cell ω)) =
      Obs.ent p (fun ω => (particle ω, cell ω, endpoint ω)) := by
    refine Obs.ent_congr p _ _ ?_
    intro ω ω'
    simp only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm]
  unfold Obs.mutInf Obs.condMutInf
  rw [heq, Obs.ent_pair_comm p endpoint cell]
  ring

/-- The actual finite localization comparison, including exactly twice
the angular uncertainty left after the particle and earlier time. -/
theorem angular_localization_score_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → T) (endpoint : Ω → G) (cell : Ω → J)
    (time : Ω → C) (time₀ : Ω → C₀)
    (htime : ∀ ω ω', cell ω' = cell ω → time₀ ω' = time₀ ω)
    {ell B : ℝ} (hell : 0 < ell) (hlist : Obs.condEnt p cell endpoint ≤ B)
    (w₀ w₁ : ℝ) :
    w₁ + (2 * Obs.condEnt p time particle - Obs.mutInf p particle endpoint) / ell ≤
      (w₀ + (2 * Obs.condEnt p time₀ particle - Obs.mutInf p particle cell) / ell) +
      ((w₁ - w₀) + (2 * Obs.condEnt p time (fun ω => (particle ω, cell ω)) -
        Obs.condMutInf p particle endpoint cell) / ell) +
      (2 * Obs.condEnt p cell (fun ω => (particle ω, time₀ ω)) + B) / ell := by
  have ht := conditional_time_localization_le p hp particle time cell
  rw [coarse_time_conditional_chain p particle cell time₀ htime] at ht
  have hi := (Obs.condMutInf_le_condEnt hp particle cell endpoint).trans hlist
  have hx := observation_information_exchange p particle endpoint cell
  have hraw : 2 * Obs.condEnt p time particle - Obs.mutInf p particle endpoint ≤
      (2 * Obs.condEnt p time₀ particle - Obs.mutInf p particle cell) +
      (2 * Obs.condEnt p time (fun ω => (particle ω, cell ω)) -
        Obs.condMutInf p particle endpoint cell) +
      2 * Obs.condEnt p cell (fun ω => (particle ω, time₀ ω)) + B := by
    linarith only [ht, hi, hx]
  have hd := div_le_div_of_nonneg_right hraw hell.le
  simp only [add_div, sub_div] at hd ⊢
  linarith only [hd]

end Submission.Obl.br3_selected_profile_affine_block_laws
