/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AspectPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.ScheduledPredecessor

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- The constant-table representation keeps the exact original time
entropy under every current whole-sample law. -/
theorem toConstantTable_timeEntropy (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    apertureTimeEntropy (F.toConstantTable hp hp1 hb ha hcap) =
      Obs.condEnt p (fun ω => F.c (F.label ω)) particle := by
  classical
  change Obs.condEnt (Obs.push p (fun ω => (particle ω, F.label ω)))
    (fun q => F.c q.2) Prod.fst = _
  rw [Obs.condEnt_push]

theorem toConstantTable_coarseTimeEntropy (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) (N : ℕ) :
    apertureCoarseTimeEntropy (F.toConstantTable hp hp1 hb ha hcap) N =
      Obs.condEnt p (fun ω => dyadicTimeCell N (F.c (F.label ω))) particle := by
  classical
  change Obs.condEnt (Obs.push p (fun ω => (particle ω, F.label ω)))
    (fun q => dyadicTimeCell N (F.c q.2)) Prod.fst = _
  rw [Obs.condEnt_push]

theorem toConstantTable_angleGivenTime (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {γ h b a : ℝ}
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) (d : ℝ) :
    apertureAngleGivenTime (F.toConstantTable hp hp1 hb ha hcap) d =
      Obs.condEnt p
        (fun ω => Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex (16 * ρ ^ d) (F.r (F.label ω)))
        (fun ω => (particle ω, F.c (F.label ω))) := by
  classical
  change Obs.condEnt (Obs.push p (fun ω => (particle ω, F.label ω)))
    (fun q => Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex (16 * ρ ^ d) (F.r q.2))
    (fun q => (q.1, F.c q.2)) = _
  rw [Obs.condEnt_push]

end ApertureObservation

end Submission.Obl.br3_selected_profile_affine_block_laws
