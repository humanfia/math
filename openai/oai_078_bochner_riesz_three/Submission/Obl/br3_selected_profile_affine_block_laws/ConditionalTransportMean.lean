/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalTransportMean.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalTransportMean.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalTransportMean.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteConditionalInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationTransportTable
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsFinite

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information (conditional information tableMeasure)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω I G C J : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The local conditional score is the exact mean of the transport scores
of the actual conditional tables on the original sample space. -/
theorem conditional_transport_score_eq_mean (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (particle : Ω → I) (obs : Ω → G) (base : Ω → J)
    (timeCode : G → C) (time : C → ℝ) (htime : Function.Injective time)
    (ρ : ℝ) (w : G → ℝ) :
    (∑ ω, p ω * w (obs ω)) - information (tableMeasure p) particle obs base / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) (fun ω => timeCode (obs ω))
          (fun ω => (particle ω, base ω)) / Real.log (1 / ρ) =
      ∑ j ∈ univ.image base, fiberMass p base j *
        transportScore ρ w (observationTransportTable (Obs.condLaw p base j) particle obs)
          (fun i => ∑ g, observationTransportTable (Obs.condLaw p base j) particle obs i g)
          (time ∘ timeCode) := by
  have hI := information_eq_fiber_mean p hp hp1 particle obs base
  have hC := conditional_eq_fiber_mean p hp hp1 (fun ω => timeCode (obs ω)) particle base
  have hW := Obs.total_expectation_condLaw p hp base (fun ω => w (obs ω))
  have heq : (∑ j ∈ univ.image base, fiberMass p base j *
      transportScore ρ w (observationTransportTable (Obs.condLaw p base j) particle obs)
        (fun i => ∑ g, observationTransportTable (Obs.condLaw p base j) particle obs i g)
        (time ∘ timeCode)) =
      ∑ j ∈ univ.image base, fiberMass p base j *
        ((∑ ω, Obs.condLaw p base j ω * w (obs ω)) -
          Submission.Lib.BR3PacketFinite.Information.mutualInformation
            (tableMeasure (Obs.condLaw p base j)) particle obs / Real.log (1 / ρ) +
          2 * conditional (tableMeasure (Obs.condLaw p base j))
            (fun ω => timeCode (obs ω)) particle / Real.log (1 / ρ)) := by
    apply sum_congr rfl
    intro j _
    by_cases hj : fiberMass p base j = 0
    · rw [hj, zero_mul, zero_mul]
    · rw [observationTransportTable_score (Obs.condLaw p base j)
        (Obs.condLaw_nonneg hp base j) (Obs.sum_condLaw base hj) particle obs timeCode time htime ρ w]
  rw [heq, hI, hC, ← hW]
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib, ← sum_div]
  congr 1
  rw [mul_sum]
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ))
  apply sum_congr rfl
  intro j _
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
