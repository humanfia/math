/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationEntropyProcessing.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ObservationEntropyProcessing.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationEntropyProcessing.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalEntropyIncrements

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω A B P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

omit [Nonempty Ω] in
theorem information_id_eq_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (child : Ω → A) (parent : Ω → P) :
    information μ id child parent = conditional μ child parent := by
  rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    information_eq_conditional]
  have hz := conditional_eq_zero_of_ae_recovery μ child
    (fun ω => (id ω, parent ω)) Measurable.of_discrete (fun q => child q.1)
    (Filter.Eventually.of_forall (fun _ => rfl))
  rw [hz, sub_zero]

/-- Conditional data processing may use both the new observation and
the common parent, without any parent-entropy charge. -/
theorem conditional_le_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (old : Ω → A) (new : Ω → B) (parent : Ω → P)
    (hfactor : Function.FactorsThrough old (fun ω => (new ω, parent ω))) :
    conditional μ old parent ≤ conditional μ new parent := by
  have h := information_le_of_factorsThrough μ id old new parent hfactor
  simpa only [information_id_eq_conditional] using h

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
