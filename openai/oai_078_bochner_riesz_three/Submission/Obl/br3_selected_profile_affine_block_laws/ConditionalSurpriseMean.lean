/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalSurpriseMean.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 09247aba8a53bc8a95d11450f9fefc0e4d1fc9f0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalSurpriseMean.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 15145930e5d939eca14954e20d72b27aa0c3a011.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalSurpriseMean.lean. Relocated into o080 PhysicalProfile; prior provenance retained.
-/

/-
Adapted expectation argument from this LOT tree, obligation o134,
session x0483, revision 5a2bce6f, file
Submission/Obl/br3_selected_critical_information_profile/HomogeneousEntropyBridge.lean.
That file was adapted from this LOT tree, obligation o080, session x0559,
revision 4f318fa8331db569ae5f96df32cb75d5695cb7c0, file
Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousEntropyBridge.lean.
Here the result is stated directly for the original probability measure.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalSurpriseComparison

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω A B C D : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]

theorem normalized_conditional_entropy_eq_surprise_mean
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → A) (child : Ω → B) (ε : ℝ) :
    conditional (tableMeasure p) child parent / Real.log (1 / ε) =
      ∑ ω, p ω * surprise ε p parent child ω := by
  rw [conditional_tableMeasure_eq_obs p hp hp1]
  have hexp : (∑ ω, p ω * surprise ε p parent child ω) =
      (∑ ω, p ω * conditionalObservationSurprisal p parent child ω) / Real.log (1 / ε) := by
    rw [sum_div]
    apply sum_congr rfl
    intro ω _
    rcases (hp ω).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul, zero_div]
    · rw [normalized_surprise_eq p hp parent child ε hpos]
      ring
  rw [hexp]
  symm
  apply congrArg (fun x : ℝ => x / Real.log (1 / ε))
  rw [Obs.condEnt, Obs.ent_pair_comm p child parent]
  simp only [conditionalObservationSurprisal, observationSurprisal, Obs.ent,
    mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]

/-- Original L1 sampled-surprise comparisons also compare the actual
conditional entropies, with no alphabet or entropy bound on the parent. -/
theorem conditional_entropy_difference_le_mean_surprise_difference
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → A) (child : Ω → B) (parent' : Ω → C) (child' : Ω → D) (ε : ℝ) :
    |conditional (tableMeasure p) child parent / Real.log (1 / ε) -
      conditional (tableMeasure p) child' parent' / Real.log (1 / ε)| ≤
        ∑ ω, p ω * |surprise ε p parent child ω - surprise ε p parent' child' ω| := by
  rw [normalized_conditional_entropy_eq_surprise_mean p hp hp1,
    normalized_conditional_entropy_eq_surprise_mean p hp hp1, ← sum_sub_distrib]
  simpa only [← mul_sub, abs_mul, abs_of_nonneg (hp _)] using
    abs_sum_le_sum_abs (fun ω => p ω * surprise ε p parent child ω -
      p ω * surprise ε p parent' child' ω) univ

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
