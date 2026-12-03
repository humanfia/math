/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalRefinementEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalRefinementEntropy.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockProfileIncrement
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationAlphabet

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- At a common label time, a full physical refinement has conditional
entropy exactly equal to the original physical profile increment. -/
theorem matchedPhysicalProfile_refinement_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (m v : ℝ) (time normal : Ω → ℝ) (L L' : Fin 4 → ℝ) (hL : ∀ j, L j ≤ L' j) :
    matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L' v) -
      matchedPhysicalProfile μ particle V A ε m time normal (Fin.snoc L v) =
      conditional μ (physicalGridObservation ε m v L' time normal particle V A)
        (physicalGridObservation ε m v L time normal particle V A) / Real.log (1 / ε) := by
  rw [matchedPhysicalProfile_snoc, matchedPhysicalProfile_snoc,
    finiteObservationDepthProfile_refinement_entropy μ particle _ hε hε1 L L' hL _
      (matchedPrefixData_factors ε m v particle V A time normal)]
  apply congrArg (fun x : ℝ => x / Real.log (1 / ε))
  symm
  exact conditional_retain_common_eq μ
    (finiteGridTag (matchedLabelGrid ε m v time normal))
    (finiteGridTag (dataDepthGrid ε L' (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle))))
    (finiteGridTag (dataDepthGrid ε L (matchedPrefixData ε m v time normal (V ∘ particle) (A ∘ particle))))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
