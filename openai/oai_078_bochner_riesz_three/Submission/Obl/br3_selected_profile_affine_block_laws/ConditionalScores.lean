/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalScores.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalScores.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {Ω P Q R S : Type*} [Fintype Ω]
  [DecidableEq P] [DecidableEq Q] [DecidableEq R] [DecidableEq S]

/-- Average the scores of the actual normalized conditional laws. Zero
fibers remain in the formula and contribute zero automatically. -/
theorem conditional_aperture_score_average (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (T : Ω → P) (G : Ω → Q) (C : Ω → R) (J : Ω → S)
    (w ℓ : ℝ) :
    (∑ j ∈ univ.image J, fiberMass p J j *
      (w + (2 * Obs.condEnt (Obs.condLaw p J j) C T -
        Obs.mutInf (Obs.condLaw p J j) T G) / ℓ)) =
      w + (2 * Obs.condEnt p C (fun ω => (T ω, J ω)) -
        Obs.condMutInf p T G J) / ℓ := by
  have hmass := (sum_fiberMass p J).trans hp1
  have htime := Obs.sum_fiber_condEnt hp C T J
  have hinfo := Obs.sum_fiber_mutInf hp T G J
  have hpoint (j : S) : fiberMass p J j *
      (w + (2 * Obs.condEnt (Obs.condLaw p J j) C T -
        Obs.mutInf (Obs.condLaw p J j) T G) / ℓ) =
      fiberMass p J j * w +
        (2 * (fiberMass p J j * Obs.condEnt (Obs.condLaw p J j) C T) -
          fiberMass p J j * Obs.mutInf (Obs.condLaw p J j) T G) / ℓ := by ring
  simp_rw [hpoint, sum_add_distrib, ← sum_div, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [hmass, htime, hinfo, one_mul]

end Submission.Obl.br3_selected_profile_affine_block_laws
