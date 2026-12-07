/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousEntropyBridge.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousEntropyBridge.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SurpriseComparison
import Submission.Lib.BR3Homogenization.ProfileSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3Homogenization
open scoped Classical

theorem homogeneous_normalized_entropy_eq_obs {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (parent : Ω → A) (child : Ω → B) (e : ℝ) :
    FiniteObservations.entropy p parent child / Real.log (1 / e) =
      Obs.condEnt p child parent / Real.log (1 / e) := by
  rw [FiniteObservations.entropy_eq_expectation]
  have hexp : (∑ ω, p ω * FiniteObservations.surprise e p parent child ω) =
      (∑ ω, p ω * conditionalObservationSurprisal p parent child ω) / Real.log (1 / e) := by
    rw [sum_div]
    apply sum_congr rfl
    intro ω _
    rcases (hp ω).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul, zero_div]
    · rw [normalized_surprise_eq p hp parent child e hpos]
      ring
  rw [hexp]
  apply congrArg (fun x : ℝ => x / Real.log (1 / e))
  rw [Obs.condEnt, Obs.ent_pair_comm p child parent]
  simp only [conditionalObservationSurprisal, observationSurprisal, Obs.ent,
    mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]

theorem homogeneous_obs_condEnt_tendsto
    {Ω A B : ℕ → Type*} [∀ l, Fintype (Ω l)]
    [∀ l, Fintype (A l)] [∀ l, Fintype (B l)]
    (e : ℕ → ℝ) (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω)
    (parent : ∀ l, Ω l → A l) (child : ∀ l, Ω l → B l) {a : ℝ}
    (H : ProfileSelection.Homogeneous e p parent child a) :
    Tendsto (fun l => Obs.condEnt (p l) (child l) (parent l) / Real.log (1 / e l))
      atTop (𝓝 a) := by
  apply H.1.congr
  intro l
  exact homogeneous_normalized_entropy_eq_obs (p l) (hp l) (parent l) (child l) (e l)

end Submission.Obl.br3_selected_profile_affine_block_laws
