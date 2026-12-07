/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObsCanonical.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Obl.br3_isotropic_uniform_rate_gap

noncomputable def obsEntropy {Ω A : Type*} [Fintype Ω]
    (p : Ω → ℝ) (X : Ω → A) : ℝ :=
  @Obs.ent Ω _ A (Classical.decEq A) p X

theorem obs_ent_canonical {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (X : Ω → A) : Obs.ent p X = obsEntropy p X := by
  unfold obsEntropy
  exact @Obs.ent_congr Ω _ A A inferInstance (Classical.decEq A) p X X (fun _ _ => Iff.rfl)

/-- A fixed equality decider prevents elaboration choices in changing
finite product alphabets from appearing in entropy comparisons. -/
noncomputable def obsConditional {Ω A B : Type*} [Fintype Ω]
    (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) : ℝ :=
  @Obs.condEnt Ω _ A B (Classical.decEq A) (Classical.decEq B) p X Y

theorem obs_condEnt_canonical {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) :
    Obs.condEnt p X Y = obsConditional p X Y := by
  unfold obsConditional
  exact @Obs.condEnt_congr Ω _ A A B B inferInstance (Classical.decEq A)
    inferInstance (Classical.decEq B) p X X Y Y (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

end Submission.Obl.br3_selected_profile_affine_block_laws
