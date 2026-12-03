/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ClockStages.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ClockStages.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.TimeDepth

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- `none` is the original terminal clock. Earlier clocks are prefixes
of that one sampled time, in a single nested binary filtration. -/
noncomputable def stageTime (stage : Option ℕ) (c : ℝ) : ℝ :=
  match stage with
  | none => c
  | some N => dyadicTimeRep N c

noncomputable def stageDuration (ρ : ℝ) (stage : Option ℕ) : ℝ :=
  match stage with
  | none => 1
  | some N => dyadicTimeDepth ρ N

def PrefixBelow (N : ℕ) (stage : Option ℕ) : Prop :=
  match stage with
  | none => True
  | some M => N ≤ M

def StageLT : Option ℕ → Option ℕ → Prop
  | none, _ => False
  | some _, none => True
  | some N, some M => N < M

theorem StageLT.asymm {r s : Option ℕ} (h : StageLT r s) : ¬ StageLT s r := by
  cases r <;> cases s <;> simp_all [StageLT, Nat.not_lt_of_ge, Nat.le_of_lt]

theorem StageLT.prefix {N : ℕ} {stage : Option ℕ} (h : StageLT (some N) stage) :
    PrefixBelow N stage := by
  cases stage with
  | none => trivial
  | some M => exact Nat.le_of_lt h

theorem dyadicTimeCell_stage {N : ℕ} {stage : Option ℕ}
    (hN : PrefixBelow N stage) (c : ℝ) :
    dyadicTimeCell N (stageTime stage c) = dyadicTimeCell N c := by
  cases stage with
  | none => rfl
  | some M => exact dyadicTimeCell_coarse_rep hN c

theorem dyadicTimeRep_stage {N : ℕ} {stage : Option ℕ}
    (hN : PrefixBelow N stage) (c : ℝ) :
    dyadicTimeRep N (stageTime stage c) = dyadicTimeRep N c := by
  unfold dyadicTimeRep
  rw [dyadicTimeCell_stage hN]

end Submission.Obl.br3_selected_profile_affine_block_laws
