/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PredecessorNesting.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PredecessorEstimate

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Lib.BR3RateModel Submission.Lib.BR3RootSupremum

/-- Use the endpoint's smallest horizon before the backward step. This
retains its level, law and score and enforces nesting of the chosen shapes. -/
def ApertureTable.tightenHorizon {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hL : a + t ≤ L) :
    ApertureTable γ ρ t (a + t) b a :=
  { F with
    cap := by
      intro B A R Z W hB hBA hA hR
      exact F.cap B A R Z W hB hBA (hA.trans hL) hR }

theorem coarseRootPredecessor_min_depth {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (N : ℕ) (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (O : CoarseRootFamily F N)
    (j : Fin (coarseRootPredecessor F hρ hρ1 hb N hnorm O).m) :
    b ≤ (coarseRootPredecessor F hρ hρ1 hb N hnorm O).b j := by
  apply le_add_of_nonneg_right
  exact ((O _).shape _).1

/-- A predecessor made after tightening inherits the endpoint's lower
depth and upper position depth, including all variable root shapes. -/
theorem tight_predecessor_nesting {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hL : a + t ≤ L)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (N : ℕ) (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (O : CoarseRootFamily (F.tightenHorizon hL) N) :
    let G := coarseRootPredecessor (F.tightenHorizon hL) hρ hρ1 hb N hnorm O
    ∀ j, b ≤ G.b j ∧ G.a j + dyadicTimeDepth ρ N ≤ a + t := by
  intro G j
  exact ⟨coarseRootPredecessor_min_depth (F.tightenHorizon hL) hρ hρ1 hb N hnorm O j,
    (G.shape j).2.2.1⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
