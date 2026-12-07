-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TerminalSolution.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ReplayTables
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalInput
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.WitnessSites
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ColorPrimitive
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCharts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDiskIdentity

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk ColorBundle ColorBundle.Charts
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

theorem terminal_recorded {a b : ℕ} (ha : a ∈ terminalCodes) (hb : b ∈ terminalCodes) :
    Recorded 12 a b := ⟨terminal_pair ha hb,terminal_chart ha hb⟩

theorem recorded_generators (p : Site leftDisk × Site rightDisk) : Recorded 12
    (leftDisk.data.vertex (siteID p.1)).matching (rightDisk.data.vertex (siteID p.2)).matching :=
  terminal_recorded (left_known p.1) (right_known p.2)

private theorem unit_known {a : ℕ} (h : a ∈ terminalCodes) (φ : Fin 12 → Bool) :
    dotCharacter 12 a a 0 φ = 1 := by
  apply dot_identity _ φ
  have check : terminalCodes.all (fun w => (circles 12 [w,w]).all (fun g => decide (pop g ≤ 2))) = true := by
    decide +kernel
  exact List.all_eq_true.mp check a h

/-- Any rational realization of the sewn terminal disks with the orientation
in quantum degree one has an exact leading evaluation. -/
theorem terminal_solved {E : Type} (φ : E → Bool)
    (X : Realization (closedDisks 12 E leftDisk rightDisk) φ (unitPoint leftDisk rightDisk φ))
    (Q : X.problem.Q = 1) : X.problem.Solved := by
  apply primitive_color_matrix (leading X.problem.q X.problem.q X.problem.D)
    (leading (fun _ => X.problem.Q) X.problem.q X.problem.U) (stateOf leftDisk rightDisk)
  · intro t ht
    obtain ⟨p,hp,deg⟩ := witness_sites t ht
    have gr := List.all_eq_true.mp primitive_graded t ht
    refine ⟨diskPoint leftDisk rightDisk φ p t.1.label,?_⟩
    intro i
    rw [← hp] at deg gr ⊢
    exact leading_closedD leftDisk rightDisk φ X recorded_generators p _ 1 gr deg
      (unit_known (left_known p.1)) (unit_known (right_known p.2)) i
  · intro i
    have he := leading_closedU leftDisk rightDisk φ X recorded_generators
      (terminal_recorded left_mark_known right_mark_known) left_mark_hom right_mark_hom i
    exact he.trans (congrArg (fun q => colorMark 12 leftDisk.data rightDisk.data q (stateOf leftDisk rightDisk i)) Q)

/-- The same conclusion directly on the two reduced stage-31 objects and
their original replay character. -/
theorem replay_terminal_solved {E : Type} (φ : E → Bool)
    (X : Realization (replayClosed E) φ (unitPoint leftStage rightStage φ))
    (Q : X.problem.Q = 1) : X.problem.Solved :=
  replay_solved_of_entries φ X Q left_known right_known (fun _ _ => terminal_faces) (terminal_solved φ)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
