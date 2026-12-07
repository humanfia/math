-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ReplayTables.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalTables
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ReplayReader
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TypedRows

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open ColorBundle SemanticDisk
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

abbrev leftStage := ReplaySemanticDisk.table DiskReplay.left31Reduced (-7)
abbrev rightStage := ReplaySemanticDisk.table DiskReplay.right31Reduced 3

theorem leftStage_eq : leftStage = leftDisk := by
  change Table.mk _ _ _ _ _ = Table.mk _ _ _ _ _
  congr 1
  exact (data_replay DiskReplay.left31Reduced).symm

theorem rightStage_eq : rightStage = rightDisk := by
  change Table.mk _ _ _ _ _ = Table.mk _ _ _ _ _
  congr 1
  exact (data_replay DiskReplay.right31Reduced).symm

/-- The object and maps at the end of both signed pivot tapes, sewn along
their twelve equally numbered ports. -/
abbrev replayClosed (E : Type) :=
  (finalCharts 12 E).assembly.paste (ReplaySemanticDisk.read DiskReplay.left31Reduced (-7))
    (ReplaySemanticDisk.read DiskReplay.right31Reduced 3)
    (ident ((finalCharts 12 E).joined (oriented 12 leftStage) (oriented 12 rightStage)))


private theorem solved_paste {E : Type} {L R : Table}
    (hL : L = leftDisk) (hR : R = rightDisk)
    {a : Marked (gens 12 L) (oriented 12 L)} {b : Marked (gens 12 R) (oriented 12 R)}
    (ha : a = SemanticDisk.read (atWidth 12 L)) (hb : b = SemanticDisk.read (atWidth 12 R))
    (φ : E → Bool) (X : Realization ((finalCharts 12 E).assembly.paste a b
      (ident ((finalCharts 12 E).joined (oriented 12 L) (oriented 12 R)))) φ (unitPoint L R φ))
    (Q : X.problem.Q = 1)
    (sol : ∀ Y : Realization (closedDisks 12 E leftDisk rightDisk) φ (unitPoint leftDisk rightDisk φ),
      Y.problem.Q = 1 → Y.problem.Solved) : X.problem.Solved := by
  subst L R a b
  exact sol X Q

theorem replay_solved_of_entries {E : Type} (φ : E → Bool)
    (X : Realization (replayClosed E) φ (unitPoint leftStage rightStage φ)) (Q : X.problem.Q = 1)
    (l : ∀ x : Site leftDisk, (leftDisk.data.vertex x.val.val).matching ∈ terminalCodes)
    (r : ∀ x : Site rightDisk, (rightDisk.data.vertex x.val.val).matching ∈ terminalCodes)
    (faces : ∀ a b, a ∈ terminalCodes → b ∈ terminalCodes → faceCheck 12 a b = true)
    (sol : ∀ Y : Realization (closedDisks 12 E leftDisk rightDisk) φ (unitPoint leftDisk rightDisk φ),
      Y.problem.Q = 1 → Y.problem.Solved) : X.problem.Solved := by
  have chars (T : Table) (w : T.width = 12)
      (vertex : ∀ x : Site T, (T.data.vertex x.val.val).matching ∈ terminalCodes)
      (mark : T.data.oriented ∈ terminalCodes) :
      readWith T (ReplaySemanticDisk.character T.width) = SemanticDisk.read T := by
    apply read_replay T (· ∈ terminalCodes) vertex mark
    · simpa only [w] using faces
    · intro a ha j
      exact (bound_known a ha ⟨j.val,j.isLt.trans_eq w⟩).trans_eq w.symm
  have hl := chars leftDisk rfl l left_mark_known
  have hr := chars rightDisk rfl r right_mark_known
  have left' : readWith (atWidth 12 leftStage) (ReplaySemanticDisk.character 12) =
      SemanticDisk.read (atWidth 12 leftStage) := by rw [leftStage_eq]; exact hl
  have right' : readWith (atWidth 12 rightStage) (ReplaySemanticDisk.character 12) =
      SemanticDisk.read (atWidth 12 rightStage) := by rw [rightStage_eq]; exact hr
  exact solved_paste leftStage_eq rightStage_eq left' right' φ X Q sol


end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
