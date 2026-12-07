-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurReduction.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurView

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
open ColorBundle CompanionScan CompanionFrontiers
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

variable (r : Bool) (j : Fin 32) {S : Stage}

/-- Identify both ends of the Gaussian sequence with the actual incoming
disk tables, on the geometric frontier and the single oriented target. -/
theorem reduce_tables (C : S.Certified) (M : Model S (frontier r j).length)
    (x y : DiskReplay.Table) (gx : S.ViewChecked false (view (placed r j x)))
    (gy : S.ViewChecked true (view (placed r j y)))
    (bx : MarkBound (placed r j x)) (by' : MarkBound (placed r j y)) :
    Reduces (canonical r j x) (canonical r j y) := by
  let X := placed r j x
  let Y := placed r j y
  let q := OrientedDiskScan.quantum r j
  let O := CompanionScan.orientation r j
  let d := M.input X
  let ix := inverseNumbering (numbering gx C q)
  let iy := numbering gy C q
  have first : Edit (canonical r j x) (S.remaining _ O d 0) := by
    apply ix.edit
    · intro φ z a
      exact M.differential gx q φ (ix.fiber φ z) (ix.fiber φ a)
    · intro φ o a
      exact M.marked gx q φ o (ix.fiber φ a) bx
  have role (a : (SemanticDisk.generators (ReplaySemanticDisk.table Y q)).Gen) :
      S.role a.val.val = 0 :=
    (C.terminal (iy.index a).val).1 (iy.index a).property
  have last : Edit (S.remaining _ O d S.count) (canonical r j y) := by
    apply iy.edit
    · intro φ z a
      exact (M.differential gy q φ z a).symm.trans
        (gx.reduced gy C (M.eval φ) M.slots _ (iy.index z.val).val.isLt.le (role z.val)
          _ (iy.index a.val).val.isLt (role a.val)).symm
    · intro φ o a
      exact (M.marked gy q φ o a by').symm.trans
        (gx.reduced gy C (M.eval φ) M.slots S.size le_rfl (by simp [Stage.role])
          _ (iy.index a.val).val.isLt (role a.val)).symm
  exact .trans (.single first) (.trans (C.sequence O d (M.pivots gx C) _ le_rfl) (.single last))

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
