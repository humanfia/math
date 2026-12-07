-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurRecord.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurModel
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurReduction

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
open ColorBundle CompanionScan CompanionFrontiers
noncomputable section

theorem Record.reduceWith {r : Bool} {j : Fin 32} {S : Stage}
    {p : DiskReplay.Products.Stage} {x y : DiskReplay.Table} (R : Record S p x y)
    (ex : placed r j x = x) (ey : placed r j y = y)
    (model : Model S S.boundarySize) :
    Reduces (canonical r j x) (canonical r j y) := by
  have hx : S.ViewChecked false (view (placed r j x)) := ex.symm ▸ R.input
  have hy : S.ViewChecked true (view (placed r j y)) := ey.symm ▸ R.output
  have width : (frontier r j).length = S.boundarySize := hx.width
  have M : Model S (frontier r j).length := by rw [width]; exact model
  exact reduce_tables r j R.certified M x y hx hy R.xmark R.ymark

theorem Record.reduction {r : Bool} {j : Fin 32} {S : Stage}
    {p : DiskReplay.Products.Stage} {x y : DiskReplay.Table} (R : Record S p x y)
    (ex : placed r j x = x) (ey : placed r j y = y)
    (mul : ∀ i < 2^p.bits, DiskReplay.Products.slotCheck p (DiskReplay.Products.mult p) i = true)
    (col : ∀ i < 2^p.bits, DiskReplay.Products.colorSlot p i = true) :
    Reduces (canonical r j x) (canonical r j y) := by
  apply R.reduceWith ex ey
  apply physicalModel S R.certified R.names <;> rw [R.product]
  · exact mul
  · exact col

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
