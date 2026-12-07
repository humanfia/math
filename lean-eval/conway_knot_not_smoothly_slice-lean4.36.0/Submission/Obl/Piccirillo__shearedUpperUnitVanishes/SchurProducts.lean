-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurProducts.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecord
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

open ColorBundle CompanionScan DiskReplay

/-- The disk values on each occupied slot and the packed lookup at its
recorded key suffice for the marked cancellation. -/
theorem Record.reduceFromRecorded {r : Bool} {j : Fin 32} {S : Stage}
    {p : Products.Stage} {x y : DiskReplay.Table} (R : Record S p x y)
    (ex : placed r j x = x) (ey : placed r j y = y)
    (keys : ∀ i < 2^p.bits, Products.slotCheck p (Products.recorded p) i = true)
    (colors : ∀ i < 2^p.bits, Products.colorSlot p i = true) :
    Reduces (canonical r j x) (canonical r j y) := by
  apply R.reduceWith ex ey
  apply modelFromSlots S R.certified R.names (Products.recorded p)
  · intro i hi
    have b : i < 2^S.productData.bits := hi
    change Products.slotCheck S.productData (Products.recorded p) i = true
    rw [R.product] at b ⊢
    exact keys i b
  · rw [R.product]
    exact colors

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
