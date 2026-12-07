-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/LedgerSeamChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.GeneralDiskWiring
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.LedgerSeamChart

open PackedDiskMatching DiskSeamColors DiskWiring
open ColorBundle
open scoped Classical
noncomputable section

/-- The seam variables are colors on the original numbered slots. A lift
identifies the two occurrences of each joined wire and fixes the outer colors. -/
def wiring (G : Layout) : Wiring (Fin G.before) (Fin 4) (Fin G.after) where
  Lift φ := Extension G φ
  finiteLift _ := Fintype.ofFinite _
  left := leftRead
  right := rightRead

def recorded {G : Layout} {T : Move} (F : ForestOK G T) (O : OutputOK G T) :
    SeamChart (wiring G) O.oldMatch.mate (quadMate T.vertical) where
  mate := O.newMatch.mate
  count := ClosedCount T
  colors := DiskWiring.chart F O

/-- A total choice of charts, including for arbitrary input functions. -/
def unrestricted (G : Layout) (bound : ∀ k : Fin G.after, outputAt G k.val < Size G) : Charts (wiring G) :=
  fun p q => {
    mate := GeneralDiskWiring.componentRep (GeneralDiskWiring.atBoundary G p q bound)
    count := Nat.card (GeneralDiskWiring.Internal (GeneralDiskWiring.atBoundary G p q bound))
    colors := GeneralDiskWiring.seamChart G p q bound
  }

variable (L : DiskMatchingLedger.Ledger)

theorem row_forest {i : ℕ} {v : Bool} (h : L.RowOK i v) : ForestOK L.layout (L.transition i v) := h.2.1

theorem row_output {i : ℕ} {v : Bool} (h : L.RowOK i v) : OutputOK L.layout (L.transition i v) := h.2.2

def row {i : ℕ} {v : Bool} (h : L.RowOK i v) :
    SeamChart (wiring L.layout) (row_output L h).oldMatch.mate (quadMate v) :=
  recorded (row_forest L h) (row_output L h)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.LedgerSeamChart
