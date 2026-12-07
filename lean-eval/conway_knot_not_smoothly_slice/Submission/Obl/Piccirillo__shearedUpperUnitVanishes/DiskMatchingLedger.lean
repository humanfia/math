-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchingLedger.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching

/-- Rows are indexed by an old matching and the choice of smoothing. The low
byte of each record names the next matching. Four 64-bit words encode the
component and forest maps, followed by the newly closed component index. -/
structure Ledger where
  layout : Layout
  before : Array ℕ
  after : Array ℕ
  moves : Array ℕ

def Ledger.record (L : Ledger) (i : ℕ) (vertical : Bool) : ℕ :=
  L.moves.getD (2*i + (if vertical then 0 else 1)) 0

def Ledger.next (L : Ledger) (i : ℕ) (vertical : Bool) : ℕ := L.record i vertical % 256

def Ledger.transition (L : Ledger) (i : ℕ) (vertical : Bool) : Move :=
  let d := L.record i vertical
  ⟨L.before.getD i 0,vertical,L.after.getD (d % 256) 0,(d >>> 8) % 2^64,
    (d >>> 72) % 2^64,(d >>> 136) % 2^64,(d >>> 200) % 2^64,d >>> 264⟩

def Ledger.RowOK (L : Ledger) (i : ℕ) (vertical : Bool) : Prop :=
  L.next i vertical < L.after.size ∧ ForestOK L.layout (L.transition i vertical) ∧
    OutputOK L.layout (L.transition i vertical)

scoped instance (L : Ledger) (i : ℕ) (vertical : Bool) : Decidable (L.RowOK i vertical) := by
  unfold Ledger.RowOK
  infer_instance

def Ledger.Valid (L : Ledger) : Prop := ∀ i : Fin L.before.size, ∀ v : Bool, L.RowOK i.val v

scoped instance (L : Ledger) : Decidable L.Valid := by unfold Ledger.Valid; infer_instance

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger
