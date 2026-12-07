-- Physical lookup tables and child indices from DiskLookup at o161/x0466 c6db5bec,
-- adapted there from LOT o134/x0351, 54fca99.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTableData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

/-- Displacement table for a constant-time guess at the slot of a query.
The decoded key is compared before using any guessed entry. -/
structure IndexHint where
  bucketCount : Nat
  slotCount : Nat
  prime₁ : Nat
  prime₂ : Nat
  shift : WordTape
  slot : WordTape
  deriving Inhabited

structure Book where
  size : Nat
  keys : WordTape
  values : WordTape
  index : IndexHint
  deriving Inhabited

structure Lookups where
  portBook : Book
  liftBook : Book
  deriving Inhabited

/-- Explicit basis renumbering supplied with one crossing extension. An offset
is the first child of the given parent and smoothing bit. -/
structure IndexChart where
  parents : WordTape
  offsets : WordTape

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
