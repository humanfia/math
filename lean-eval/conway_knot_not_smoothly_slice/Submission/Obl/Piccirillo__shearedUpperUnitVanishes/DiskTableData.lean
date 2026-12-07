-- Physical disk tables from DiskTable.lean and DiskSurface.lean at o161/x0466
-- 3777de19, adapted there from LOT o134/x0351, e7a49bd and 03f79ee.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordTape

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

/-- Four bits per port, containing its partner in the boundary matching. -/
abbrev Matching := Nat

structure Term where
  src : Nat
  dots : Nat
  coeff : Int
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

def entry (a : Pages) (i : Nat) := a.get i

structure Table where
  size : Nat
  vertices : Pages
  rows : Pages
  oriented : Matching
  mark : List Term
  boundary : List Nat
  deriving Inhabited

structure Crossing where
  negative : Bool
  ports : List Nat
  deriving Repr, BEq, Inhabited

def emptyDisk : Table :=
  ⟨1, .block 15 16448, .block 0 0, 0, [⟨0,0,1⟩], []⟩

/-- Port positions shared by every query at a crossing. -/
structure Layout where
  size : Nat
  oldSize : Nat
  seams : List (Nat × Nat)
  outerPorts : List Nat
  deriving Repr, DecidableEq, Inhabited

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
