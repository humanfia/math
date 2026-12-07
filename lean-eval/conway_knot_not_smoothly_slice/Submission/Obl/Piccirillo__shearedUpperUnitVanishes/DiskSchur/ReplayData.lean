-- From DiskSchur/Replay.lean at o161/x0466 19c0990f, adapted there from
-- this LOT tree, o145 at 8620f1f and o059/x0206 at c89802c.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.RowsData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- The tail contains all retained destinations of the pivot source except for
the signed identity at its pivot target. -/
structure Pivot where
  lower : Nat
  upper : Nat
  sign : Int
  tail : Row
  deriving Inhabited

def pivotRow (p : Pivot) : Row := normalize (⟨p.upper,0,p.sign⟩ :: p.tail)

/-- Replace the coefficient going to a pivot target by its Schur update at
all destinations in the tail. This also updates the extra marked destination. -/
def redirect (T : ProductTable) (matching : Nat → Nat) (src : Nat) (p : Pivot) (t : Term) : Row :=
  if t.dest = p.upper then
    p.tail.flatMap (productTerms T src (matching p.upper) matching (-p.sign) t)
  else [t]

def step (T : ProductTable) (matching : Nat → Nat) (src : Nat) (p : Pivot) (r : Row) : Row :=
  normalize (r.flatMap (redirect T matching src p))

/-- Rank is the pivot number for an eliminated upper generator, or the total
number of pivots for an ordinary surviving destination. -/
structure Schedule where
  count : Nat
  rank : Nat → Nat
  pivot : Nat → Pivot

def nextPivot (S : Schedule) (limit : Nat) (r : Row) : Nat :=
  r.foldl (fun n t => min n (S.rank t.dest)) limit

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
