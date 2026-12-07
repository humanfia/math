-- From DiskSchur/Rows.lean at o161/x0466 19c0990f, adapted there from
-- this LOT tree, o145 at 8620f1f and o059/x0206 at c89802c.

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

structure Term where
  dest : Nat
  dots : Nat
  coeff : Int
  deriving DecidableEq, Inhabited, Repr

abbrev Row := List Term
abbrev ProductTable := Nat → Nat → Nat → Nat → Nat → List (Nat × Int)

def Term.key (t : Term) : Nat × Nat := (t.dest,t.dots)

def Row.collect (a : Term) (r : Row) : Row :=
  if a.coeff = 0 then r else match r with
  | [] => [a]
  | b :: s => if a.key = b.key then
      if a.coeff + b.coeff = 0 then s else {a with coeff := a.coeff+b.coeff} :: s
    else a :: b :: s

private def termLE (a b : Term) : Bool :=
  if a.dest = b.dest then a.dots ≤ b.dots else a.dest ≤ b.dest

def Row.insertTerm (a : Term) : Row → Row
  | [] => collect a []
  | b :: r => if termLE a b then collect a (b :: r) else b :: insertTerm a r

/-- Store at most one nonzero coefficient per destination and dot mask. The
insertion recurses on the input list and reduces directly in the kernel. -/
def normalize (r : Row) : Row := r.foldr Row.insertTerm []

/-- Replace a pair of successive terms by its expansion on their composite
matching. The signed factor is the negative inverse of the pivot. -/
def productTerms (T : ProductTable) (src mid : Nat) (matching : Nat → Nat)
    (factor : Int) (a b : Term) : Row :=
  (T src mid (matching b.dest) a.dots b.dots).map fun p =>
    ⟨b.dest,p.1,factor*a.coeff*b.coeff*p.2⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
