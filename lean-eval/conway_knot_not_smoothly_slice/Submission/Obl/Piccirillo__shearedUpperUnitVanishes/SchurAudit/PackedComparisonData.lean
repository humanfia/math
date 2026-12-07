-- Numerical endpoint comparison from SchurAudit/PackedComparison.lean on
-- o161/x0466 at 3777de19, adapted there from LOT o145 at 08bbd42e.
-- The cumulative count directory is from SchurAudit/CountedEdges.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.EndpointData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit

def code (a : Term) := 128*a.dest+a.dots

def sortedAfter (last : Nat) : Row → Bool
  | [] => true
  | t :: ts => decide (last < code t) && sortedAfter (code t) ts

def sorted : Row → Bool
  | [] => true
  | t :: ts => sortedAfter (code t) ts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Counted

/-- For each column term the first tape gives its ordinal in the incoming
row. The second records cumulative column counts minus row counts, shifted
by a constant so that all entries are natural numbers. -/
structure Balance where
  ordinal : Bank
  prefixes : Bank

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Counted

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.PackedComparison

open DiskReplay Counted

/-- Read one 24-bit incoming entry. A nonzero remaining word certifies that
the ordinal is below the length, even when its individual field is zero. -/
def slotMatches (t : Table) (z k i d : Nat) (c : Int) : Bool :=
  if z == t.size then decide ((view t).mark[k]? = some ⟨i,d,c⟩) else
    let s := entry t.rows z >>> (24*k)
    s != 0 && s % 8192 == i && (s >>> 13) % 64 == d && ((((s >>> 19) % 32 : Nat) : Int)-16) == c

/-- Check the forward inclusion and count its retained terms in one pass. -/
def count (t : Table) (keep : Nat → Bool) (limit i : Nat) : Row → Nat → Option Nat
  | [],_ => some 0
  | a :: xs,p =>
    if keep a.dest then
      if a.dest < limit && slotMatches t a.dest (p%256) i a.dots a.coeff then
        (count t keep limit i xs (p >>> 8)).map Nat.succ
      else none
    else count t keep limit i xs (p >>> 8)

/-- Set bits are the discarded source or target IDs for this projection. -/
structure Masks where
  columns : Nat
  rows : Nat

def allowed (size mask i : Nat) : Bool :=
  if i < size then (mask >>> i) % 2 == 0 else true

def column (S : Stage) (f : Bool) (t : Table) (b : Balance)
    (cols rows : Nat → Bool) (n : Nat) : Option Nat :=
  if n < S.size ∧ cols n = true then
    if sorted (S.columnsAt f n) then
      count t rows (S.size+1) n (S.columnsAt f n) (readBank b.ordinal n)
    else none
  else some 0

def body (S : Stage) (f : Bool) (t : Table) (b : Balance)
    (cols rows : Nat → Bool) (n : Nat) : Bool :=
  (if n < S.size then decide ((view t).vertexWord n = S.expectedVertex f n ∧
    S.rawVertexWord n ≠ 0) else true) &&
  (if rows n then sorted ((view t).incoming n) else true) &&
  (match column S f t b cols rows n with
    | none => false
    | some c =>
      let inLength := if rows n then ((view t).incoming n).countP (fun a => cols a.dest) else 0
      readBank b.prefixes (n+1) + inLength == readBank b.prefixes n + c)

def atRow (S : Stage) (f : Bool) (t : Table) (b : Balance) (m : Masks) (n : Nat) :=
  let cols := allowed S.size m.columns
  let rows := allowed S.size m.rows
  (cols n == S.keepColumn f n && rows n == S.keepRow f n) && body S f t b cols rows n

def page (S : Stage) (f : Bool) (t : Table) (b : Balance) (m : Masks) (lo len : Nat) :=
  (List.range len).all fun j => if lo+j ≤ S.size then atRow S f t b m (lo+j) else true

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.PackedComparison
