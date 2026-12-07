-- From DiskSchur/Packed.lean at o161/x0466 19c0990f, adapted there from
-- this LOT tree, o145 at 8620f1f and o059/x0206 at c89802c.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ReplayData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordTape
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ProductWords

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

abbrev Bank := DiskReplay.WordTape

def readBank (b : Bank) (i : Nat) : Nat := b.get i

private def fields (bits : Nat) (b : Bank) (i : Nat) : Nat :=
  ((readBank b (i / 32)) >>> (bits * (i % 32))) % (2 ^ bits)

private def terms (stride coeffBase : Nat) : Nat → Nat → Row
  | 0, _ => []
  | k+1, word =>
    ⟨word % 16384,(word >>> 14) % 128,unzig ((word >>> 21) % coeffBase)⟩ ::
      terms stride coeffBase k (word >>> stride)

/-- A reserved destination prefix selects 32-bit fields for a row containing
larger signed coefficients. The ordinary representation uses 28-bit fields. -/
def unpack (word : Nat) : Row :=
  if word = 0 then [] else if word % 16384 = 16383 then
    let payload := word >>> 14
    if payload = 0 then [] else terms 32 2048 (payload.log2 / 32 + 1) payload
  else terms 28 128 (word.log2 / 28 + 1) word

/-- A hash hit stores the complete input key next to its answer. A miss falls
back to the supplied product, so the hit list can be validated independently. -/
structure Lookup where
  bits : Nat
  probes : Nat
  slots : Bank

def Lookup.key (a b c d e : Nat) : Nat := (((a*256+b)*256+c)*128+d)*128+e

def Lookup.probe (L : Lookup) (k : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i =>
    let v := readBank L.slots i
    if v = 0 then none else if v % 1099511627776 = k + 1 then some (v >>> 40)
    else probe L k fuel ((i+1) % 2^L.bits)

def Lookup.index (L : Lookup) (k : Nat) : Nat :=
  let h := (k * 11400714819323198485) % 18446744073709551616
  (h >>> (64 - L.bits)) % (2^L.bits)

def Lookup.find (L : Lookup) (a b c d e : Nat) : Option (List (Nat × Int)) :=
  if a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 128 ∧ e < 128 then
    let k := key a b c d e
    (probe L k L.probes (L.index k)).map unpackProduct
  else none

def Lookup.withFallback (L : Lookup) (f : ProductTable) : ProductTable := fun a b c d e =>
  match L.find a b c d e with
  | some v => v
  | none => f a b c d e

def Lookup.emptyProduct : ProductTable := fun _ _ _ _ _ => []

/-- Every atomic product needed in this substitution has a recorded table hit. -/
def Lookup.hits (L : Lookup) (m : Nat → Nat) (src : Nat) (p : Pivot) (r : Row) : Bool :=
  r.all fun a => if a.dest = p.upper then
    p.tail.all fun b => (L.find src (m p.upper) (m b.dest) a.dots b.dots).isSome else true

/-- Replay using only hits in the recorded finite product table. The check
fails on a miss regardless of the mathematical value of that product. -/
def Lookup.checked (L : Lookup) (m : Nat → Nat) (src : Nat) (S : Schedule) (limit : Nat) :
    Nat → Row → Option Row
  | 0, r => some r
  | n+1, r =>
    let j := nextPivot S limit r
    if j < limit then
      if L.hits m src (S.pivot j) r then
        L.checked m src S limit n (step (L.withFallback emptyProduct) m src (S.pivot j) r)
      else none
    else some r

structure Stage where
  size : Nat
  count : Nat
  boundarySize : Nat
  patterns : Bank
  vertices : Bank
  roles : Bank
  pivots : Bank
  tails : Bank
  input : Bank
  retained : Bank
  lookup : Lookup

def Stage.vertex (S : Stage) (i : Nat) : Nat := fields 24 S.vertices i

def Stage.matching (S : Stage) (i : Nat) : Nat := S.vertex i >>> 16

def Stage.rawMatching (S : Stage) (i : Nat) : Nat := readBank S.patterns (S.matching i)

/-- Zero means survivor. An odd role encodes an upper, an even nonzero role a lower. -/
def Stage.role (S : Stage) (i : Nat) : Nat := if i < S.size then fields 16 S.roles i else 0

def Stage.rank (S : Stage) (i : Nat) : Nat :=
  let tag := S.role i
  if tag % 2 = 1 then tag / 2 else S.count

def Stage.pivot (S : Stage) (j : Nat) : Pivot :=
  let v := fields 29 S.pivots j
  ⟨v % 16384,(v >>> 14) % 16384,if (v >>> 28) = 0 then 1 else -1,unpack (readBank S.tails j)⟩

def Stage.schedule (S : Stage) : Schedule := ⟨S.count,S.rank,S.pivot⟩

def Stage.before (S : Stage) (i : Nat) : Row := unpack (readBank S.input i)

def Stage.after (S : Stage) (i : Nat) : Row := unpack (readBank S.retained i)

/-- Replay one expanded column. Destinations removed as pivot lowers have
already been projected out. Upper source columns are outside the Schur block. -/
def Stage.sourceCheck (S : Stage) (i : Nat) : Bool :=
  let tag := S.role i
  if tag % 2 = 1 then true else
    let survivor := tag = 0
    let limit := if survivor then S.count else (tag-2)/2
    let expected := if survivor then S.after i else pivotRow (S.pivot limit)
    decide (S.lookup.checked S.matching (S.matching i) S.schedule limit limit (S.before i) = some expected)

def Stage.blockCheck (S : Stage) (start len : Nat) : Bool :=
  (List.range len).all (fun k => S.sourceCheck (start+k))

def Stage.pivotCheck (S : Stage) (j : Nat) : Bool :=
  let p := S.pivot j
  decide (S.role p.lower = 2*j+2 ∧ S.role p.upper = 2*j+1 ∧
    S.matching p.lower = S.matching p.upper ∧ S.vertex p.lower + 256 = S.vertex p.upper ∧
    p.lower < S.size ∧ p.upper < S.size) &&
    p.tail.all (fun t => decide (j < S.rank t.dest))

/-- Check the role assigned to every original source, and the fact that the
recorded row of a survivor has targets only in the final retained set. -/
def Stage.roleCheck (S : Stage) (i : Nat) : Bool :=
  let tag := S.role i
  if tag = 0 then (S.after i).all fun t => decide (t.dest ≤ S.size ∧ S.role t.dest = 0)
  else if tag % 2 = 1 then decide (tag/2 < S.count ∧ (S.pivot (tag/2)).upper = i)
  else decide ((tag-2)/2 < S.count ∧ (S.pivot ((tag-2)/2)).lower = i)

structure Stage.Certified (S : Stage) : Prop where
  columns : ∀ i < S.size, S.sourceCheck i = true
  roles : ∀ i < S.size, S.roleCheck i = true
  pivots : ∀ j < S.count, S.pivotCheck j = true

def Stage.metadata (S : Stage) (start len : Nat) : Bool :=
  (List.range len).all fun k =>
    (if start+k < S.size then S.roleCheck (start+k) else true) &&
    (if start+k < S.count then S.pivotCheck (start+k) else true)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
