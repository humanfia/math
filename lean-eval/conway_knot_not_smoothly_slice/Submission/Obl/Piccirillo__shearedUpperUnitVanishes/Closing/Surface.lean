-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Surface.lean.
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

/-- Four bits record the other end of the arc at each port. -/
def mate (m i : ℕ) : ℕ := (m >>> (4*i)) % 16

/-- Join the two classes by retaining the smaller representative. -/
def joinPorts (t : Array ℕ) (i j : ℕ) : Array ℕ :=
  let a := t.getD i i
  let b := t.getD j j
  if a = b then t else t.map fun k => if k = max a b then min a b else k

def representatives (n : ℕ) (ms : List ℕ) : Array ℕ :=
  let ports := List.range n
  ms.foldl (fun table m => ports.foldl (fun t i =>
    let j := mate m i
    if i < j then joinPorts t i j else t) table) ports.toArray

/-- Component masks of the given matchings, ordered by their least port. -/
def representativeMasks (n : ℕ) (ms : List ℕ) : List ℕ :=
  let t := representatives n ms
  let ports := List.range n
  (ports.filter (fun i => t.getD i n == i)).map fun i =>
    (ports.filter (fun j => t.getD j n == i)).foldl (fun a j => a ||| (1 <<< j)) 0

/-- Alternating around a component of two superposed perfect matchings
visits both ends of each arc in order. -/
def follow (a b start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, seen => seen
  | fuel+1, i, seen =>
    let j := mate a i
    let next := mate b j
    let covered := seen ||| (1 <<< i) ||| (1 <<< j)
    if next = start then covered else follow a b start fuel next covered

def leastBit (m : ℕ) := m ^^^ (m &&& (m-1))

private def enumerateCircles (n a b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, left =>
    if left = 0 then [] else
      let i := (leastBit left).log2
      let c := follow a b i n i 0
      c :: enumerateCircles n a b k (left ^^^ (c &&& left))

def doubleCircles (n a b : ℕ) := enumerateCircles n a b n (2^n-1)

def mergeMask (groups : List ℕ) (v : ℕ) : List ℕ :=
  let (met, off) := groups.partition (fun m => (m &&& v) != 0)
  met.foldl (· ||| ·) v :: off

def circles (n : ℕ) : List ℕ → List ℕ
  | [a,b] => doubleCircles n a b
  | [a,b,r,s] => ((doubleCircles n r s).foldl mergeMask (doubleCircles n a b)).insertionSort
      (fun i j => leastBit i ≤ leastBit j)
  | ms => representativeMasks n ms

/-- Mask of the positions in a boundary list belonging to a component. -/
def slots (boundary : List ℕ) (component : ℕ) : ℕ :=
  boundary.foldr (fun c k => 2*k + ((c &&& component) != 0).toNat) 0

def pop (x : ℕ) := x.bitIndices.length

structure Piece where
  ports : ℕ
  leftDots : ℕ
  rightDots : ℕ
  inputs : ℕ
  outputs : ℕ
  genus : ℕ
  deriving Repr, DecidableEq

structure Surface where
  inputCount : ℕ
  outputCount : ℕ
  pieces : List Piece
  deriving Repr, DecidableEq

/-- Close a dotted disk from a to b against one from r to s. Each common
port glues one interval. Each circle of (a,b) or (r,s) contributes one disk.
Euler characteristic determines the genus of each component. -/
def surface (n a b r s : ℕ) : Surface :=
  let f := circles n [a,b]
  let g := circles n [r,s]
  let src := circles n [a,r]
  let dst := circles n [b,s]
  let pieces := (circles n [a,b,r,s]).map fun c =>
    let i := slots src c
    let o := slots dst c
    let l := slots f c
    let h := slots g c
    let genus := (2 + pop c - (pop i + pop o + pop l + pop h)) / 2
    (⟨c,l,h,i,o,genus⟩ : Piece)
  ⟨src.length, dst.length, pieces⟩

def Piece.diskPower (p : Piece) : ℕ := pop p.ports - (pop p.leftDots + pop p.rightDots)

def Piece.signPower (p : Piece) (l r x y : ℕ) : ℕ :=
  pop (l &&& p.leftDots) + pop (r &&& p.rightDots) + pop (x &&& p.inputs) +
    pop (y &&& p.outputs)

/-- In the Lee algebra, taking an output coefficient pairs its unit labels
with X. Modulo two their count is the output count plus its X count.
A handle contributes another X and a scalar factor of two. -/
def Piece.entry (p : Piece) (l r x y : ℕ) : ℤ :=
  if (p.genus + pop p.outputs + p.signPower l r x y) % 2 = 1 then (2 : ℤ) ^ p.genus else 0

def Surface.entry (S : Surface) (l r x y : ℕ) : ℤ :=
  (S.pieces.map fun p => p.entry l r x y).prod

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
