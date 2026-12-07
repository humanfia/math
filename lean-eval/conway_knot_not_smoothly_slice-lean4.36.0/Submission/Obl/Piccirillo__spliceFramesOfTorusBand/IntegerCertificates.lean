-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/IntegerCertificates.lean.
-- The homogeneous triangle and edit computations are adapted from o132/x0289 at 878a6ad.
-- The certified coordinate ranks and bounded edit programs are from o147/x0324 at bcc7bdd.
import Mathlib.Data.List.Defs
import Mathlib.Data.Int.Notation

/-! Numerical certificates for local edits of rational space polygons. -/

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

/-- Integer numerator coordinates. -/
structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Inhabited

/-- Homogeneous coordinates, with the positive denominator stored minus one. -/
structure Vertex extends Vec where
  predDen : ℕ
  deriving DecidableEq, Inhabited

def Vertex.den (p : Vertex) : ℤ := (p.predDen : ℤ) + 1

def Vec.cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

def Vec.add (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩

def Vec.neg (a : Vec) : Vec := ⟨-a.x,-a.y,-a.z⟩

def Vec.dot (a b : Vec) : ℤ := a.x*b.x + a.y*b.y + a.z*b.z

def dif (p q : Vertex) : Vec :=
  ⟨p.x*q.den-q.x*p.den,p.y*q.den-q.y*p.den,p.z*q.den-q.z*p.den⟩

/-- The sign of the difference between two projected coordinates. -/
def delta (l : Vec) (p q : Vertex) := l.dot p.toVec * q.den - l.dot q.toVec * p.den

def upper (l : Vec) (a b : Vertex) := if delta l a b < 0 then b else a

/-- A supporting plane at the three vertices may touch the first or last
point of the complementary arc. Its open edges stay on the far side. -/
def separates (l : Vec) (a c b p q : Vertex) : Bool :=
  let top := upper l (upper l a b) c
  let u := delta l top p
  let v := delta l top q
  decide ((u < 0 ∨ u ≤ 0 ∧ p = b) ∧ (v < 0 ∨ v ≤ 0 ∧ q = a) ∧ (u < 0 ∨ v < 0))

/-- Select one of the face and edge directions used by the separation test. -/
def hintAxis (j : ℕ) (a c b p q : Vertex) : Vec :=
  let u := dif c a
  let v := dif b c
  let w := dif b a
  let e := dif q p
  let n := u.cross v
  match j with
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨0,0,1⟩
  | 3 => n
  | 4 => u.cross e
  | 5 => v.cross e
  | 6 => w.cross e
  | 7 => n.cross u
  | 8 => n.cross v
  | 9 => n.cross w
  | 10 => n.cross e
  | 11 => u
  | 12 => v
  | 13 => w
  | 14 => e
  | 15 => (w.cross e).cross w
  | 16 => (w.cross (dif p a)).cross w
  | _ => (w.cross e).cross e

def hintedFace (h : ℕ) (a c b p q : Vertex) : Bool :=
  let axis := hintAxis (h / 2) a c b p q
  separates (if h % 2 = 0 then axis else axis.neg) a c b p q

def middleAxis (a c b : Vertex) : Vec :=
  let u := dif c a
  let v := dif b c
  let n := u.cross v
  if n = ⟨0,0,0⟩ then u else (v.cross n).add (n.cross u)

namespace RankedMovie

/-- A coordinate numerator, matched with the vertex's positive denominator. -/
def numerator (v : Vertex) (i : Fin 3) : ℤ :=
  match i with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

def difference (i : Fin 3) (a b : Vertex) : ℤ :=
  numerator a i * b.den - numerator b i * a.den

/-- A balanced search through the representatives of a coordinate order. -/
inductive Lookup where
  | leaf (v : Vertex)
  | branch (splitAt : ℕ) (left right : Lookup)

def Lookup.get : Lookup → ℕ → Vertex
  | .leaf v, _ => v
  | .branch k l r, n => if n < k then l.get n else r.get n

structure Axis (i : Fin 3) where
  size : ℕ
  data : Lookup
  ordered : ∀ n : Fin (size - 1), difference i (data.get n.val) (data.get (n.val + 1)) < 0

abbrev Chart := (i : Fin 3) → Axis i

structure Label where
  vertex : Vertex
  x : ℕ
  y : ℕ
  z : ℕ

def Label.rank (v : Label) (i : Fin 3) :=
  match i with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

def Chart.Valid (C : Chart) (v : Label) : Prop :=
  ∀ i : Fin 3, v.rank i < (C i).size ∧ difference i ((C i).data.get (v.rank i)) v.vertex = 0

scoped instance instValidDecidable (C : Chart) (v : Label) : Decidable (C.Valid v) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, v.rank i < (C i).size ∧
    difference i ((C i).data.get (v.rank i)) v.vertex = 0))

abbrev Mark (C : Chart) := {v : Label // C.Valid v}

variable {C : Chart}

def Mark.vertex (v : Mark C) := v.val.vertex

structure Range where
  lo : ℕ
  hi : ℕ

def span (a c b : ℕ) : Range := ⟨min a (min c b), max a (max c b)⟩

def Range.misses (s : Range) (p q : ℕ) : Bool :=
  (s.hi < p && s.hi < q) || (p < s.lo && q < s.lo)

structure Box where
  x : Range
  y : Range
  z : Range

def bounds (a c b : Label) : Box :=
  ⟨span a.x c.x b.x, span a.y c.y b.y, span a.z c.z b.z⟩

def Box.misses (s : Box) (p q : Label) : Bool :=
  s.x.misses p.x q.x || s.y.misses p.y q.y || s.z.misses p.z q.z

/-- Most complementary edges clear an axis-aligned box in coordinate rank space.
Only the other edges require a homogeneous separating plane. -/
def testFace (box : Box) (a c b p q : Mark C) (h offset : ℕ) : Bool :=
  box.misses p.val q.val || hintedFace ((h >>> offset) % 64) a.vertex c.vertex b.vertex p.vertex q.vertex

def testEdges (box : Box) (a c b p : Mark C) (h offset : ℕ) : List (Mark C) → Bool
  | [] => testFace box a c b p a h offset
  | q::xs => testFace box a c b p q h offset && testEdges box a c b q h (offset + 6) xs

def ear (a c b : Mark C) (xs : List (Mark C)) (h : ℕ) : Bool :=
  let axis := middleAxis a.vertex c.vertex b.vertex
  !xs.isEmpty && decide (delta axis a.vertex c.vertex < 0 ∧ delta axis c.vertex b.vertex < 0) &&
    testEdges (bounds a.val c.val b.val) a c b b h 0 xs

inductive Edit (C : Chart) where
  | rotate (n : ℕ)
  | insert (v : Mark C) (hint : ℕ)
  | erase (hint : ℕ)

def Edit.act : Edit C → List (Mark C) → List (Mark C)
  | .rotate k, p => p.rotate k
  | .insert v _, a::xs => a::v::xs
  | .erase _, a::_::xs => a::xs
  | _,p => p

def Edit.check : Edit C → List (Mark C) → Bool
  | .rotate _, _ => true
  | .insert v h, a::b::xs => ear a v b xs h
  | .erase h, a::c::b::xs => ear a c b xs h
  | _,_ => false

def run (p : List (Mark C)) : List (Edit C) → List (Mark C)
  | [] => p
  | e::es => run (e.act p) es

def check (p : List (Mark C)) : List (Edit C) → Bool
  | [] => true
  | e::es => e.check p && check (e.act p) es

/-- The recorded edits pass their triangle tests and end at the stated vertex list. -/
def Certificate {C : Chart} (p q : List (Mark C)) : Prop :=
  ∃ es : List (Edit C), check p es = true ∧ (run p es).map Mark.vertex = q.map Mark.vertex

end RankedMovie

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
