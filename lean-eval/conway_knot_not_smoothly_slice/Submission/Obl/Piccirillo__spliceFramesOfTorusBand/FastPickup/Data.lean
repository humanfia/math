-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/FastPickup/Data.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerCertificates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup

abbrev Geometry := ℕ → Vertex × Vertex

def mask {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => f x ||| mask f xs

def flag (i : ℕ) := 1 <<< i

def batch (E : Geometry) (n : Vec) (c : Vertex) (xs : List ℕ) : Bool :=
  xs.all (fun i => decide (delta n c (E i).1 ≤ 0 ∧ delta n c (E i).2 ≤ 0))

/-- Inductive evidence that a bit mask labels edges lying above a plane. -/
inductive Bounds (E : Geometry) (n : Vec) : Vertex → ℕ → Prop where
  | first (c : Vertex) (bits : ℕ) (xs : List ℕ)
      (test : (decide (bits = mask flag xs) && batch E n c xs) = true) :
      Bounds E n c bits
  | extend {old : Vertex} {before : ℕ} (prior : Bounds E n old before)
      (c : Vertex) (bits : ℕ) (xs : List ℕ)
      (test : (decide (bits = before ||| mask flag xs ∧ delta n c old ≤ 0) &&
        batch E n c xs) = true) : Bounds E n c bits

structure Region (E : Geometry) where
  normal : Vec
  cutoff : Vertex
  members : ℕ
  lower : Bounds E normal cutoff members

def region (E : Geometry) (n : Vec) (c : Vertex) (bits : ℕ) (xs : List ℕ)
    (h : (decide (bits = mask flag xs) && batch E n c xs) = true) : Region E :=
  ⟨n, c, bits, .first c bits xs h⟩

def Region.extend {E} (r : Region E) (c : Vertex) (bits : ℕ) (xs : List ℕ)
    (h : (decide (bits = r.members ||| mask flag xs ∧ delta r.normal c r.cutoff ≤ 0) &&
      batch E r.normal c xs) = true) : Region E :=
  ⟨r.normal, c, bits, .extend r.lower c bits xs h⟩

def Region.check {E} (r : Region E) (a c b : Vertex) := decide
  (delta r.normal a r.cutoff < 0 ∧ delta r.normal b r.cutoff < 0 ∧ delta r.normal c r.cutoff < 0)

structure Certificate (E : Geometry) where
  regions : List (Region E)
  edges : List (ℕ × ℕ)

def Certificate.check {E : Geometry} (C : Certificate E) (a c b : Vertex) (active : ℕ) : Bool :=
  let covered := mask Region.members C.regions ||| mask (fun w : ℕ × ℕ => flag w.1) C.edges
  C.regions.all (fun r => r.check a c b) &&
    C.edges.all (fun ⟨i,k⟩ => hintedFace k a c b (E i).1 (E i).2) &&
    decide (active &&& covered = active)

def scan (bits : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => !bits.testBit x && scan (bits ||| flag x) xs

def validTest (xs : List ℕ) (bits : ℕ) := scan 0 xs && decide (mask flag xs = bits)

def starts (E : Geometry) (p : List ℕ) := p.map (fun i => (E i).1)

def Links (E : Geometry) (p : List ℕ) : Prop :=
  p.map (fun i => (E i).2) = (starts E p).rotate 1

/-- The three tags encode an old edge and its two replacements, in polygon order. -/
def enough : List ℕ → Bool
  | _::_::_ => true
  | _ => false

def ear (E : Geometry) (old left right : ℕ) (rest : List ℕ) (m : ℕ) (C : Certificate E) : Bool :=
  let a := (E old).1
  let b := (E old).2
  let c := (E left).2
  let n := middleAxis a c b
  decide ((E left).1 = a ∧ (E right).1 = c ∧ (E right).2 = b ∧ enough rest = true ∧
    delta n a c < 0 ∧ delta n c b < 0) && C.check a c b m

inductive Edit (E : Geometry)
  | rotate (n : ℕ)
  | insert (left right : ℕ) (C : Certificate E)
  | erase (old : ℕ) (C : Certificate E)

def Edit.apply {E} : Edit E → List ℕ → List ℕ
  | .rotate n, p => p.rotate n
  | .insert l r _, _::rest => l::r::rest
  | .erase o _, _::_::rest => o::rest
  | _, p => p

def insertBit (m i : ℕ) := m ||| flag i
def removeBit (m i : ℕ) := m ^^^ flag i

def Edit.bits {E} : Edit E → ℕ → List ℕ → ℕ
  | .insert l r _, m, o::_ => insertBit (insertBit (removeBit m o) r) l
  | .erase o _, m, l::r::_ => insertBit (removeBit (removeBit m l) r) o
  | _, m, _ => m

def Edit.test {E} : Edit E → ℕ → List ℕ → Bool
  | .rotate _, _, _ => true
  | .insert l r C, m, o::rest =>
    let restBits := removeBit m o
    !restBits.testBit r && !(insertBit restBits r).testBit l && ear E o l r rest restBits C
  | .erase o C, m, l::r::rest =>
    let restBits := removeBit (removeBit m l) r
    !restBits.testBit o && ear E o l r rest restBits C
  | _, _, _ => false

def run {E} (p : List ℕ) : List (Edit E) → List ℕ
  | [] => p
  | e::es => run (e.apply p) es

def check {E} (p : List ℕ) (m : ℕ) : List (Edit E) → Bool
  | [] => true
  | e::es => e.test m p && check (e.apply p) (e.bits m p) es

/-- All numerical witnesses for one sequence of ear moves. -/
def Checked (E : Geometry) (s t : List Vertex) : Prop :=
  ∃ (p : List ℕ) (es : List (Edit E)) (m : ℕ), Links E p ∧ validTest p m = true ∧
    check p m es = true ∧ starts E p = s ∧ starts E (run p es) = t

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup
