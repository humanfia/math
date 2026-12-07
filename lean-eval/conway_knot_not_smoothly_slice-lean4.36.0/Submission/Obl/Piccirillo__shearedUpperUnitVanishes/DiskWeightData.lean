-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskWeightData.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTable

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskWeightData.lean. -/

/-! The signed powers of the two normalized Lee scales in a boundary disk. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue

abbrev Color (n : ℕ) := Fin n → Bool

def partner {n : ℕ} (m : Matching) (i : Fin n) : Fin n :=
  let j := mate m i
  if h : j < n then ⟨j,h⟩ else i

def fits {n : ℕ} (m : Matching) (φ : Color n) : Bool :=
  decide (∀ i, φ (partner m i) = φ i)

def atPort {n : ℕ} (φ : Color n) (i : ℕ) : Bool := if h : i < n then φ ⟨i,h⟩ else false

/-- A signed integer times the two color scales raised to nonnegative powers. -/
structure Weight where
  coeff : ℤ
  white : ℕ
  black : ℕ
  deriving DecidableEq, Repr, Inhabited

def Weight.unit : Weight := ⟨1,0,0⟩
def Weight.zero : Weight := ⟨0,0,0⟩

def Weight.mul (w v : Weight) : Weight :=
  ⟨w.coeff*v.coeff,w.white+v.white,w.black+v.black⟩

/-- Read a single alternating boundary disk in the character basis. -/
def face {n : ℕ} (φ : Color n) (dots : ℕ) (f : (ℕ × ℕ) × ℕ) : Weight :=
  let (root,ports) := f.1
  let power := (List.range n).countP ports.testBit / 2 - 1
  if atPort φ root then ⟨if dots.testBit f.2 then -1 else 1,0,power⟩ else ⟨1,power,0⟩

def monomial {n : ℕ} (φ : Color n) (a b : Matching) (dots : ℕ) : Weight :=
  if fits a φ && fits b φ then
    let faces := components n (pairs n a ++ pairs n b)
    faces.zipIdx.foldr (fun f v => (face φ dots f).mul v) Weight.unit
  else Weight.zero

/-- Reduce powers of the two scales and give zero a unique representation. -/
def Weight.reduce (w : Weight) : Weight :=
  if w.coeff = 0 then Weight.zero else
    ⟨w.coeff * (2:ℤ)^(w.white/2) * (-2:ℤ)^(w.black/2), w.white%2,w.black%2⟩

/-- The powers and locations of the minus signs on a fixed colored matching
pair. Dot assignments on this pair all use the same powers. -/
structure Signature where
  base : Weight
  signs : List ℕ
  deriving Inhabited, DecidableEq, Repr

def signsAt (dots : ℕ) : List ℕ → ℤ
  | [] => 1
  | i::is => (if dots.testBit i then -1 else 1) * signsAt dots is

def Signature.atDots (s : Signature) (dots : ℕ) : Weight :=
  {s.base with coeff := signsAt dots s.signs * s.base.coeff}

def gather {n : ℕ} (φ : Color n) : List ((ℕ × ℕ) × ℕ) → Signature
  | [] => ⟨Weight.unit,[]⟩
  | ((root,ports),i)::fs =>
    let s := gather φ fs
    let k := (List.range n).countP ports.testBit / 2 - 1
    if atPort φ root then ⟨(Weight.mk 1 0 k).mul s.base,i::s.signs⟩
    else ⟨(Weight.mk 1 k 0).mul s.base,s.signs⟩

def signature {n : ℕ} (φ : Color n) (a b : Matching) : Signature :=
  if fits a φ && fits b φ then
    gather φ (components n (pairs n a ++ pairs n b)).zipIdx
  else ⟨Weight.zero,[]⟩

/-- A whole output polynomial at one boundary coloring. -/
def Signature.combine (s : Signature) (terms : List (ℕ × ℤ)) : Weight :=
  {s.base with coeff := ((terms.map (fun p => p.2 * signsAt p.1 s.signs)).sum) * s.base.coeff}

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue
