-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ProductPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorWeights

/-! The two low bits of the black exponent and the total disk power suffice
for comparing vertical products on all boundary colorings at once. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase

open DiskValue Vectors

def low (k : ℕ) := decide (k % 2 = 1)

def high (k : ℕ) := low (k / 2)

/-- Bit columns for the units and twos digits of an exponent on each coloring. -/
def Bits := ℕ × ℕ

/-- Add the two binary digits, including the carry from the units digit. -/
def plus (x y : Bits) : Bits := (x.1 ^^^ y.1, (x.2 ^^^ y.2) ^^^ (x.1 &&& y.1))

/-- Every coloring has the same total degree. The exponent of the black
scale may depend on the coloring, and its residue modulo four fixes the sign. -/
structure Profile where
  total : ℕ
  black : Bits

def Profile.add (a b : Profile) : Profile := ⟨a.total+b.total,plus a.black b.black⟩

def Profile.face (k column : ℕ) : Profile :=
  ⟨k,(if low k then column else 0, if high k then column else 0)⟩

def profile {n : ℕ} (cols : PortBits n) : List Face → Profile
  | [] => ⟨0,0,0⟩
  | ((r,m),_)::fs =>
    (Profile.face ((List.range n).countP m.testBit / 2 - 1) (atRoot cols r)).add (profile cols fs)

def faceList (n : ℕ) (a b : Matching) : List Face :=
  (components n (pairs n a ++ pairs n b)).zipIdx

/-- The black exponent records a sign every two powers. Its low bit
determines the parity of the remaining black power after reduction. -/
def compare {n : ℕ} (w : ℕ) (cols : PortBits n) (a b c f g : ℕ) (terms : List (ℕ × ℤ)) : Bool :=
  let F := faceList n a b
  let G := faceList n b c
  let O := faceList n a c
  let input := (profile cols F).add (profile cols G)
  let out := profile cols O
  let p := (input.total-out.total)/2
  let support := fitsMask w cols b
  let phase := ((negative cols f F ^^^ negative cols g G) ^^^ input.black.2) ^^^ out.black.2
  let expected := branch w support (signed w phase ((2 : ℤ)^p)) (const w (0 : ℤ))
  decide (input.total = out.total + 2*p) &&
    ((support &&& (input.black.1 ^^^ out.black.1)) == 0) && agrees (poly w cols O terms) expected

def vertical (n a b c f g : ℕ) (terms : List (ℕ × ℤ)) : Bool :=
  let C := Cover.geometry n a c
  if C.roots.size ≤ 8 then
    C.good n a c && compare C.roots.size (n := n) (bitColumn C) a b c f g terms
  else checkTriple n a b c f g terms

def slot (s : Products.Stage) (i : ℕ) : Bool :=
  let v := entry s.slots i
  let q := Products.decode v
  if v = 0 then true else vertical s.width
    (entry s.patterns q.src) (entry s.patterns q.mid) (entry s.patterns q.dst) q.first q.second q.result

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase
