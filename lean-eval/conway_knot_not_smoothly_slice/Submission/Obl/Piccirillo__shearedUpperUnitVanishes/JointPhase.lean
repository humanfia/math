-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/JointPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhase
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorPrograms

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.JointPhase

open DiskValue Vectors ProductPhase

/-- An integral coefficient in one of the four reduced Lee channels. -/
def channel (white black : Bool) (z : ℤ) : Coefficients :=
  if white then (if black then {both := z} else {white := z})
  else if black then {black := z} else {unit := z}

/-- Use the total power and the parity of the black power to locate a channel
and recover the unsigned power of two in that channel. -/
def component (k : ℕ) (black : Bool) (z : ℤ) : Coefficients :=
  let white := xor (low k) black
  channel white black (z * (2:ℤ)^((k-white.toNat-black.toNat)/2))

def cells (w : ℕ) (p : Profile) (neg : ℕ) (coeffs : Cells ℤ) : Cells Coefficients :=
  let factor := signed w (neg ^^^ p.black.2) 1
  let scalar := zip (·*·) coeffs factor
  branch w p.black.1 (map (component p.total true) scalar) (map (component p.total false) scalar)

/-- A disk contributes on the support mask. Its remaining sign at a given
dot word is one bit for each exterior coloring. -/
structure DiskForm where
  powers : Profile
  support : ℕ
  dotted : ℕ → ℕ

def form {n : ℕ} (w : ℕ) (cols : PortBits n) (a b : ℕ) : DiskForm :=
  let fs := faceList n a b
  ⟨profile cols fs, fitsMask w cols a &&& fitsMask w cols b, fun k => negative cols k fs⟩

def rowPoly (w : ℕ) (D : DiskForm) : List (ℕ × ℤ) → Cells ℤ
  | [] => const w 0
  | (i,z)::xs => zip (·+·) (signed w (D.dotted i) z) (rowPoly w D xs)

def output (w : ℕ) (D : DiskForm) (factor : ℤ) (terms : List (ℕ × ℤ)) : Cells Coefficients :=
  branch w D.support (cells w D.powers 0 (map (factor*·) (rowPoly w D terms))) (const w {})

def fixed (w : ℕ) (v : Weight) : Profile :=
  ⟨v.white+v.black,(if low v.black then Parity.full w else 0, if high v.black then Parity.full w else 0)⟩

def term (w eq : ℕ) (P Q : DiskForm) (f : ℕ) (left right : Weight) : Cells Coefficients :=
  let u := (((fixed w left).add P.powers).add Q.powers).add (fixed w right)
  let mask := (eq &&& P.support) &&& Q.support
  let neg := P.dotted f ^^^ Q.dotted 0
  branch w mask (cells w u neg (const w (left.coeff*right.coeff))) (const w {})

/-- The three disk profiles and the compatible-color mask suffice for every
arbitrary dot word and both internal ordinary labels at this geometry. -/
structure Blocks where
  out : DiskForm
  old : ℕ → DiskForm
  leaf : ℕ → DiskForm
  same : ℕ → ℕ → ℕ

def blocks (l : Layout) (a b r s : ℕ) (A B : Joint.Side) (w : ℕ) (cols : PortBits l.outerPorts.length) : Blocks where
  out := form w cols A.matching B.matching
  old u := form w (n := l.oldSize) (fun j => portMask w cols A u j.val) a b
  leaf u := form w (n := l.size-l.oldSize) (fun j => portMask w cols A u (l.oldSize+j.val)) r s
  same u v := meet w (fun j => eqMask w (portMask w cols A u j) (portMask w cols B v j)) (List.range l.size)

def factors (w : ℕ) (P : Blocks) (ac bc f x y u v : ℕ) : Cells Coefficients :=
  term w (P.same u v) (P.old u) (P.leaf u) f (tensorWeight false bc v y) (tensorWeight true ac u x)

/-- Compare the complete ordinary coefficient row to all compatible
choices of colors on the newly closed circles. -/
def rowCheck (w : ℕ) (P : Blocks) (ac bc f x y : ℕ) (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  let ts := terms.filterMap fun (i,k,z) => if i = x then some (k,z) else none
  let result := output w P.out (2^(ac+bc)) ts
  let ps := (List.range (2^ac)).flatMap fun u => (List.range (2^bc)).map (Prod.mk u)
  agrees result (sumCells w (ps.map (fun q => factors w P ac bc f x y q.1 q.2)))

def joint (l : Layout) (a b r s f y : ℕ) (A B : Joint.Side) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  let C := Cover.geometry l.outerPorts.length A.matching B.matching
  let w := C.roots.size
  let P := blocks l a b r s A B w (bitColumn C)
  if w ≤ 8 then C.good l.outerPorts.length A.matching B.matching &&
    (List.range (2^A.count)).all (fun x => rowCheck w P A.count B.count f x y ts)
  else Joint.liftCheck l a b r s f y A B ts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.JointPhase
