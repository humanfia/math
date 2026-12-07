-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskVectorPrograms.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorWeights

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskVectorPrograms.lean. -/

/-! Compact color checks for both a vertical disk composite and a crossing
extension. Each truth mask spans all exterior color assignments at once. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
open DiskValue

def vertical (n a b c f g : ℕ) (terms : List (ℕ × ℤ)) : Bool :=
  let C := Cover.geometry n a c
  let w := C.roots.size
  if w ≤ 8 then
    let cols := @bitColumn C n
    let l := evalRow w cols a c terms
    let r := zip Weight.mul (mono w cols a b f) (mono w cols b c g)
    C.good n a c && agrees (map Weight.reduce l) (map Weight.reduce r)
  else checkTriple n a b c f g terms

def verticalSlot (s : Products.Stage) (i : ℕ) : Bool :=
  let v := entry s.slots i
  let q := Products.decode v
  if v = 0 then true else vertical s.width
    (entry s.patterns q.src) (entry s.patterns q.mid) (entry s.patterns q.dst) q.first q.second q.result

def portMask {n : ℕ} (w : ℕ) (cols : PortBits n) (s : Joint.Side) (free i : ℕ) : ℕ :=
  let k := s.selector.getD i 0
  if h : k < n then cols ⟨k,h⟩ else if free.testBit (k-n) then Parity.full w else 0

def jointTerm (l : Layout) (a b r s f x y : ℕ) (A B : Joint.Side) (w : ℕ)
    (cols : PortBits l.outerPorts.length) (u v : ℕ) : Cells Weight :=
  let col := portMask w cols A u
  let eq := meet w (fun i => eqMask w (col i) (portMask w cols B v i)) (List.range l.size)
  let old := mono w (n := l.oldSize) (fun i => col i.val) a b f
  let leaf := mono w (n := l.size-l.oldSize) (fun i => col (l.oldSize+i.val)) r s 0
  let out := tensorWeight false B.count v y
  let inp := tensorWeight true A.count u x
  branch w eq (zip (fun p q => ((out.mul p).mul q).mul inp) old leaf) (const w Weight.zero)

def sumCells (w : ℕ) (ws : List (Cells Coefficients)) := ws.foldr (zip Coefficients.add) (const w {})

def jointAt (l : Layout) (a b r s f x y : ℕ) (A B : Joint.Side) (w : ℕ)
    (cols : PortBits l.outerPorts.length) (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  let row := terms.filterMap (fun (i,d,z) => if i = x then some (d,z) else none)
  let out := map (fun u : Weight => (u.scaleBy (2^(A.count+B.count))).coefficients)
    (evalRow w cols A.matching B.matching row)
  let rhs := (List.range (2^A.count)).flatMap fun u => (List.range (2^B.count)).map fun v =>
    map Weight.coefficients (jointTerm l a b r s f x y A B w cols u v)
  agrees out (sumCells w rhs)

def joint (l : Layout) (a b r s f y : ℕ) (A B : Joint.Side) (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  let C := Cover.geometry l.outerPorts.length A.matching B.matching
  let w := C.roots.size
  if w ≤ 8 then C.good l.outerPorts.length A.matching B.matching &&
    (List.range (2^A.count)).all (fun x => jointAt l a b r s f x y A B w (bitColumn C) terms)
  else Joint.liftCheck l a b r s f y A B terms

def jointEntry (c : Crossing) (l : Layout) (books : Lookups) (i : ℕ) : Bool :=
  let q := liftCodec.key (books.liftBook.keys.get i)
  let terms := liftCodec.unpack (books.liftBook.values.get i)
  let ports := books.portBook.read portCodec (c.matchPorts l)
  let A := Joint.side l q.src (c.resolve q.low) (ports ⟨q.src,q.low⟩)
  let B := Joint.side l q.dst (c.resolve q.high) (ports ⟨q.dst,q.high⟩)
  joint l q.src q.dst (c.resolve q.low) (c.resolve q.high) q.dots q.label A B terms

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
