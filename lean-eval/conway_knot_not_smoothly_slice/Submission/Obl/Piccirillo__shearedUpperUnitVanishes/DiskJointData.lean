-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointData.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorSlots

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskJointData.lean. -/

/-! Integer verification of a crossing extension in the ordinary basis on new
internal circles and in the color basis on its exposed boundary. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

namespace DiskValue

/-- The coefficients of `1`, `δ(false)`, `δ(true)` and their product. -/
structure Coefficients where
  unit : ℤ := 0
  white : ℤ := 0
  black : ℤ := 0
  both : ℤ := 0
  deriving DecidableEq, Repr, Inhabited

def Coefficients.add (a b : Coefficients) : Coefficients :=
  ⟨a.unit+b.unit,a.white+b.white,a.black+b.black,a.both+b.both⟩

def Coefficients.total (ws : List Coefficients) := ws.foldr Coefficients.add {}

def Weight.coefficients (w : Weight) : Coefficients :=
  let r := w.reduce
  if r.white = 0 then
    if r.black = 0 then {unit := r.coeff} else {black := r.coeff}
  else if r.black = 0 then {white := r.coeff} else {both := r.coeff}

/-- Multiply a weight by an integer. -/
def Weight.scaleBy (w : Weight) (z : ℤ) : Weight := {w with coeff := z*w.coeff}

/-- Twice the coefficient on one internal circle after clearing the
normalizing denominators of the Lee tensor basis and its inverse. -/
def tensorFactor (dual c label : Bool) : Weight :=
  if c then ⟨if label != dual then -1 else 1,0,1⟩ else ⟨1,1,0⟩

def tensorWeight (dual : Bool) (n colors labels : ℕ) : Weight :=
  ((List.range n).map (fun i => tensorFactor dual (colors.testBit i) (labels.testBit i))).foldr
    Weight.mul Weight.unit

end DiskValue
namespace Joint
open DiskValue

/-- At each old or crossing port, read its exterior port or one of the new
internal circle colors. Internal selectors start at the exterior width. -/
structure Side where
  matching : Matching
  count : ℕ
  selector : Array ℕ
  deriving Inhabited, DecidableEq

def side (l : Layout) (a r : Matching) (p : Ports) : Side :=
  let cs := components l.size (pairs l.oldSize a ++ pairs (l.size-l.oldSize) r l.oldSize ++ l.seams)
  let which := (List.range l.size).map fun i =>
    let m := ((cs.find? fun c => c.2.testBit i).getD (0,0)).2
    let j := l.outerPorts.findIdx m.testBit
    if j < l.outerPorts.length then j else l.outerPorts.length + p.closed.findIdx m.testBit
  ⟨p.matching,p.closed.length,which.toArray⟩

def Side.color {n : ℕ} (s : Side) (φ : Color n) (free i : ℕ) : Bool :=
  let k := s.selector.getD i 0
  if h : k < n then φ ⟨k,h⟩ else free.testBit (k-n)

/-- Each summand first identifies the joint coloring and then multiplies
the two disk terms by the incoming inverse and outgoing ordinary characters. -/
def summand (l : Layout) (a b r s f x y : ℕ) (A B : Side) (φ : Color l.outerPorts.length)
    (u v : ℕ) : Weight :=
  let col := A.color φ u
  if (List.range l.size).all (fun i => col i == B.color φ v i) then
    let old := monomial (n := l.oldSize) (fun i => col i.val) a b f
    let leaf := monomial (n := l.size-l.oldSize) (fun i => col (l.oldSize+i.val)) r s 0
    (((tensorWeight false B.count v y).mul old).mul leaf).mul (tensorWeight true A.count u x)
  else Weight.zero

def outputWeight {n : ℕ} (φ : Color n) (A B : Side) (x : ℕ) (terms : List (ℕ × ℕ × ℤ)) :=
  let row := terms.filterMap (fun (i,d,z) => if i = x then some (d,z) else none)
  ((signature φ A.matching B.matching).combine row).scaleBy (2^(A.count+B.count))

theorem outputWeight_eq {n : ℕ} (φ : Color n) (A B : Side) (x : ℕ) (terms : List (ℕ × ℕ × ℤ)) :
    outputWeight φ A B x terms =
      ((signature φ A.matching B.matching).combine
        (terms.filterMap (fun (i,d,z) => if i = x then some (d,z) else none))).scaleBy
        (2^(A.count+B.count)) := rfl

def colorCheck (l : Layout) (a b r s f x y : ℕ) (A B : Side) (terms : List (ℕ × ℕ × ℤ))
    (φ : Color l.outerPorts.length) : Bool :=
  let out := (outputWeight φ A B x terms).coefficients
  let h := (List.range (2^A.count)).flatMap fun u => (List.range (2^B.count)).map fun v =>
    (summand l a b r s f x y A B φ u v).coefficients
  decide (out = Coefficients.total h)

def liftCheck (l : Layout) (a b r s f y : ℕ) (A B : Side) (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  let C := Cover.geometry l.outerPorts.length A.matching B.matching
  C.good l.outerPorts.length A.matching B.matching &&
    (List.range (2^A.count)).all fun x => (List.range (2^C.roots.size)).all fun z =>
      colorCheck l a b r s f x y A B terms (C.color z)

def entryCheck (c : Crossing) (l : Layout) (books : Lookups) (i : ℕ) : Bool :=
  let q := liftCodec.key (books.liftBook.keys.get i)
  let terms := liftCodec.unpack (books.liftBook.values.get i)
  let ports := books.portBook.read portCodec (c.matchPorts l)
  let A := side l q.src (c.resolve q.low) (ports ⟨q.src,q.low⟩)
  let B := side l q.dst (c.resolve q.high) (ports ⟨q.dst,q.high⟩)
  liftCheck l q.src q.dst (c.resolve q.low) (c.resolve q.high) q.dots q.label A B terms

end Joint
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
