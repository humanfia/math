-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskTable.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSurface
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordTape

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskTable.lean. -/

/-! Packed state tables shared by the crossing extensions and unit-pivot
reductions. The storage convention is that of o145/x0349,
Closing/Packed.lean (6c61f6e). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

structure Vertex where
  matching : Matching
  hom : ℤ
  quantum : ℤ
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

def readVertex (v : ℕ) : Vertex :=
  if v = 0 then default else
    ⟨v >>> 16, (((v >>> 8) % 256 : ℕ) : ℤ) - 64, ((v % 256 : ℕ) : ℤ) - 64⟩

def readTerm (v : ℕ) : Term :=
  ⟨v % 8192, (v >>> 13) % 64, (((v >>> 19) % 32 : ℕ) : ℤ) - 16⟩

def readMany : ℕ → ℕ → List Term
  | 0, _ => []
  | n+1, v => readTerm v :: readMany n (v >>> 24)

def readIncoming (v : ℕ) : List Term :=
  if v = 0 then [] else readMany (v.log2 / 24 + 1) v

def Table.live (t : Table) (i : ℕ) := entry t.vertices i != 0
def Table.vertex (t : Table) (i : ℕ) := readVertex (entry t.vertices i)
def Table.incoming (t : Table) (i : ℕ) := readIncoming (entry t.rows i)

def Crossing.resolve (c : Crossing) (bit : Bool) : Matching :=
  if bit = c.negative then 0x0123 else 0x1032

def Crossing.context (c : Crossing) (t : Table) : Context := ⟨t.boundary ++ c.ports,t.boundary.length⟩

/-- Provenance of an expanded generator. -/
structure Child where
  parent : ℕ
  bit : Bool
  label : ℕ
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited

local instance : Ord (ℕ × ℕ) := lexOrd

/-- Integer coefficients in an incoming row, accumulated in (source,dots) order. -/
def collect (xs : List Term) : List Term :=
  let sums := xs.foldl (init := (∅ : Std.TreeMap (ℕ × ℕ) ℤ)) fun t a =>
    t.insert (a.src,a.dots) (t.getD (a.src,a.dots) 0 + a.coeff)
  sums.toList.filterMap fun ((i,d),c) => if c == 0 then none else some ⟨i,d,c⟩

/-- Contributions to one new incoming row from a single entry in the old
differential, the crossing saddle, or the marked morphism. The list contains
(source label, output dots, multiplicity). -/
def Surface.incoming (s : Surface) (inputCount dots y : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range (2^inputCount)).flatMap fun x =>
    (List.range (2^s.boundaryCount)).filterMap fun d =>
      let coeff := s.value dots 0 x ((y <<< s.boundaryCount) ||| d)
      if coeff == 0 then none else some (x,d,coeff)

structure PortKey where
  src : Matching
  bit : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Repr

structure LiftKey where
  src : Matching
  dst : Matching
  low : Bool
  high : Bool
  dots : ℕ
  label : ℕ
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Inhabited, Repr

structure Ops where
  ports : PortKey → Matching × ℕ
  incoming : LiftKey → List (ℕ × ℕ × ℤ)

def Crossing.localOps (c : Crossing) (layout : Layout) (ports : PortKey → Ports) : Ops where
  ports k := let p := ports k; (p.matching,p.closed.length)
  incoming k :=
    let a := ports ⟨k.src,k.low⟩
    let b := ports ⟨k.dst,k.high⟩
    let surface := layout.glueWith k.src k.dst (c.resolve k.low) (c.resolve k.high) a b
    surface.incoming a.closed.length k.dots k.label

def Crossing.matchPorts (c : Crossing) (l : Layout) (k : PortKey) :=
  l.ports k.src (c.resolve k.bit)

def Crossing.geometry (c : Crossing) (t : Table) : Ops :=
  let l := (c.context t).layout
  c.localOps l (c.matchPorts l)

def Ops.childrenOf (ops : Ops) (t : Table) (i : ℕ) : List Child :=
  if t.live i then
    [false,true].flatMap fun s =>
      (List.range (2^(ops.ports ⟨(t.vertex i).matching,s⟩).2)).map (fun x => ⟨i,s,x⟩)
  else []

def Ops.admissible (ops : Ops) (t : Table) (z : Child) : Bool :=
  z.parent < t.size && t.live z.parent &&
    z.label < 2^(ops.ports ⟨(t.vertex z.parent).matching,z.bit⟩).2

def Ops.atVertex (ops : Ops) (c : Crossing) (t : Table) (z : Child) : Vertex :=
  let v := t.vertex z.parent
  let (m,n) := ops.ports ⟨v.matching,z.bit⟩
  let ones := ((List.range n).countP z.label.testBit : ℤ)
  ⟨m, v.hom + z.bit.toNat - c.negative.toNat,
   v.quantum + z.bit.toNat + (if c.negative then -2 else 1) + n - 2*ones⟩

def Ops.lift (ops : Ops) (t : Table) (idOf : Child → ℕ)
    (a : Term) (target : Matching) (r s : Bool) (y : ℕ) (scale : ℤ := 1) : List Term :=
  (ops.incoming ⟨(t.vertex a.src).matching,target,r,s,a.dots,y⟩).map fun (x,d,f) =>
    ⟨idOf ⟨a.src,r,x⟩,d,scale*a.coeff*f⟩

def Ops.atRow (ops : Ops) (t : Table) (idOf : Child → ℕ) (z : Child) : List Term :=
  let v := t.vertex z.parent
  let old := (t.incoming z.parent).flatMap fun a =>
    ops.lift t idOf a v.matching z.bit z.bit z.label
  let edge := if z.bit then
    ops.lift t idOf ⟨z.parent,0,1⟩ v.matching false true z.label (if v.hom % 2 = 0 then 1 else -1)
    else []
  collect (old ++ edge)

def Ops.atMark (ops : Ops) (c : Crossing) (t : Table) (idOf : Child → ℕ) : List Term :=
  collect (t.mark.flatMap fun a => ops.lift t idOf a t.oriented c.negative c.negative 0)

/-- Entry-by-entry specification of the unreduced complex after tensoring
with a crossing, including all gradings, the orientation morphism and the
identification of its basis with labels on newly closed circles. -/
structure Extension (c : Crossing) (t u : Table) (fromId : ℕ → Child) (idOf : Child → ℕ)
    (rows : Ops := c.geometry t) : Prop where
  inRange : ∀ j < t.size, ∀ z ∈ (c.geometry t).childrenOf t j, idOf z < u.size ∧ fromId (idOf z) = z
  noExtra : ∀ i < u.size, (c.geometry t).admissible t (fromId i) = true
  inverseOnChildren : ∀ i < u.size, idOf (fromId i) = i
  boundary : u.boundary = (c.context t).boundary
  orientation : u.oriented = ((c.context t).ports t.oriented (c.resolve c.negative)).matching
  live : ∀ i < u.size, u.live i = true
  graded : ∀ i < u.size, u.vertex i = (c.geometry t).atVertex c t (fromId i)
  differential : ∀ i < u.size, u.incoming i = rows.atRow t idOf (fromId i)
  marked : u.mark = rows.atMark c t idOf

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
