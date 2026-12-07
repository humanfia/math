-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSurface.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTableData
import Mathlib.Data.List.Sort

/- Ported from this LOT tree, o134/x0351, 03f79ee, DiskSurface.lean. -/

/-! Finite boundary data for the dotted disks of the sheared braid.
The matching convention and disk operations follow o145/x0319's two-half
computation (team topic disk-computation, commit 989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def mate (m : Matching) (i : ℕ) : ℕ := (m >>> (4*i)) % 16

def pairs (n : ℕ) (m : Matching) (offset : ℕ := 0) : List (ℕ × ℕ) :=
  ((List.range n).filter (fun i => i < mate m i)).map (fun i => (offset+i, offset+mate m i))

/-- Rows of the reachability relation occupy consecutive n-bit fields. In
the Warshall step at k, the selected rows each gain the entire k-th row.
Multiplication broadcasts that row to precisely those fields. -/
def connectivity (n : ℕ) (edges : List (ℕ × ℕ)) : ℕ := Id.run do
  let ports := List.range n
  let col := ports.foldl (fun v i => v ||| (1 <<< (n*i))) 0
  let diag := ports.foldl (fun v i => v ||| (1 <<< (n*i+i))) 0
  let init := edges.foldl (init := diag) fun v (i,j) =>
    v ||| (1 <<< (n*i+j)) ||| (1 <<< (n*j+i))
  let mask := (1 <<< n)-1
  return ports.foldl (init := init) fun v k =>
    let row := (v >>> (n*k)) &&& mask
    v ||| (((v >>> k) &&& col) * row)

/-- Each component mask appears once, indexed by its least port. -/
def components (n : ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let t := connectivity n edges
  let mask := (1 <<< n)-1
  (List.range n).filterMap fun i =>
    let row := (t >>> (n*i)) &&& mask
    if row &&& ((1 <<< i)-1) == 0 then some (i,row) else none

def parts (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  (components n edges).map (fun (_,c) => (List.range n).filter c.testBit)

def loops (n : ℕ) (a b : Matching) := parts n (pairs n a ++ pairs n b)

private def loopRoots (n : ℕ) (a b : Matching) :=
  (components n (pairs n a ++ pairs n b)).map Prod.fst

/-- Dot slots in the two factors and circles on the incoming and outgoing
sides of a connected surface. Its output numbering starts with the boundary
disks and then continues with internal output circles. -/
structure Group where
  first : List ℕ
  second : List ℕ
  inputs : List ℕ
  outputs : List ℕ
  attachments : ℕ
  deriving BEq, Repr, Inhabited

def Group.genus (g : Group) :=
  (2 + g.attachments - (g.first.length + g.second.length + g.inputs.length + g.outputs.length)) / 2

structure Surface where
  boundaryCount : ℕ
  outputCount : ℕ
  groups : List Group
  deriving BEq, Repr, Inhabited

/-- The coefficient on a connected surface is zero or two to the genus.
The parity counts all dots, incoming X labels, and outgoing unit labels. -/
def Group.value (g : Group) (f h x y : ℕ) : ℤ :=
  let parity := g.genus + g.first.countP f.testBit + g.second.countP h.testBit +
    g.inputs.countP x.testBit + g.outputs.countP (fun i => !y.testBit i)
  if parity % 2 == 1 then ((2:ℤ)^g.genus) else 0

def Surface.value (s : Surface) (f h x y : ℕ) : ℤ :=
  (s.groups.map (fun g => g.value f h x y)).prod

/-- Nonzero (internal output label, boundary dots, multiplicity) triples. -/
def Surface.apply (s : Surface) (f h x : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range (2^(s.boundaryCount+s.outputCount))).filterMap fun y =>
    let z := s.value f h x y
    if z == 0 then none else some (y >>> s.boundaryCount, y % 2^s.boundaryCount, z)

private def slots (cs : ℕ) (reps : List ℕ) : List ℕ :=
  reps.zipIdx.filterMap fun (r,i) => if cs.testBit r then some i else none

/-- Stack disks with intermediate matching b. Each arc of b is one
attachment between the upper and lower sets of disks. -/
def composition (n : ℕ) (a b c : Matching) : Surface := Id.run do
  let ab := loopRoots n a b
  let bc := loopRoots n b c
  let ac := loopRoots n a c
  let middle := pairs n b
  let cs := components n (pairs n a ++ middle ++ pairs n c)
  return ⟨ac.length, 0, cs.map fun (_,k) =>
    ⟨slots k ab, slots k bc, [], slots k ac, middle.countP fun e => k.testBit e.1⟩⟩

/-- Boundary labels can occur twice (a glued port) or once (a new boundary
port). The inputs are the old boundary labels followed by the new piece. -/
structure Context where
  keys : List ℕ
  oldSize : ℕ
  deriving BEq, Repr

def Context.boundary (ctx : Context) :=
  (ctx.keys.filter (fun i => ctx.keys.count i == 1)).insertionSort (· ≤ ·)

private def Context.seams (ctx : Context) : List (ℕ × ℕ) :=
  ctx.keys.zipIdx.flatMap fun (k,i) => ((ctx.keys.take i).zipIdx.filterMap
    fun (l,j) => if k == l then some (i,j) else none)

def Context.layout (ctx : Context) : Layout :=
  ⟨ctx.keys.length, ctx.oldSize, ctx.seams, ctx.boundary.map (ctx.keys.idxOf ·)⟩

private def Layout.connections (l : Layout) (a r : Matching) :=
  pairs l.oldSize a ++ pairs (l.size-l.oldSize) r l.oldSize ++ l.seams

structure Ports where
  matching : Matching
  closed : List ℕ
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Join two matchings along equally named ports. An internal circle is
represented by the least old port in it. -/
def Layout.ports (ctx : Layout) (a r : Matching) : Ports := Id.run do
  let oldPorts := ctx.outerPorts
  let classes := components ctx.size (ctx.connections a r)
  let mut m := 0
  let mut closed := []
  for (root,k) in classes do
    let endpoints := slots k oldPorts
    match endpoints with
    | [i,j] => m := m ||| (j <<< (4*i)) ||| (i <<< (4*j))
    | [] => closed := closed ++ [root]
    | _ => pure ()
  return ⟨m,closed⟩

/-- Horizontal gluing with internal circles on either side. This includes
adding one crossing and closing the two finished halves. -/
def Layout.glueWith (ctx : Layout) (a b r s : Matching) (src dst : Ports) : Surface := Id.run do
  let n := ctx.oldSize
  let l := ctx.size-n
  let p := loopRoots n a b
  let q := (loopRoots l r s).map (n+·)
  let outer := ctx.outerPorts
  let rims := (loopRoots outer.length src.matching dst.matching).map fun i =>
    outer[i]?.getD 0
  let cs := components ctx.size (ctx.connections a r ++ pairs n b ++ pairs l s n)
  let groups := cs.map fun (_,k) =>
    ⟨slots k p, slots k q, slots k src.closed,
     slots k rims ++ (slots k dst.closed).map (rims.length+·),
     ctx.seams.countP (fun e => k.testBit e.1)⟩
  return ⟨rims.length,dst.closed.length,groups⟩

def Context.ports (ctx : Context) := ctx.layout.ports

def Context.glue (ctx : Context) (a b r s : Matching) : Surface :=
  ctx.layout.glueWith a b r s (ctx.ports a r) (ctx.ports b s)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
