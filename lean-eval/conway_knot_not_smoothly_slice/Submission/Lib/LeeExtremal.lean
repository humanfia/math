import Submission.Lib.SparseLeePairing

/-! A single integral Lee cycle or cocycle detected at signed filtration three. -/
namespace Submission.Lib.LeeExtremal

open BraidLee SparseLeePairing

/-- Quantum degree on terms that passed the homological degree-zero check. -/
def degree (b : KnotBraid) (x : Key) : ℤ :=
  (x.2.length : ℤ) - 2 * (x.2.count true : ℤ) +
    (b.word.countP (· > 0) : ℤ) - (b.word.countP (· < 0) : ℤ)

/-- Cache the partitions used by this chain and its single-crossing neighbors. -/
def layouts (b : KnotBraid) (v : Chain) : Std.TreeMap ℕ Layout :=
  let used := v.flatMap fun term =>
    let m := term.1.1
    m :: (List.range b.word.length).map (fun j => m ^^^ (2 ^ j))
  used.foldl (fun t m => if t.contains m then t else t.insert m (layout b m)) ∅

def orientedMask (b : KnotBraid) : ℕ :=
  Nat.ofBits (fun j : Fin b.word.length => decide (b.word[j] < 0))

/-- Node addresses 0 through strands - 1 give the positions at level zero. -/
def character (strands : ℕ) (L : Layout) (opposite : Bool) (labels : List Bool) : ℤ :=
  let n := (List.range strands).countP fun k =>
    (k + opposite.toNat) % 2 == 1 && labels.getD (L.component.getD k 0) false
  if n % 2 = 0 then 1 else -1

/-- Evaluate one alternating character on the all-vertical resolution. -/
def evaluation (b : KnotBraid) (v : Chain) : ℤ :=
  let m := orientedMask b
  let L := layout b m
  v.foldl (fun total term =>
    if term.1.1 = m then total + term.2 * character b.strands L false term.1.2
    else total) 0

/-- Homogeneous modulo four, in signed degree at least three, closed in
the indicated complex, and nonzero on an orientation character. -/
def check (b : KnotBraid) (dual : Bool) (v : Chain) : Bool :=
  match v with
  | [] => false
  | (x, _) :: _ =>
    v.all (fun term =>
      let q := degree b term.1
      q % 4 == degree b x % 4 && decide (3 ≤ if dual then -q else q)) &&
    (evaluation b v != 0) &&
    checkChain b (layouts b v) dual dual v

/-- All coefficients of a coherent orientation tensor in the checker ordering. -/
def orientation (b : KnotBraid) (opposite : Bool) : Chain :=
  let m := orientedMask b
  let L := layout b m
  (List.range (2 ^ L.count)).map fun bits =>
    let labels := (List.range L.count).map bits.testBit
    ((m, labels), character b.strands L opposite labels)

/-- Apply X on the circle through the marked node at level zero, strand one. -/
def markedX (b : KnotBraid) (v : Chain) : Chain :=
  let cache := layouts b v
  v.map fun (x, a) =>
    let i := (cache.getD x.1 default).component.getD 0 0
    ((x.1, x.2.modify i (!·)), a)

/-- Fill the four slots of the sparse certificate from an extremal chain. -/
def complete (b : KnotBraid) (dual : Bool) (v : Chain) : Certificate :=
  let w := markedX b v
  let pos := orientation b false
  let neg := orientation b true
  if dual then ⟨true, pos, neg, v, w⟩ else ⟨false, v, w, pos, neg⟩

end Submission.Lib.LeeExtremal
