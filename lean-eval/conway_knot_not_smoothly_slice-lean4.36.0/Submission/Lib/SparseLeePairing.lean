import Submission.Lib.LeeComputation.LeeCircles

/-! Integer cycle/cocycle certificates at filtration one. The checker visits only
the listed enhancements and their single-crossing neighbors. -/
namespace Submission.Lib.SparseLeePairing

open BraidLee

/-- Smoothing bits in crossing order and labels in lexicographic order of the
fixed representative nodes of LeeComputation.circleRepresentative. -/
abbrev Key := ℕ × List Bool
abbrev Chain := List (Key × ℤ)

structure Certificate where
  /-- False puts both cycles in the high coordinates. True puts both cocycles in the low ones. -/
  lowDual : Bool
  z₀ : Chain
  z₁ : Chain
  f₀ : Chain
  f₁ : Chain

structure Layout where
  count : ℕ
  component : Array ℕ
  deriving Inhabited

def layout (b : KnotBraid) (mask : ℕ) : Layout :=
  let nodes := (List.finRange b.word.length).flatMap fun j =>
    (List.finRange b.strands).map (fun i => (j,i))
  let rep := LeeComputation.circleRepresentative (b := b) (fun j => mask.testBit j.val)
  let representatives := nodes.filter (fun p => rep p == p)
  ⟨representatives.length, (nodes.map (fun p => representatives.idxOf (rep p))).toArray⟩

def onesBefore (mask k : ℕ) : ℕ := (List.range k).countP mask.testBit

def compatible (b : KnotBraid) (L : Layout) (lowDual dual : Bool) (x : Key) : Bool :=
  let ones := onesBefore x.1 b.word.length
  let neg := b.word.countP (· < 0)
  let q := (L.count : ℤ) - 2 * (x.2.count true : ℤ) + (ones : ℤ) +
    (b.word.countP (· > 0) : ℤ) - 2 * (neg : ℤ)
  decide (x.1 < 2 ^ b.word.length ∧ x.2.length = L.count ∧ ones = neg) &&
    (lowDual != dual || (if dual then decide (q < 1) else decide (1 ≤ q)))

/-- The unaffected-label equations always use circles in the lower smoothing to
decide which nodes are unaffected, including when acting by the transpose. -/
def neighborLabels (b : KnotBraid) (j : Fin b.word.length) (dual : Bool)
    (src dst : Layout) (labels : List Bool) : List (List Bool) := Id.run do
  let lo := if dual then dst else src
  let hi := if dual then src else dst
  let k := b.word[j].natAbs
  let next := (j.val + 1) % b.word.length
  let touched := [j.val, next].flatMap fun level =>
    [k-1, k].map fun i => lo.component.getD (level * b.strands + i) 0
  let unaffected := (List.range (b.word.length * b.strands)).filter fun p =>
    !touched.contains (lo.component.getD p 0)
  let choices (i : ℕ) : List Bool :=
    let forced := (unaffected.filter (fun p => dst.component.getD p 0 == i)).map
      (fun p => labels.getD (src.component.getD p 0) false)
    [false,true].filter fun v => forced.all (· == v)
  let candidates := (List.range dst.count).mapM (m := List) choices
  let parity := labels.count true % 2
  return candidates.filter fun ls =>
    let other := ls.count true % 2
    (lo.count == hi.count + 1 && parity == other) ||
      (hi.count == lo.count + 1 && parity != other)

scoped instance keyOrd : Ord Key := lexOrd

abbrev Coefficients := Std.TreeMap Key ℤ

def addCoeff (v : Coefficients) (x : Key) (a : ℤ) : Coefficients :=
  v.insert x (v.getD x 0 + a)

def checkChain (b : KnotBraid) (layouts : Std.TreeMap ℕ Layout) (lowDual dual : Bool)
    (chain : Chain) : Bool := Id.run do
  let mut out : Coefficients := ∅
  for (x, a) in chain do
    let src := layouts.getD x.1 default
    if !compatible b src lowDual dual x then return false
    for j in List.finRange b.word.length do
      if x.1.testBit j.val == dual then
        let mask := x.1 ^^^ (2 ^ j.val)
        let dst := layouts.getD mask default
        let signed := if onesBefore x.1 j.val % 2 == 0 then a else -a
        for ls in neighborLabels b j dual src dst x.2 do
          out := addCoeff out (mask, ls) signed
  return out.toList.all (fun entry => entry.2 == 0)

def coefficients (v : Chain) : Coefficients :=
  v.foldl (fun acc term => addCoeff acc term.1 term.2) ∅

def pair (f : Coefficients) (z : Chain) : ℤ :=
  z.foldl (fun acc term => acc + term.2 * f.getD term.1 0) 0

/-- Verify four sparse integer vectors and their pairing determinant. Cache only
resolution partitions used by a supplied term or a neighboring term. -/
def check (b : KnotBraid) (c : Certificate) : Bool := Id.run do
  let f₀ := coefficients c.f₀
  let f₁ := coefficients c.f₁
  if pair f₀ c.z₀ * pair f₁ c.z₁ == pair f₀ c.z₁ * pair f₁ c.z₀ then return false
  let mut layouts : Std.TreeMap ℕ Layout := ∅
  for (x, _) in c.z₀ ++ c.z₁ ++ c.f₀ ++ c.f₁ do
    if !layouts.contains x.1 then layouts := layouts.insert x.1 (layout b x.1)
    for j in [:b.word.length] do
      let mask := x.1 ^^^ (2 ^ j)
      if !layouts.contains mask then layouts := layouts.insert mask (layout b mask)
  return checkChain b layouts c.lowDual false c.z₀ && checkChain b layouts c.lowDual false c.z₁ &&
    checkChain b layouts c.lowDual true c.f₀ && checkChain b layouts c.lowDual true c.f₁

end Submission.Lib.SparseLeePairing
