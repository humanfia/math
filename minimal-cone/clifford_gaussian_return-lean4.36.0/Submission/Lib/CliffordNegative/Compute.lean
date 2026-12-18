import Submission.Lib.CliffordRanges

/-! # Computation for a negative two-plane on the window

Trial amplitudes are 1 and (1-r)^3. Angular sums first bound the
coefficients of the quadratic form in the value and logarithmic radial
derivative. Before changing basis take a matrix upper bound, so only the
uncertainty in the mixed coefficient needs an extra estimate.
-/

open Submission.Lib.CliffordRanges
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNegative

structure Q where
  h : Box
  g : Box
  m : Box
deriving Repr

def Q.add (p q : Q) : Q := ⟨p.h.add q.h, p.g.add q.g, p.m.add q.m⟩
def Q.mul (p : Q) (a : Box) : Q := ⟨p.h.mul a, p.g.mul a, p.m.mul a⟩

def sqB (a : Box) := a.mul a

def matrix (z : Box) (j : Jet) : Q :=
  let b := j.b
  let a := j.a
  let c := j.c
  let x := sqB z
  let e := Box.one.sub x
  let h := Box.one.add (sqB b)
  let v := b.add ((z.mul c).times 2)
  let k := ((e.mul (sqB v)).add Box.one).sub (x.mul (sqB (sqB b)))
  let l := (e.mul v).sub (((x.mul (sqB b)).mul b).times 2)
  let m := e.sub ((x.mul (sqB b)).times 6)
  let T := x.mul (sqB h)
  let D := (h.mul k).add (T.mul (sqB a))
  let R := ((b.mul k).add (h.mul l)).add ((((x.mul h).mul (sqB a)).mul b).times 2)
  let S := T.mul a
  let C := ((k.add ((b.mul l).times 4)).add (h.mul m)).add
    ((x.mul (((sqB b).times 4).add (h.times 2))).mul (sqB a))
  let U := (((x.mul h).mul b).mul a).times 4
  let i := D.inv 10000000000000
  let L := i.root 0
  ⟨(C.sub ((sqB R).mul i)).mul L, (U.sub ((R.mul S).mul i)).mul L, T.mul L⟩

def node (m i : ℕ) := m^3-(m-i)^3

def frac (l u d : ℕ) := Box.bracket (l*K/d) (u*K/d+1)

def cell (m : ℕ) (t : Box) (i : ℕ) :=
  let a := node m i
  let b := node m (i+1)
  let z := frac a b (m^3)
  (matrix z (enclose t z)).mul (frac (b-a) (b-a) (m^3))

def total (q : ℕ → Q) : ℕ → Q
  | 0 => ⟨Box.zero,Box.zero,Box.zero⟩
  | n+1 => (total q n).add (q n)

def errBox (b : Box) : Box := ⟨b.e,0,0⟩

def pull (q : Q) (r : Box) : Q :=
  let h := q.h.upper.add ((errBox q.g).times 3)
  let g := q.g.central
  let m := q.m.upper.add ((errBox q.g).byNat 3)
  let a := Box.one.sub r
  let b := a.sub (r.times 6)
  let u := (sqB a).mul a
  ⟨r.mul ((h.add ((g.mul a).times 2)).add (m.mul (sqB a))),
    (r.mul u).mul ((h.add (g.mul (a.add b))).add (m.mul (a.mul b))),
    (r.mul (sqB u)).mul ((h.add ((g.mul b).times 2)).add (m.mul (sqB b)))⟩

def squares (a : Box) : ℕ → Box
  | 0 => a
  | k+1 => sqB (squares a k)

def stage (x : Box) : Box :=
  let y := x.byNat (2^21)
  let L := squares (Box.one.sub y) 21
  let U := squares ((Box.one.add y).inv K) 21
  let E := Box.bracket (L.lo 0) U.hi
  ((x.add (Box.one.byNat 2)).mul E).byNat 2

def tail (n i : ℕ) :=
  if i < n then stage (frac n n (2*(n-i))) else Box.zero

def step (n m i : ℕ) : Q :=
  let t := argBox i (i+1) n
  let r := frac i (i+1) n
  let w := (tail n i).sub (tail n (i+1))
  (pull (total (cell m t) m) r).mul w

end Submission.Lib.CliffordNegative
