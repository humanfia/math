import Submission.Obl.Clifford__gaussianFirstBarrier.Difference

/-! # An integer certificate for the sign of the tilted perturbation

The polynomial is evaluated on the strip. The variable w is the initial
value of the angular derivative divided by z. One term with favorable
sign from the tilt is left out. -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic

open scoped Delta Enclosure

def poly {R : Type} [Add R] [Mul R] [Sub R] [Neg R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5] [OfNat R 8]
    [OfNat R 9] [OfNat R 11] (B D H z w b a v c d e : R) :=
  let x := b*b
  let y := x*x
  let u := z*z
  let l := 1-u
  let h := 1+x
  let j := b+2*z*v
  let g := 1-u*y
  let m := h*(g+l*(j*j))
  let q := B*u*h*a*a
  let rem :=
    B*(D-H)*h*h*h*u*a*a*a +
    2*B*a*a*h*h*(b*(1+u*(1+2*x)) + l*z*v) +
    b*h*(5*y+3+u*x*(-3*y-8*x+3)) +
    l*v*(2*z*x*h*(11*x-9) + 4*v*b*(2+u*(5*y-2*x-9)) +
        8*z*v*v*(1-u*(2*x+3)))
  (-h)*m*(B*c+D*a) - 4*h*(g+q)*(l*(e+2*w)-2*(b+z*v)) +
    2*B*h*h*a*j*l*(z*d+2*a) - rem

structure Inputs (R : Type) where
  B : R
  D : R
  H : R
  z : R
  w : R
  b : R
  a : R
  c : R
  d : R
  e : R
  shift : R
  rate : R

def value {R : Type} [Add R] [Mul R] [Sub R] [Neg R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5] [OfNat R 8]
    [OfNat R 9] [OfNat R 11] [OfNat R 220] [OfNat R 440] [OfNat R 48400] (p : Inputs R) :=
  poly p.B p.D p.H p.z p.w (p.b+p.shift) (p.a+220*p.shift)
    (p.z*p.w+p.rate*p.shift) (p.c+48400*p.shift) (p.d+440*p.rate*p.shift) p.e

/-- The linear upper bound on b in 1-z² is important on cells near 1. -/
def cut : ℕ → ℕ
  | 0 => 0
  | 1 => 84
  | 2 => 100
  | 3 => 107
  | 4 => 112
  | 5 => 115
  | 6 => 117
  | 7 => 119
  | n => 112+n

def coord (i : ℕ) : Segment := ⟨cut i*7812500000, cut (i+1)*7812500000⟩
def height (z : Segment) : Segment :=
  let h := (Segment.exactInt 1).sub (z.mul z)
  (⟨960000000000,979000000000⟩ : Segment).add ((⟨0,140000000000⟩ : Segment).mul h)

def cells (i : ℕ) : Inputs Delta :=
  let z := coord i
  ⟨.const ⟨0,1600000000⟩,.const ⟨-2000000000000,-1830000000000⟩,
    .const ⟨-100000000000,0⟩,.const z,.const ⟨-350000000000,-50000000000⟩,
    .const (height z),.const ⟨-400000000000,400000000000⟩,
    .const ⟨-350000000000000,350000000000000⟩,
    .const ⟨-40000000000000,40000000000000⟩,
    .const ⟨-14000000000000,14000000000000⟩,
    ⟨⟨-1000000,1000000⟩,.exactInt 1⟩,.const ⟨-11000000000,-10000000000⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem certified : ∀ i : Fin 16, scale ≤ (value (cells i)).slope.lo := by
  -- Each interval has a separate kernel certificate.
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd]
  repeat' apply And.intro
  all_goals decide +kernel

end Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic
