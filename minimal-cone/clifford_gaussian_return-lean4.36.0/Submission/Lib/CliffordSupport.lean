import Mathlib.Analysis.Normed.Module.WeakDual
import Submission.Lib.CliffordAngular.Angular

/-! # The triangle equation and a criterion using dual norm bounds

Adapted from: here:root (session x0050, Submission/Obl/Root/TriangleData.lean)

Definitions only. A shape A in the variables (r,q) parametrizes the normalized
signed graph by t=q A, Q=q (1−r A²) on the fixed triangle |q| ≤ r ≤ 1. The normal
is represented by its components in the coordinates (r,t,Q), and `scalar l A` is
the reduced equation at scale l. The kernel b describes a family of perturbations
of a center a, indexed by all functionals of norm at most one; `ErrorBound` is the
one-sided inequality between residuals and trial vectors L.
-/

open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSupport.Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

def ball (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (WeakDual ℝ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1

def ErrorBound (R : I → WeakDual ℝ E → ℝ) (L : I → E) :=
  ∀ (s : Finset I) (x : WeakDual ℝ E), x ∈ ball E →
    ∑ i ∈ s, R i x * (R i x - x (L i)) ≤ ‖∑ i ∈ s, R i x • L i‖

end Submission.Lib.CliffordSupport.Variational

namespace Submission.Lib.CliffordSupport.Quadratic

abbrev Shape := ℝ × ℝ → ℝ

structure Good (A : Shape) : Prop where
  smooth : ContDiff ℝ ∞ A
  even : ∀ r q, A (r,-q) = A (r,q)
  pos : ∀ r q, |q| ≤ r → r ≤ 1 → 0 < A (r,q)
  bound : ∀ r q, |q| ≤ r → r ≤ 1 → |q| * A (r,q)^2 < 1

abbrev Triple := ℝ × ℝ × ℝ
abbrev Pair := ℝ × ℝ

def T (A : Shape) (z : Pair) := z.2*A z
def D (A : Shape) (z : Pair) := z.2*(1-z.1*A z^2)
def data (A : Shape) (z : Pair) : Triple := (z.1,T A z,D A z)

/-- Coefficients for dr, dt and dQ, respectively. -/
structure Coeff where
  r : ℝ
  t : ℝ
  Q : ℝ

def project (A : Shape) (z : Pair) : Coeff :=
  let K := 1+z.1*A z^2
  ⟨z.2*A z^2/K, 2*z.1*A z/K, 1/K⟩

def normal (A : Shape) (z : Pair) : Coeff :=
  let P := project A z
  let u := Angular.dr (T A) z
  let v := Angular.dt (T A) z
  ⟨-u-v*P.r, 1-v*P.t, -v*P.Q⟩

def bias (l r : ℝ) := r+l*(1-r)-2
def drift (l r : ℝ) := 5+l-r-l*(1-r)
def extra (l r : ℝ) := (l-1)*(1-r)*(1-r+l*r)

def action (l r g d a b c : ℝ) :=
  (g + bias l r * d^2) * (a + bias l r * b - drift l r*d) - c + extra l r*d^3

structure Curv where
  rr : ℝ
  rq : ℝ
  qq : ℝ

def Curv.val (B : Curv) (u v : ℝ) := B.rr*u^2 + B.rq*u*v + B.qq*v^2

def curv (A : Shape) (z : Pair) : Curv :=
  let n := normal A z
  let H := n.t • fderiv ℝ (fderiv ℝ (T A)) z + n.Q • fderiv ℝ (fderiv ℝ (D A)) z
  ⟨H (1,0) (1,0), H (1,0) (0,1)+H (0,1) (1,0), H (0,1) (0,1)⟩

def Coeff.ax (a : Coeff) (p : Triple) := 2*a.r*p.1+a.t*p.2.1+2*a.Q*p.2.2

def Coeff.pair (a b : Coeff) (p : Triple) :=
  2*a.r*b.ax p + a.t*(2*b.r*p.2.1+b.t) + 4*a.Q*(b.r*p.2.2+b.Q*(p.1-p.2.1^2))

def Coeff.diff (a : Coeff) (p : Triple) :=
  4*(a.r^2+a.Q^2)*p.2.2 + 8*a.r*a.Q*(p.1-p.2.1^2)

def Coeff.shift (a : Coeff) (s : ℝ) : Coeff := ⟨a.r+s/2,a.t,a.Q⟩

def lap (n p : Coeff) (B : Curv) (x : Triple) :=
  10*n.r - (4*B.rr*x.1 + 2*B.rq*p.ax x + B.qq*p.pair p x)

def alongX (n p : Coeff) (B : Curv) (x : Triple) :=
  n.r*(2*x.1) + n.Q*(2*x.2.2) - B.val (2*x.1) (p.ax x)

def alongV (n p : Coeff) (B : Curv) (x : Triple) (v : Coeff) :=
  n.r*(2*v.pair v x) + n.Q*(2*v.diff x) - B.val (2*v.ax x) (p.pair v x)

def op (l : ℝ) (x : Triple) (n p : Coeff) (B : Curv) :=
  action l x.1 (n.pair n x) (n.ax x) (lap n p B x) (alongX n p B x)
    (alongV n p B x (n.shift (bias l x.1*n.ax x)))

def scalar (l : ℝ) (A : Shape) (z : Pair) :=
  op l (data A z) (normal A z) (project A z) (curv A z)

def Triangle (l : ℝ) (A : Shape) :=
  ∀ r q, 0 < r → r ≤ 1 → |q| ≤ r → scalar l A (r,q) = 0

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

def perturb (a : Triple → ℝ) (b : Triple → U) (x : WeakDual ℝ U) (l : ℝ) : Shape :=
  fun z => a (l,z) + x (b (l,z))

structure Sample (N : ℕ) where
  k : ℕ
  large : N ≤ k
  z : Pair
  pos : 0 < z.1
  top : z.1 ≤ 1
  width : |z.2| ≤ z.1

structure Fits (a : Triple → ℝ) (b : Triple → U) (l : ℝ) : Prop where
  even : ∀ r q, a (l,r,-q) = a (l,r,q) ∧ b (l,r,-q) = b (l,r,q)
  lo : ∀ r q, |q| ≤ r → r ≤ 1 → ‖b (l,r,q)‖ < a (l,r,q)
  hi : ∀ r q, |q| ≤ r → r ≤ 1 → |q| * (a (l,r,q) + ‖b (l,r,q)‖)^2 < 1

structure Tube (N : ℕ) (a : Triple → ℝ) (b : Triple → U) : Prop where
  center : ContDiff ℝ ∞ a
  kernel : ContDiff ℝ ∞ b
  limit : Fits a b 0
  eventually : ∀ k ≥ N, Fits a b (scale k)

variable {N : ℕ}

def test (m : ℕ) (a : Triple → ℝ) (b : Triple → U) (i : Sample N) (x : WeakDual ℝ U) :=
  let l := scale i.k
  let A := perturb a b x l
  (1 + i.z.1 * (A i.z)^2)^m * scalar l A i.z

end Submission.Lib.CliffordSupport.Quadratic
