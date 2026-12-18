import Submission.Lib.CliffordGauge
import Mathlib.Algebra.MvPolynomial.Degrees
import Submission.Lib.CliffordSobolev

/-! # Signed equations and polynomial tests on a round sphere

The variables are the equatorial coordinates of a section chart and the
axial coordinates scaled to give the round sphere. All derivatives in
the tests are tangent, so the ambient representatives of functions on
the sphere can be chosen freely.
-/

open CliffordGaussianReturn Filter Set MeasureTheory
open Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordRound

abbrev Index (k : ℕ) := Fin 4 ⊕ Fin k
abbrev Pt (k : ℕ) := E (Index k)
abbrev Fn (k : ℕ) := Pt k → ℝ
abbrev Spin (k : ℕ) := Index k × Index k

variable {k : ℕ}

def shell (k : ℕ) : Set (Pt k) := {p | dot p p = 1}
def foot (p : Pt k) : Y := fun i => p (.inl i)
def axial (p : Pt k) : E (Fin k) := fun i => p (.inr i)
def plane (y : Y) : X := ![y 0, y 1, y 2, y 3, 0]
def exchange (y : Y) : Y := ![y 2, y 3, y 0, y 1]

def Signed (u : Fn k) : Prop :=
  (∀ p ∈ shell k, ∀ q ∈ shell k,
    sameBlocks (plane (foot p)) (plane (foot q)) →
    dot (axial p) (axial p) = dot (axial q) (axial q) → u p = u q) ∧
  ∀ p ∈ shell k, u (Sum.elim (exchange (foot p)) (axial p)) = -u p

/-- Infinitesimal rotation in the ordered coordinate plane. -/
abbrev rot : Spin k → Fn k → Fn k := Angular.rot

/-- The first rotation in the word acts last. -/
abbrev word : List (Spin k) → Fn k → Fn k := Angular.word

def Smooth (u : Fn k) : Prop := ∀ p ∈ shell k, ContDiffAt ℝ ∞ u p

def UnitBall (u : Fn k) : Prop :=
  Smooth u ∧ Signed u ∧
  ∀ I : List (Spin k), I.length ≤ 2*k + 20 → ∀ p ∈ shell k, |word I u p| ≤ 1

def Edge (u : Fn k) : Prop :=
  UnitBall u ∧ ∃ I : List (Spin k), I.length ≤ 2*k + 20 ∧ ∃ p ∈ shell k, |word I u p| = 1

/-- Quasilinear coefficients with arguments (parameter, position, value, rotations). -/
abbrev Args (k : ℕ) := ℝ × Pt k × ℝ × E (Spin k)

structure Operator (k : ℕ) where
  A : Args k → Spin k → Spin k → ℝ
  B : Args k → ℝ

def applyOp (Q : Operator k) (r : ℝ) (u : Fn k) (p : Pt k) : ℝ :=
  let z : Args k := (r, p, u p, fun i => rot i u p)
  (∑ i, ∑ j, Q.A z i j * rot i (rot j u) p) + Q.B z

def linear (Q : Operator k) (r : ℝ) (u v : Fn k) (p : Pt k) : ℝ :=
  deriv (fun s : ℝ => applyOp Q r (u + s • v) p) 0

/-- Only the unperturbed jet needs pointwise positivity. The ordered
rotation indices are redundant, so the matrix may be completed in
directions that act trivially on functions. -/
structure Regular (Q : Operator k) : Prop where
  smoothA : ∀ p ∈ shell k, ∀ᶠ z in 𝓝 ((0,p,0,0) : Args k), ContDiffAt ℝ ∞ Q.A z
  smoothB : ∀ p ∈ shell k, ∀ᶠ z in 𝓝 ((0,p,0,0) : Args k), ContDiffAt ℝ ∞ Q.B z
  positive : ∀ p ∈ shell k, ∀ z : E (Spin k), z ≠ 0 →
    0 < ∑ i, ∑ j, Q.A (0,p,0,0) i j * z i * z j
  zero : ∀ p ∈ shell k, applyOp Q 0 0 p = 0
  signed : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ b : ℝ, |b| ≤ a → ∀ u : Fn k,
    UnitBall u → Signed (applyOp Q (a*b) (a • u))

/-- Unnormalized invariant integral, using radial projection. -/
def avg (u : Fn k) : ℝ :=
  ∫ p in Angular.band (Index k), u (Angular.proj p)

def PolynomialTrace (n : ℕ) (u : Fn k) : Prop :=
  ∃ P : MvPolynomial (Index k) ℝ, P.totalDegree ≤ n ∧
    ∀ p ∈ shell k, u p = MvPolynomial.eval p P

def Orthogonal (n : ℕ) (f : Fn k) : Prop :=
  ∀ g : Fn k, PolynomialTrace n g → avg (g * f) = 0

def Projected (Q : Operator k) (a b : ℝ) (n : ℕ) (u : Fn k) : Prop :=
  UnitBall u ∧ PolynomialTrace n u ∧ Orthogonal n (applyOp Q (a*b) (a • u))

def Test (Q : Operator k) (a b : ℝ) (n : ℕ) (u v : Fn k) : Prop :=
  Edge v ∧ PolynomialTrace n v ∧
  (v = u ∨ Orthogonal n (linear Q (a*b) (a • u) v))

def Energy (M : ℕ → ℝ) (u : Fn k) : Prop :=
  ∀ I : List (Spin k), Angular.energy (word I u) ≤ M I.length

/-- Base and full tube coordinates before lifting. -/
def disk : Set Y := {y | dot y y ≤ 1}

def base (J : Y → X) (y : Y) : Point := (J y, 1 - dot y y)

def frame (H : Profile) (J : Y → X) (z : Y × ℝ × ℝ) : Point :=
  let q := tube H (base J z.1) z.2.1
  (z.2.2 • q.1, z.2.2 ^ 2 * q.2)

/-- Equatorial disk coordinates and a smooth tube inverse up to and
across the boundary. The last coordinate is the dilation factor. -/
structure TubeChart (H : Profile) (δ : ℝ) (J : Y → X) : Prop where
  width : 0 < δ
  smooth : ∀ y ∈ disk, ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ J y'
  bij : BijOn (base J) disk {q ∈ unitSection | H q = 0}
  blocks : ∀ y ∈ disk, ∀ z ∈ disk, sameBlocks (J y) (J z) ↔ sameBlocks (plane y) (plane z)
  swap_eq : ∀ y ∈ disk, J (exchange y) = swap (J y)
  transverse : ∃ c > (0:ℝ), ∀ y ∈ disk, ∀ r : ℝ, |r| < δ →
    c ≤ deriv (fun s => H (tube H (base J y) s)) r
  inverse : ∃ G : Point → Y × ℝ × ℝ, ∀ y ∈ disk, ∀ r : ℝ, |r| < δ → ∀ a : ℝ, 0 < a →
    (∀ᶠ z in 𝓝 (y,r,a), G (frame H J z) = z) ∧
    ∀ᶠ p in 𝓝 (frame H J (y,r,a)), frame H J (G p) = p ∧ ContDiffAt ℝ ∞ G p

end Submission.Lib.CliffordRound
