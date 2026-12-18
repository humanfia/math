-- Adapted from: here:o015
import Submission.Lib.CliffordStripTrials

/-! # A frozen linear problem in logarithmic squared radius

The two ends are handled separately. The open problem has angular control
up to the rim, and no bounds on radial derivatives there. The test for a
kernel uses smooth directions in compact strip coordinates.
-/
open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt jet)
open Submission.Lib.CliffordTriangle.Cylinder (area)
open Submission.Lib.CliffordTriangle.Triangle (op)
open Submission.Lib.CliffordStripTrials (mix simplex)
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordLogStrip

abbrev Point := ℝ × ℝ
abbrev inside := Iio (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1
abbrev Row := ↥inside

def pull (V : Function2) (p : Point) := V (Real.exp p.1, p.2)
def shape (U : Function2) (p : Point) := √p.1 * U (Real.log p.1, p.2)
def raw (U : Function2) (p : Point) :=
  op 0 (Real.exp p.1) p.2 (jet (shape U) (Real.exp p.1, p.2))

/-- The Euler equation for variations of latitude. -/
def euler (U : Function2) (p : Point) :=
  let r := Real.exp p.1
  let b := shape U (r,p.2)
  let a := 2*r*(1-r)*dr (shape U) (r,p.2)
  let m := area 1 p.2 b a (dt (shape U) (r,p.2))
  (-(1+b^2)) * raw U p / (√m)^3

def jac (A W : Function2) (p : Point) :=
  deriv (fun t : ℝ => euler (A + t • W) p) 0

def variation (U W : Function2) (p : Point) :=
  deriv (fun t : ℝ => raw (U + t • W) p) 0

def Even (U : Function2) :=
  ∀ u z : ℝ, u < 0 → |z| < 1 → U (u,-z) = U (u,z)

def Margins (c : ℝ) (U : Function2) :=
  ∀ u z : ℝ, u < 0 → |z| < 1 →
    c ≤ U (u,z) + z * dt U (u,z) ∧ Real.exp u * |z| * U (u,z)^2 ≤ 1-c

def growth (u : ℝ) := Real.exp ((-1/8 : ℝ)*u)

def Mild (U : Function2) :=
  ContDiff ℝ ∞ U ∧ Even U ∧
    ∀ i j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u z : ℝ, u ≤ 0 → |z| ≤ 1 →
      ‖(dr^[i] (dt^[j] U)) (u,z)‖ ≤ C * growth u

/-- Only the derivatives with no radial differentiation need a uniform
bound near u = 0. Smooth germs are required at the two angular edges. -/
def Interior (Y : Function2) :=
  (∀ u z : ℝ, u < 0 → |z| ≤ 1 → ContDiffAt ℝ ∞ Y (u,z)) ∧ Even Y ∧
    ∀ i j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u z : ℝ, u < 0 → |z| ≤ 1 → (u ≤ -1 ∨ i = 0) →
      ‖(dr^[i] (dt^[j] Y)) (u,z)‖ ≤ C * growth u

/-- The reference is smooth in r and z, without requiring a smooth
function of r and rz or an exact solution. -/
structure Reference (A : Function2) : Prop where
  mild : Mild A
  pullback : ∃ V : Function2, ContDiff ℝ ∞ V ∧ (∀ r z, V (r,-z) = V (r,z)) ∧ A = pull V
  margins : ∃ c : ℝ, 0 < c ∧ Margins c A
  near : ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
    |shape A (r,z) - CliffordWindow.center (r,z)| ≤ 1 / 100000 ∧
    |2*r*(1-r)*(dr (shape A) (r,z) - dr CliffordWindow.center (r,z))| ≤ 1 / 10000 ∧
    |dt (shape A) (r,z) - dt CliffordWindow.center (r,z)| ≤ 1 / 10000

def mass (F : Function2) :=
  ∫ p in inside, (Real.exp p.1)^2 * CliffordWindow.rho (Real.exp p.1) * (F p)^2

/-- The same Gaussian estimate applies to inexact reference profiles. -/
def Gap (A : Function2) :=
  ∀ W : Function2, Mild W →
    mass (fun p => p.2 * √(Real.exp p.1) * W p) ≤ 10^6 * mass (jac A W)

def H (U : Function2) (i : Row) := euler U i.val
def L (A Y : Function2) (i : Row) := jac A Y i.val
def force (A U : Function2) := L A U - H U
def Step (A U Y : Function2) := L A Y = force A U

/-- Smooth directions have their own normalization, independent of the
trial set. A direction can be witnessed at a different row for each trial. -/
def Detects (S : Set Function2) :=
  ∀ V : Function2, ContDiff ℝ ∞ V → (∀ r z, V (r,-z) = V (r,z)) →
    (∃ p ∈ inside, pull V p ≠ 0) →
    ∃ (s : Finset Row) (d : ℝ), 0 < d ∧
      ∀ U ∈ S, ∃ i ∈ s, d ≤ |variation U (pull V) i.val|

def Bounds (n : ℕ) (C : ℝ) (U : Function2) :=
  ∀ j ≤ n, ∀ u z : ℝ, u ≤ 0 → |z| ≤ 1 →
    ‖iteratedFDeriv ℝ j U (u,z)‖ ≤ C * growth u

structure Trials (A : Function2) (S : Set Function2) : Prop where
  center : A ∈ S
  convex : Convex ℝ S
  smooth : ∀ U ∈ S, Mild U
  control : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ U ∈ S, Margins c U ∧ Bounds 4 C U
  detect : Detects S

/-- This tests outputs of the forced problem without asserting existence. -/
def Invariant (A : Function2) (S : Set Function2) :=
  ∀ U ∈ S, ∀ Y, Mild Y → Step A U Y → Y ∈ S

structure Classical (U : Function2) : Prop where
  regular : ContDiff ℝ 3 U
  even : Even U
  control : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Margins c U ∧ Bounds 3 C U
  equation : ∀ p ∈ inside, raw U p = 0

def Test (U : Function2) :=
  ∀ V : Function2, ContDiff ℝ ∞ V → (∀ r z, V (r,-z) = V (r,z)) →
    (∀ p ∈ inside, variation U (pull V) p = 0) → ∀ p ∈ inside, pull V p = 0

/-- Properties of a completion in interior jets. Only the two images need
compactness, in the pointwise topology on the open strip. -/
structure Completion (A : Function2) (S T : Set Function2) : Prop where
  subset : S ⊆ T
  convex : Convex ℝ T
  compact : IsCompact (H '' T)
  labels : IsCompact (L A '' T)
  density : force A '' T ⊆ closure (force A '' S)
  continuous : ∀ n : ℕ, ∀ V : Fin (n+1) → Function2, (∀ i, V i ∈ T) →
    ContinuousOn (H ∘ mix V) (simplex n)
  affine : ∀ n : ℕ, ∀ V : Fin (n+1) → Function2, (∀ i, V i ∈ T) →
    ∀ t ∈ simplex n, L A (mix V t) = (∑ i, t i • L A (V i))
  limit : ∀ U ∈ T, H U = 0 → Classical U ∧ Test U

end Submission.Lib.CliffordLogStrip
