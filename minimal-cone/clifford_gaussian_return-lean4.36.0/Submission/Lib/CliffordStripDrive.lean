import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordSupport

/-! # Prescribed curvature on the triangle at a positive scale

The parameter multiplies a smooth odd prescription evaluated at the current
section coordinates. The normalization uses the squared length of the lifted
conormal. All bounds on amplitudes and variations use only the physical triangle.
-/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordWindow (strip rho)
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordStripDrive

def speedSq (l : ℝ) (A : Function2) (p : Pair) : ℝ :=
  let n := normal A p
  let x := data A p
  n.pair n x + bias l p.1 * (n.ax x)^2

def defect (k : ℕ) (f : Function2) (t : ℝ) (A : Function2) (p : Pair) : ℝ :=
  scalar (scale k) A p - t * f (p.1,T A p) * (Real.sqrt (speedSq (scale k) A p))^3

def Solves (k : ℕ) (f : Function2) (t : ℝ) (A : Function2) : Prop :=
  ∀ p ∈ domain, defect k f t A p = 0

def Amplitude (A : Function2) : Prop :=
  ContDiff ℝ ∞ A ∧ ∀ r q, A (r,-q) = A (r,q)

/-- Pointwise jet allowances for the entire path, in the triangle coordinates. -/
def allowance (j : ℕ) : ℝ := (10000:ℝ)^(j-1)/1000000

def Near (a A : Function2) (R : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain, ‖iteratedFDeriv ℝ j A p - iteratedFDeriv ℝ j a p‖ ≤ R * allowance j

def Bound (V : Function2) (R : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain, ‖iteratedFDeriv ℝ j V p‖ ≤ R

def Slow (V : Function2) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain, ‖iteratedFDeriv ℝ j V p‖ ≤ allowance j / 2

structure Reference (k : ℕ) (a f : Function2) : Prop where
  amplitude : Amplitude a
  smooth : ContDiff ℝ ∞ f
  odd : ∀ r y, f (r,-y) = -f (r,y)
  small : ∀ j : ℕ, j ≤ 8 → ∀ p, ‖p‖ ≤ 2 → ‖iteratedFDeriv ℝ j f p‖ ≤ (100000:ℝ)^j/(10:ℝ)^20
  start : Solves k f 1 a
  room : ∀ A, Amplitude A → Near a A 1 → Margins (1/100) A ∧ Bound A (10^9)

def reachable (k : ℕ) (a f : Function2) : Set ℝ :=
  {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ A, Amplitude A ∧ Near a A (1-t) ∧ Solves k f t A}

/-- The scalar d is the velocity of the prescribed parameter. -/
def Linearized (k : ℕ) (f : Function2) (t : ℝ) (A V : Function2) (d : ℝ) : Prop :=
  Amplitude V ∧ ∀ p ∈ domain,
    deriv (fun u : ℝ => defect k f (t+u*d) (A+u • V) p) 0 = 0

def TrivialKernel (k : ℕ) (f : Function2) (t : ℝ) (A : Function2) : Prop :=
  ∀ V, Linearized k f t A V 0 → ∀ p ∈ domain, V p = 0

def mass (V : Function2) : ℝ :=
  ∫ p in strip, p.1^2 * rho p.1 * (p.2 * V (p.1,p.1*p.2))^2

/-- First order approximation in the jets on the fixed triangle. -/
def Remainder (A V B : Function2) (s : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain,
    ‖iteratedFDeriv ℝ j B p - iteratedFDeriv ℝ j A p + s • iteratedFDeriv ℝ j V p‖ ≤ s * (allowance j / 2)

end Submission.Lib.CliffordStripDrive
