import Submission.Lib.CliffordJacobi
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Polynomial tests for the Gaussian profile

A polynomial on the closed unit ball is lifted only near the normalized
section when computing the residual and its linearization. The same formula
applied to a compactly supported smooth limit gives the global profile.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Filter
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordPolynomial

def disk : Set X := {y | dot y y ≤ 1}

def embed (y : X) : Point := (y, 1 - dot y y)

def lift (F : X → ℝ) (q : Point) : ℝ :=
  let r := Real.sqrt (dot q.1 q.1 + q.2)
  r * F (r⁻¹ • q.1)

/-- Polynomial functions of bounded total degree with both signed symmetries. -/
def SignedPoly (n : ℕ) (P : X → ℝ) : Prop :=
  (∃ p : MvPolynomial (Fin 5) ℝ, p.totalDegree ≤ n ∧ ∀ y, P y = MvPolynomial.eval y p) ∧
  (∀ x y : X, sameBlocks x y → P x = P y) ∧ (∀ x : X, P (swap x) = -P x)

/-- Jet bounds on the larger closed ball of Euclidean radius two. -/
def Bounds (M : ℕ → ℝ) (n : ℕ) (P : X → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ n → ∀ y : X, dot y y ≤ 4 → ‖iteratedFDeriv ℝ j P y‖ ≤ M j

def error (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- Pointwise margins, one witness in the interior, and a residual inequality. -/
def Geometry (δ C : ℝ) (n : ℕ) (P : X → ℝ) : Prop :=
  (∃ y ∈ disk, |P y| ≤ error n ∧ δ ≤ |y 4| ∧ δ ≤ 1 - dot y y) ∧
  ∀ y ∈ disk,
    let q := embed y
    let H := lift P
    let g := gx H q
    let slack := C * |P y| + error n
    δ ≤ Q H q + slack ∧
    δ * dot y y ≤ dot y y * Q H q - dot y g ^ 2 + slack ∧
    |equation 0 H q| ≤ slack

def Probe (n : ℕ) (T : X → ℝ) : Prop :=
  SignedPoly n T ∧ ∀ j : ℕ, j ≤ 2 → ∀ y ∈ disk, ‖iteratedFDeriv ℝ j T y‖ ≤ 1

/-- Linearization including displacement of the zero level. -/
def jacobi (H V : Profile) (q : Point) : ℝ :=
  Q H q * linear H V q - V q * R H q

/-- The comparison point for each test may depend on both the test and y. -/
def Tests (C : ℝ) (n : ℕ) (P : X → ℝ) : Prop :=
  ∀ T, Probe n T → ∀ y ∈ disk, ∃ z ∈ disk, |P z| ≤ error n ∧
    |T y| ≤ C * (|P y| + |jacobi (lift P) (lift T) (embed z)|) + error n

/-- Uniform convergence of all derivatives up to order m on the closed unit ball. -/
def JetLimit (m : ℕ) (P : ℕ → X → ℝ) (F : X → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ m → TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (P i))
    (iteratedFDeriv ℝ j F) atTop disk

def SmoothCutoff (F : X → ℝ) : Prop := ContDiff ℝ ∞ F ∧ HasCompactSupport F

/-- Only a fixed positive multiple of the section values needs to be approximated. -/
def Approximable (V : Profile) : Prop :=
  ∃ (a : ℝ) (T : ℕ → X → ℝ), 0 < a ∧ (∀ i, ∃ n, Probe n (T i)) ∧
    JetLimit 2 T (fun y => a * V (embed y))

end Submission.Lib.CliffordPolynomial
