-- Adapted from: here:o001
import Submission.Lib.CliffordGraph

/-! # Measuring the physical graphs by their third jets

Each jet is sampled on its own graph. At a collapsed orbit the material
derivative of the jet includes motion of the sampling point at fixed radius.
-/
open Submission.Lib.CliffordGraph Set
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTransport

/-- For each jet over the first domain find a partner over the second. -/
def Covers (a g : Scalar) (d : ℝ) : Prop :=
  ∀ z ∈ domain a, ∃ w ∈ domain g, ‖z - w‖ ≤ d ∧
    ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j a z - iteratedFDeriv ℝ j g w‖ ≤ d

def Band (a : Scalar) (d : ℝ) (g : Scalar) : Prop :=
  SmoothOdd g ∧ Covers a g d ∧ Covers g a d

/-- Derivative of g − σq along the curve of fixed q + y². -/
def slope (g : Scalar) (z : Base) (σ : ℝ) :=
  fderiv ℝ g z (-2*z.2,1) + 2*σ*z.2

def Guard (g : Scalar) (δ : ℝ) : Prop :=
  ∀ z ∈ domain g, δ * |z.2| ≤ z.1 ∧
    ∀ σ : ℝ, |σ| = 1 → δ ≤ |g z - σ*z.1| + |slope g z σ|

def KernelTest (f : Scalar) (t : ℝ) (g : Scalar) : Prop :=
  ∀ k, Trace g k → Linearized f t g k 0 → ∀ z ∈ domain g, k z = 0

def Speed (g k : Scalar) (d : ℝ) : Prop :=
  ∀ z ∈ domain g,
    (∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j k z‖ ≤ d) ∧
    ∀ σ : ℝ, |σ| = 1 → g z = σ*z.1 → ∀ c : ℝ, k z + c*slope g z σ = 0 →
      let X : Base := c • (-2*z.2,1)
      ‖X‖ ≤ d ∧ ∀ j : ℕ, j ≤ 3 →
        ‖iteratedFDeriv ℝ j k z + fderiv ℝ (iteratedFDeriv ℝ j g) z X‖ ≤ d

def DriveTest (f : Scalar) (t : ℝ) (g : Scalar) (d : ℝ) : Prop :=
  ∀ k, SmoothOdd k → Linearized f t g k 1 → Speed g k d

end Submission.Lib.CliffordTransport
