import Submission.Lib.CliffordSecant

/-! # Prescribing a multiple of the first variation on the fixed strip

The multiplier changes the right hand side only. In the open strip,
multiplication of `residual` by the fixed factor r ρ(r) z gives the
Euler defect for the variable b = √r A(r,rz). The subtraction of the
prescribed term therefore leaves the second variation unchanged.
-/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSecant (Test)

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordWindowPath

def residual (A : Function2) (r z : ℝ) : ℝ :=
  let j := jet (shape A) (r,z)
  let m := Cylinder.area (Cylinder.radial 0 r) z j.y j.a j.b
  (1 + j.y^2) * op 0 r z j / (m * Real.sqrt m)

/-- At t = 1 the seed P is a solution. At t = 0 the forcing vanishes. -/
def OnPath (P : Function2) (t : ℝ) (A : Function2) : Prop :=
  ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 → residual A r z = t * residual P r z

/-- The bounds for compactness need only hold on the triangle. -/
structure Region (c L : ℝ) (A : Function2) : Prop where
  data : Data A
  window : Window A
  slope : ∀ p ∈ domain, c ≤ dt (time A) p
  bound : ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain, ‖iteratedFDeriv ℝ j A p‖ ≤ L

/-- Strictness of the tests imposed in addition to Data. -/
structure Strict (c L : ℝ) (A : Function2) : Prop where
  window : ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
    |shape A (r,z) - center (r,z)| < 1 / 100000 ∧
    |2 * r * (1-r) * (dr (shape A) (r,z) - dr center (r,z))| < 1 / 10000 ∧
    |dt (shape A) (r,z) - dt center (r,z)| < 1 / 10000
  slope : ∀ p ∈ domain, c < dt (time A) p
  bound : ∀ j : ℕ, j ≤ 3 → ∀ p ∈ domain, ‖iteratedFDeriv ℝ j A p‖ < L

/-- No smooth even null vector of the second variation on the strip. -/
def Regular (A : Function2) : Prop :=
  ∀ F, Test F → (∀ Y, Test Y → energy A (F + Y) = energy A Y) →
    ∀ p ∈ strip, F p = 0

end Submission.Lib.CliffordWindowPath
