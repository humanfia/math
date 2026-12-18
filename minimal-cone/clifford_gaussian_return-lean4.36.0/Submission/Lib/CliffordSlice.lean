import Submission.Lib.CliffordEnergy

/-! # One angular slice of the Gaussian strip

The radial derivative of the variation is an independent input on a
slice. A scalar multiplier controls the derivative of the square of one
moment. It can be chosen separately between successive observations.
-/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordAngular.Angular

set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSlice

def kernel (r z : ℝ) : ℝ :=
  let k := 1/8 + 2*r*(1-r)
  3*(1-k)*z^2 + 9*k*z^8

/-- Radial derivative of the kernel in logarithmic radius. -/
def rate (r z : ℝ) : ℝ :=
  4*r*(1-r)*(1-2*r)*(9*z^8 - 3*z^2)

def moment (r : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ z in Ioo (0:ℝ) 1, kernel r z * v z

def transport (r : ℝ) (v n : ℝ → ℝ) : ℝ :=
  ∫ z in Ioo (0:ℝ) 1, kernel r z * n z + rate r z * v z

/-- Angular integral of the second variation on the positive half-strip. -/
def slice (A : Function2) (r : ℝ) (v n : ℝ → ℝ) : ℝ :=
  ∫ z in Ioo (0:ℝ) 1, hess (base A (r,z))
    (0, v z, n z, deriv v z) (0, v z, n z, deriv v z)

/-- The value and right derivative of a radial multiplier are g and d.
This is the corresponding bound for the angular quadratic form. -/
def lower (r g d : ℝ) (v n : ℝ → ℝ) : ℝ :=
  (2*r*(1-r)*d + (4-r/(1-r))*g) * (moment r v)^2 +
    2*g*moment r v * transport r v n

/-- The multiplier may have corners. Only its continuity is required
at the two ends of the radial interval. -/
def Certificate (A : Function2) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
    ∀ r ∈ Ioo a b, ∃ d : ℝ, HasDerivWithinAt g d (Ici r) r ∧
      ∀ v n : ℝ → ℝ, ContDiff ℝ ∞ v → Continuous n →
        lower r (g r) d v n ≤ slice A r v n ∧
        (slice A r v n = lower r (g r) d v n → ∀ z ∈ Ioo (0:ℝ) 1, v z = 0)

end Submission.Lib.CliffordSlice
