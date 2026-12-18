import Submission.Lib.CliffordReturn

/-!
# Interior convergence and a moment bound

Convergence is tested only on compact sets of the slice s = 1. For the
links, a second moment in the five fixed coordinates controls the rest.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open scoped ENNReal

set_option autoImplicit false
namespace Submission.Lib.CliffordChart
noncomputable section

def SliceConvergence (P : ℕ → Profile) (H : Profile) : Prop :=
  ∀ C : Set X, IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
    ∀ x ∈ C, ‖iteratedFDeriv ℝ j (slice (P k)) x - iteratedFDeriv ℝ j (slice H) x‖ < ε

def ParamConvergence (A : ℕ → Param) (J : Param) : Prop :=
  ∀ C : Set Y, IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
    ∀ v ∈ C, ‖fderiv ℝ (A k) (v,1) - fderiv ℝ J (v,1)‖ < ε

/-- Weighted second moment of the first five coordinates on the unit link.
The Gram density weights the direction law in the source of the parametrization. -/
def moment (k : ℕ) (J : Param) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ z, ENNReal.ofReal (dot v v / (dot v v + dot z z)) *
    jac J (scale k) v (scale k * dot z z) ∂standard k ∂standard 4

def MomentBound (k : ℕ) (J : Param) : Prop :=
  moment k J ≤ ENNReal.ofReal (5 / ((k : ℝ) + 4)) * linkMean k J

end
end Submission.Lib.CliffordChart
