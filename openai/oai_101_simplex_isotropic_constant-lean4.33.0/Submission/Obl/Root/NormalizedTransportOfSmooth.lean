import Submission.Obl.Root.SmoothTransportContraction
import Submission.Obl.Root.NormalizedTransportOfCoarse

open Set MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The only remaining existence premise: a smooth strictly convex transport
for each smooth uniformly convex target. Global Hessian bounds are consequences. -/
def SmoothPositiveGaussianExistence (m : ℕ) : Prop :=
  ∀ W : EuclideanSpace ℝ (Fin m) → ℝ, Regular W →
    ∃ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ φ ∧ ConvexOn ℝ univ φ ∧
      (∀ x, (coordinateJacobian (gradient φ) x).PosDef) ∧
      Measure.map (gradient φ) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))) =
        volume.withDensity (fun x => ENNReal.ofReal (density W x))

theorem SmoothPositiveGaussianExistence.coarse (hex : SmoothPositiveGaussianExistence m) :
    SmoothCoarseGaussianExistence m := by
  intro W hW
  obtain ⟨φ, hφ, hcφ, hpos, hlaw⟩ := hex W hW
  exact ⟨φ, SmoothTransportContraction.coarse_of_smooth_positive hW hφ hcφ hpos hlaw⟩

/-- Smooth positive Gaussian transport existence implies the full normalized
transport conclusion, including affine positivity and entropy invariance. -/
theorem normalized_transport_of_smooth_existence [Nonempty (Fin m)]
    {V : E → ℝ} (hV : Regular V) (hex : SmoothPositiveGaussianExistence m) :
    ∃ W φ : E → ℝ, ∃ A : E → Mat, ∃ L : E ≃ₗ[ℝ] E,
      Regular W ∧ NormalizedGaussianTransport W φ A ∧
      (∀ x y : E, inner ℝ x (L y) = inner ℝ (L x) y) ∧
      (∀ x : E, x ≠ 0 → 0 < inner ℝ x (L x)) ∧
      (∀ x : E, W x = V (L.symm x) + Real.log |LinearMap.det L.toLinearMap|) ∧
      entropy (density W) - Real.log (covariance (density W)).det / 2 =
        entropy (density V) - Real.log (covariance (density V)).det / 2 :=
  normalized_transport_of_coarse_existence hV hex.coarse

end Submission.Obl.Root
