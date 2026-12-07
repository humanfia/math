import Submission.Obl.Root.SmoothCoarseTransport
import Submission.Obl.Root.NormalizedTransportOfFamily

open Set MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The generic smooth existence premise suffices for the full normalization conclusion. -/
theorem normalized_transport_of_coarse_existence [Nonempty (Fin m)]
    {V : E → ℝ} (hV : Regular V) (hex : SmoothCoarseGaussianExistence m) :
    ∃ W φ : E → ℝ, ∃ A : E → Mat, ∃ L : E ≃ₗ[ℝ] E,
      Regular W ∧ NormalizedGaussianTransport W φ A ∧
      (∀ x y : E, inner ℝ x (L y) = inner ℝ (L x) y) ∧
      (∀ x : E, x ≠ 0 → 0 < inner ℝ x (L x)) ∧
      (∀ x : E, W x = V (L.symm x) + Real.log |LinearMap.det L.toLinearMap|) ∧
      entropy (density W) - Real.log (covariance (density W)).det / 2 =
        entropy (density V) - Real.log (covariance (density V)).det / 2 := by
  obtain ⟨S⟩ := smooth_affine_family_of_coarse_existence hV hex
  exact normalized_transport_of_smooth_family hV S

end Submission.Obl.Root
