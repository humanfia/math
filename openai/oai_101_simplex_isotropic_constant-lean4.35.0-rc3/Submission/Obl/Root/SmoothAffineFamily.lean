import Submission.Obl.Root.GaussianEndpointFamily
import Submission.Obl.Root.PositiveCompactSpectrum
import Submission.Obl.Root.SubtypeContinuation

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Lib.GaussianTransport
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential

abbrev NormalizationParameters (m : ℕ) := Icc (0 : ℝ) 1 × PositiveMatrix (Fin m)

/-- The analytic input to the normalization argument: smooth convex transports
and the two Caffarelli estimates, uniform along the target interpolation. -/
structure SmoothAffineTransportFamily {m : ℕ} (V : EuclideanSpace ℝ (Fin m) → ℝ) where
  potential : NormalizationParameters m → EuclideanSpace ℝ (Fin m) → ℝ
  smooth : ∀ p, ContDiff ℝ ∞ (potential p)
  convex : ∀ p, ConvexOn ℝ univ (potential p)
  positive : ∀ p x, (coordinateJacobian (gradient (potential p)) x).PosDef
  law : ∀ p, Measure.map (gradient (potential p)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
    volume.withDensity (fun x => ENNReal.ofReal (affineDensity (positiveMatrixEquiv p.2) 0
      (density (normalizedPotential V p.1)) x))
  lowerConstant : ℝ
  upperConstant : ℝ
  lower_pos : 0 < lowerConstant
  upper_nonneg : 0 ≤ upperConstant
  lower : ∀ p r, 0 < r → r • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ p.2.val →
    ∀ x, (lowerConstant * r) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
      coordinateJacobian (gradient (potential p)) x
  upper : ∀ p x, coordinateJacobian (gradient (potential p)) x ≤
    (upperConstant * ‖p.2.val‖) • (1 : Matrix (Fin m) (Fin m) ℝ)

namespace SmoothAffineTransportFamily
variable {m : ℕ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
variable (S : SmoothAffineTransportFamily V)

/-- The common spectral intervals needed for continuity follow from contraction. -/
theorem compact_spectral_bounds (K : Set (NormalizationParameters m)) (hK : IsCompact K) :
    ∃ a : ℝ, ∃ B : ℝ≥0, 0 < a ∧ ∀ p ∈ K, ∀ x,
      spectrum ℝ (coordinateJacobian (gradient (S.potential p)) x) ⊆ Icc a (B : ℝ) :=
  compact_spectrum_of_contraction hK continuous_snd
    (fun p x => (S.positive p x).isHermitian) S.lower_pos S.upper_nonneg S.lower S.upper

/-- Each individual transport has a global positive spectral interval. -/
theorem spectral_bounds (p : NormalizationParameters m) :
    ∃ a : ℝ, ∃ B : ℝ≥0, 0 < a ∧ ∀ x,
      spectrum ℝ (coordinateJacobian (gradient (S.potential p)) x) ⊆ Icc a (B : ℝ) := by
  obtain ⟨a, B, ha, hs⟩ := S.compact_spectral_bounds {p} (isCompact_singleton)
  exact ⟨a, B, ha, hs p (mem_singleton p)⟩

/-- Joint continuity of the concrete normalization map. -/
theorem continuous_normalization (hV : Regular V) :
    Continuous (fun p => symmetricNormalization (S.potential p)) := by
  apply continuous_symmetricNormalization
  exact continuous_affine_transport_normalization hV
    (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property)
    (continuous_positiveMatrixEquiv_clm.comp continuous_snd) continuous_const
    S.smooth S.convex S.positive S.compact_spectral_bounds S.law

/-- The Gaussian endpoint of the concrete normalization map. -/
theorem normalization_initial (P : PositiveMatrix (Fin m)) :
    symmetricNormalization (S.potential (⟨0, by simp⟩, P)) =
      selfAdjointCFC inverseGaussianHazard P.val := by
  obtain ⟨a, B, ha, hs⟩ := S.spectral_bounds (⟨0, by simp⟩, P)
  exact symmetricNormalization_affine_gaussian_law V P (S.smooth _) (S.convex _)
    (S.positive _) ha hs (S.law _)

/-- Compactness of the zero set is the remaining input to finite-dimensional continuation. -/
theorem exists_zero_of_compact (hV : Regular V) {K : Set (PositiveMatrix (Fin m))}
    (hK : IsCompact K)
    (hzero : ∀ t P, symmetricNormalization (S.potential (t, P)) = 0 → P ∈ K) :
    ∃ P, symmetricNormalization (S.potential (⟨1, by simp⟩, P)) = 0 :=
  exists_zero_positive_homotopy (fun p => symmetricNormalization (S.potential p))
    (S.continuous_normalization hV) S.normalization_initial hK hzero

end SmoothAffineTransportFamily
end Submission.Obl.Root
