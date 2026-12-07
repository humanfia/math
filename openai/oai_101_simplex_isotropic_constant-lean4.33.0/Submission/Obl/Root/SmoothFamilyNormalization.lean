import Submission.Obl.Root.SmoothAffineFamily
import Submission.Obl.Root.HomotopyCovarianceBounds
import Submission.Obl.Root.TransportNormalizationBounds
import Submission.Obl.Root.NormalizedTransportParameter
import Submission.Obl.Root.AffinePotential

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root
open Submission.Lib.GaussianTransport Submission.Lib.EntropyTools
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open Submission.Obl.Entropy__c1_bounded_matrix_calculus
open HomotopyPotential DensityLone GaussianMatrixSmooth NormalizationBounds

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- The normalized Gaussian transport data used by the entropy estimate. -/
def NormalizedGaussianTransport (W φ : E → ℝ) (A : E → Mat) : Prop :=
  ContDiff ℝ ∞ φ ∧ ConvexOn ℝ univ φ ∧
  (∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) ∧ (∀ x, (A x).IsHermitian) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ x i j, |A x i j| ≤ R) ∧
  (∀ x i j, cfc gaussianHazard (A x) i j =
    (fderiv ℝ (gradient φ) x (PiLp.single 2 j (1 : ℝ))) i) ∧
  Measure.map (gradient φ) γ = volume.withDensity (fun x => ENNReal.ofReal (density W x)) ∧
  (∀ i j, (∫ x, A x i j ∂γ) = 0)

namespace SmoothAffineTransportFamily
variable {V : EuclideanSpace ℝ (Fin m) → ℝ} (S : SmoothAffineTransportFamily V)

lemma normalized_of_zero (p : NormalizationParameters m)
    (hz : symmetricNormalization (S.potential p) = 0) :
    ∃ A, NormalizedGaussianTransport
      (affinePotential V p.1 (positiveMatrixEquiv p.2) 0) (S.potential p) A := by
  obtain ⟨a, B, ha, hs⟩ := S.spectral_bounds p
  apply normalized_parameter_of_zero (S.smooth p) (S.convex p)
    (J := coordinateJacobian (gradient (S.potential p))) (fun _ _ _ => rfl)
    (S.positive p) ha hs
  · simpa only [affineDensity_eq_exp_potential, affinePotential] using S.law p
  · exact (symmetricNormalization_eq_zero_iff _).mp hz

/-- All zeros of a smooth affine transport family lie in one compact matrix region. -/
theorem zero_bounds [Nonempty (Fin m)] (hV : Regular V) :
    ∃ l u : ℝ, 0 < l ∧ ∀ p : NormalizationParameters m,
      symmetricNormalization (S.potential p) = 0 →
      l • (1 : Mat) ≤ (p.2.val : Mat) ∧ ‖p.2.val‖ ≤ u := by
  obtain ⟨c, C, hc, hC, hcov⟩ := homotopy_covariance_bounds hV
  let l := gaussianHazard 0 / Real.sqrt C
  let a := inverseGaussianHazard (S.lowerConstant * l)
  let u := (S.upperConstant * ((m : ℝ) * gaussianGap a)) / c
  refine ⟨l, u, div_pos (gaussianHazard_pos 0) (Real.sqrt_pos.mpr hC), ?_⟩
  intro p hz
  obtain ⟨A, _, _, hAs, hAH, hAb, hAJ, _, hAm⟩ := S.normalized_of_zero p hz
  have hAc : Continuous A := (contDiff_matrix_of_entries hAs).continuous
  have he (x : E) : cfc gaussianHazard (A x) = coordinateJacobian (gradient (S.potential p)) x := by
    ext i j
    exact hAJ x i j
  have hr := InterpolationEntropy.regular_normalizedPotential hV p.1.property
  have hp (x : E) : 0 ≤ density (normalizedPotential V p.1) x := (Real.exp_pos _).le
  have hF : ContDiff ℝ 1 (gradient (S.potential p)) :=
    Submission.Obl.Entropy__transport_covariance_completion.contDiff_gradient (S.smooth p)
      (s := 1) (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hb := transport_normalization_zero_bounds
    (affineDensity_nonneg (positiveMatrixEquiv p.2) 0 hp)
    (integrable_affineDensity (positiveMatrixEquiv p.2) 0 hr.2.1)
    (integrable_second_affineDensity (positiveMatrixEquiv p.2) 0 hp hr.2.1 hr.2.2.2.1)
    hF (S.law p) hAc hAH hAb hAJ hAm p.2.property
    (covariance_positive_affine_homotopy hV p.1 p.2) hc hC S.lower_pos S.upper_nonneg
    (hcov p.1 p.1.property).1 (hcov p.1 p.1.property).2
    (fun r hr hP x => by rw [he]; exact S.lower p r hr hP x)
    (fun x => by rw [he]; exact S.upper p x)
  exact ⟨hb.1, hb.2.1⟩

/-- Proposition 2.3's normalization zero, conditional only on smooth transports
with the two Caffarelli bounds. All continuity and degree inputs are discharged. -/
theorem exists_normalization_zero [Nonempty (Fin m)] (hV : Regular V) :
    ∃ P, symmetricNormalization (S.potential (⟨1, by simp⟩, P)) = 0 := by
  obtain ⟨l, u, hl, hb⟩ := S.zero_bounds hV
  apply S.exists_zero_of_compact hV
    (isCompact_positiveMatrix_lift (normalizationRegion_isCompact l u)
      (fun P hP => posDef_of_pos_scalar_le hl hP.1))
  intro t P hz
  exact hb (t, P) hz

end SmoothAffineTransportFamily
end Submission.Obl.Root
