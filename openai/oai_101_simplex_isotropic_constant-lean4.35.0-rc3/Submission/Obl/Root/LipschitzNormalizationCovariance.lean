import Submission.Obl.Root.LipschitzGaussianCovariance
import Submission.Obl.Root.NormalizationCovariance

/-! The covariance estimates at normalization zeros need only a Lipschitz
transport and an almost-everywhere bounded Hermitian parameter field. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root.LipschitzNormalizationCovariance

open Submission.Lib.EntropyTools Submission.Lib.GaussianTransport

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- Both normalization-zero covariance bounds remain valid for a Lipschitz
transport, with all Jacobian and spectral identities only almost everywhere. -/
theorem normalization_covariance_bounds
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {A : E → Mat} (hA : ∀ᵐ x ∂γ, (A x).IsHermitian)
    (hAi : Integrable A γ) (hqi : Integrable (fun x => cfc gaussianHazard (A x)) γ)
    (hJ : ∀ i j, MemLp (fun x => cfc gaussianHazard (A x) i j) 2 γ)
    (hJF : ∀ᵐ x ∂γ, ∀ i j, cfc gaussianHazard (A x) i j =
      (fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i)
    (hmean : (∫ x, A x ∂γ)=0) {l L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ᵐ x ∂γ, ∀ a ∈ spectrum ℝ (A x), l ≤ a)
    (hbound : ∀ᵐ x ∂γ, cfc gaussianHazard (A x) ≤ L • (1 : Mat)) :
    gaussianHazard 0 ^ 2 • (1 : Mat) ≤ densityCovariance f (∫ x, f x • x) ∧
      (densityCovariance f (∫ x, f x • x)).trace ≤ L*((m:ℝ)*(gaussianHazard l-l)) := by
  constructor
  · have hB := integral_gaussianHazard_posDef_of_mean_zero hA hAi hqi hmean
    have he : (∫ x, cfc gaussianHazard (A x) ∂γ) =
        (Matrix.of fun i j => ∫ x, cfc gaussianHazard (A x) i j ∂γ) := by
      ext i j
      exact matrix_integral_apply hqi i j
    have hg := LipschitzGaussianCovariance.mean_jacobian_gram_le_covariance
      hf0 hf hf2 hF hlaw hJ hJF
    rw [← he,show (∫ x, cfc gaussianHazard (A x) ∂γ).transpose =
      (∫ x, cfc gaussianHazard (A x) ∂γ) by simpa using hB.isHermitian.eq,← pow_two] at hg
    exact (integral_gaussianHazard_sq_ge_of_mean_zero hA hAi hqi hmean).trans hg
  · have ht : (∫ x, (cfc gaussianHazard (A x)).trace ∂γ) ≤
        (m:ℝ)*(gaussianHazard l-l) := by
      have hh := integral_gaussianHazard_le_of_mean_zero hA hAi hqi hmean hl
      have htr := (Matrix.le_iff.mp hh).trace_nonneg
      have he : (∫ x, (cfc gaussianHazard (A x)).trace ∂γ) =
          (∫ x, cfc gaussianHazard (A x) ∂γ).trace :=
        (Matrix.traceLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap.integral_comp_comm hqi
      rw [he]
      simpa only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
        smul_eq_mul,sub_nonneg,mul_comm] using htr
    have hb : ∀ᵐ x ∂γ, (cfc gaussianHazard (A x)).PosSemidef ∧
        cfc gaussianHazard (A x) ≤ L • (1 : Mat) := by
      filter_upwards [hbound] with x hx
      exact ⟨Matrix.nonneg_iff_posSemidef.mp
        (cfc_nonneg (fun a _ => (gaussianHazard_pos a).le)),hx⟩
    exact (LipschitzGaussianCovariance.trace_covariance_le_bound_mul_mean_trace
      hf0 hf hf2 hF hlaw hJ hJF hb).trans (mul_le_mul_of_nonneg_left ht hL)

end Submission.Obl.Root.LipschitzNormalizationCovariance
