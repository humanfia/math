import Submission.Obl.Root.NormalizationZero
import Submission.Obl.Root.NormalizationCovariance
import Submission.Obl.Root.NormalizationDomain

/-! The compact-zero estimates with all Gaussian covariance inputs discharged.
The covariance projection and sharp Poincare inputs are x0119's original
same-tree proofs in the imported GaussianCovariance modules. -/

open MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.NormalizationBounds

open Submission.Lib.GaussianTransport Submission.Lib.EntropyTools
open Submission.Obl.Root.GaussianCovariance

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- Proposition 2.3's explicit zero bounds for a bounded continuous Gaussian
transport parameter. Only the transport law, covariance transformation and
contraction estimates remain as geometric hypotheses. -/
theorem transport_normalization_zero_bounds
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x * ‖x‖^2) volume)
    {F : E → E} (hF : ContDiff ℝ 1 F)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {A : E → Mat} (hAc : Continuous A) (hA : ∀ x, (A x).IsHermitian)
    (hAb : ∃ R : ℝ, 0 < R ∧ ∀ x i j, |A x i j| ≤ R)
    (hJF : ∀ x i j, cfc gaussianHazard (A x) i j =
      (fderiv ℝ F x (PiLp.single 2 j (1 : ℝ))) i)
    (hmean : ∀ i j, (∫ x, A x i j ∂γ) = 0)
    {C P : Mat} (hP : P.PosDef)
    (hcov : densityCovariance f (∫ x, f x • x) = P * C * P)
    {cmin cmax dmin dmax : ℝ}
    (hcmin : 0 < cmin) (hcmax : 0 < cmax)
    (hdmin : 0 < dmin) (hdmax : 0 ≤ dmax)
    (hCmin : cmin • (1 : Mat) ≤ C) (hCmax : C ≤ cmax • (1 : Mat))
    (hcontractionLower : ∀ r : ℝ, 0 < r → r • (1 : Mat) ≤ P →
      ∀ x, (dmin * r) • (1 : Mat) ≤ cfc gaussianHazard (A x))
    (hcontractionUpper : ∀ x,
      cfc gaussianHazard (A x) ≤ (dmax * ‖P‖) • (1 : Mat)) :
    let l := gaussianHazard 0 / Real.sqrt cmax
    let a := inverseGaussianHazard (dmin * l)
    let u := (dmax * ((m : ℝ) * gaussianGap a)) / cmin
    l • (1 : Mat) ≤ P ∧ ‖P‖ ≤ u ∧ ‖P⁻¹‖ ≤ l⁻¹ := by
  let l := gaussianHazard 0 / Real.sqrt cmax
  let a := inverseGaussianHazard (dmin * l)
  let M := (m : ℝ) * gaussianGap a
  have hl : 0 < l := div_pos (gaussianHazard_pos 0) (Real.sqrt_pos.mpr hcmax)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg m) (gaussianGap_pos a).le
  have hAi : Integrable A γ := by
    obtain ⟨R, _, hb⟩ := hAb
    apply integrable_matrix_of_entries
    intro i j
    have hc : Continuous (fun x => A x i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hAc)
    exact (MemLp.of_bound hc.aestronglyMeasurable R
      (Filter.Eventually.of_forall fun x => by simpa using hb x i j) :
      MemLp (fun x => A x i j) 2 γ).integrable (by norm_num)
  have hJ := Submission.Obl.Entropy__c1_bounded_matrix_calculus.memLp_cfc_entries_of_bounded
    (μ := γ) A hAc hA hAb contDiff_gaussianHazard.continuous
  have hqi : Integrable (fun x => cfc gaussianHazard (A x)) γ :=
    integrable_matrix_of_entries (fun i j => (hJ i j).integrable (by norm_num))
  have hcovFloor := covariance_floor_of_normalization hf0 hf hf2 hF hlaw hA hAi hqi hJ hJF hmean
  rw [hcov] at hcovFloor
  have hfloor : l • (1 : Mat) ≤ P :=
    covariance_floor hP hcmax (gaussianHazard_pos 0).le hCmax hcovFloor
  have hparam (x : E) : ∀ s ∈ spectrum ℝ (A x), a ≤ s :=
    parameter_spectrum_lower (hA x) (mul_pos hdmin hl) (hcontractionLower l hl hfloor x)
  have hcovUpper := covariance_ceiling_of_normalization hf0 hf hf2 hF hlaw hA hAi hqi hJ
    hJF hmean (mul_nonneg hdmax (norm_nonneg P)) hparam hcontractionUpper
  rw [hcov] at hcovUpper
  have htrace : (P * C * P).trace ≤ (dmax * M) * ‖P‖ := by
    convert hcovUpper using 1
    dsimp only [M, gaussianGap]
    ring
  exact ⟨hfloor, covariance_ceiling hP.isHermitian hcmin (mul_nonneg hdmax hM) hCmin htrace,
    norm_inv_le_of_scalar_le hP hl hfloor⟩

end Submission.Obl.Root.NormalizationBounds
