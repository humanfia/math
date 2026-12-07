import Submission.Obl.Root.NormalizationZero
import Submission.Obl.Root.LipschitzNormalizationCovariance
import Submission.Obl.Root.GaussianWeakJacobianLimit
import Submission.Obl.Root.MeasuredSpectralIntegrability

/-! Compact-zero estimates for Lipschitz transports and a.e. elliptic Jacobians. -/

open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakTransportNormalizationBounds

open Submission.Lib.GaussianTransport Submission.Lib.EntropyTools NormalizationBounds

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- Both compact-zero bounds follow from the weak transport law and contraction.
All parameter/Jacobian integrability is derived from Lipschitz and spectral bounds. -/
theorem zero_bounds
    {f : E → ℝ} (hf0 : ∀ x, 0≤f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {J : E → Mat}
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j=(fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i)
    {a₀ b₀ : ℝ} (ha₀ : 0<a₀)
    (hJ : ∀ᵐ x ∂γ, (J x).PosDef ∧ spectrum ℝ (J x) ⊆ Set.Icc a₀ b₀)
    (hmean : (∫ x, cfc inverseGaussianHazard (J x) ∂γ)=0)
    {C P : Mat} (hP : P.PosDef)
    (hcov : densityCovariance f (∫ x, f x • x)=P*C*P)
    {cmin cmax dmin dmax : ℝ}
    (hcmin : 0<cmin) (hcmax : 0<cmax) (hdmin : 0<dmin) (hdmax : 0≤dmax)
    (hCmin : cmin • (1:Mat) ≤ C) (hCmax : C ≤ cmax • (1:Mat))
    (hlo : ∀ r : ℝ, 0<r → r • (1:Mat) ≤ P →
      ∀ᵐ x ∂γ, (dmin*r) • (1:Mat) ≤ J x)
    (hhi : ∀ᵐ x ∂γ, J x ≤ (dmax*‖P‖) • (1:Mat)) :
    let l := gaussianHazard 0/Real.sqrt cmax
    let a := inverseGaussianHazard (dmin*l)
    let u := (dmax*((m:ℝ)*gaussianGap a))/cmin
    l • (1:Mat) ≤ P ∧ ‖P‖ ≤ u ∧ ‖P⁻¹‖ ≤ l⁻¹ := by
  let A : E → Mat := fun x => cfc inverseGaussianHazard (J x)
  have hJl (i j) := GaussianWeakJacobianLimit.memLp_jacobian_entry hF hJF i j
  have hJi : Integrable J γ := GaussianCovariance.integrable_matrix_of_entries
    (fun i j => (hJl i j).integrable (by norm_num))
  have hAi : Integrable A γ := MeasuredSpectralIntegrability.integrable_cfc
    hJi.aestronglyMeasurable
    (continuousOn_inverseGaussianHazard.mono (fun t ht => ha₀.trans_le ht.1))
    (hJ.mono fun x hx => ⟨hx.1.isHermitian,hx.2⟩)
  have hAH : ∀ᵐ x ∂γ, (A x).IsHermitian :=
    Eventually.of_forall (fun x => (cfc_predicate _ _ : IsSelfAdjoint (A x)))
  have he : ∀ᵐ x ∂γ, cfc gaussianHazard (A x)=J x := by
    filter_upwards [hJ] with x hx
    exact cfc_gaussianHazard_inverseGaussianHazard hx.1
  have hqi : Integrable (fun x => cfc gaussianHazard (A x)) γ := hJi.congr (Filter.EventuallyEq.symm he)
  have hql (i j) : MemLp (fun x => cfc gaussianHazard (A x) i j) 2 γ :=
    (memLp_congr_ae (he.mono fun x hx => congrArg (fun B : Mat => B i j) hx)).2 (hJl i j)
  have hqF : ∀ᵐ x ∂γ, ∀ i j, cfc gaussianHazard (A x) i j=
      (fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i := by
    filter_upwards [he,hJF] with x hx hfx
    simpa only [hx] using hfx
  have hqhi : ∀ᵐ x ∂γ, cfc gaussianHazard (A x) ≤ (dmax*‖P‖) • (1:Mat) := by
    filter_upwards [he,hhi] with x hx hix
    rwa [hx]
  have haA : ∀ᵐ x ∂γ, ∀ s ∈ spectrum ℝ (A x), inverseGaussianHazard a₀ ≤ s := by
    filter_upwards [hJ] with x hx
    exact fun s hs => (spectrum_inverseGaussianHazard_subset hx.1 ha₀ hx.2 hs).1
  have hfloorCov := (LipschitzNormalizationCovariance.normalization_covariance_bounds
    hf0 hf hf2 hF hlaw hAH hAi hqi hql hqF hmean (mul_nonneg hdmax (norm_nonneg P)) haA hqhi).1
  rw [hcov] at hfloorCov
  let l := gaussianHazard 0/Real.sqrt cmax
  let a := inverseGaussianHazard (dmin*l)
  let M := (m:ℝ)*gaussianGap a
  have hl : 0<l := div_pos (gaussianHazard_pos 0) (Real.sqrt_pos.mpr hcmax)
  have hfP : l • (1:Mat) ≤ P := covariance_floor hP hcmax
    (gaussianHazard_pos 0).le hCmax hfloorCov
  have haAl : ∀ᵐ x ∂γ, ∀ s ∈ spectrum ℝ (A x), a ≤ s := by
    filter_upwards [hAH,he,hlo l hl hfP] with x hx heq hlx
    apply parameter_spectrum_lower hx (mul_pos hdmin hl)
    rwa [heq]
  have ht := (LipschitzNormalizationCovariance.normalization_covariance_bounds
    hf0 hf hf2 hF hlaw hAH hAi hqi hql hqF hmean
    (mul_nonneg hdmax (norm_nonneg P)) haAl hqhi).2
  rw [hcov] at ht
  have ht' : (P*C*P).trace ≤ (dmax*M)*‖P‖ := by
    convert ht using 1
    dsimp only [M,gaussianGap]
    ring
  exact ⟨hfP,covariance_ceiling hP.isHermitian hcmin
    (mul_nonneg hdmax (mul_nonneg (Nat.cast_nonneg m) (gaussianGap_pos a).le)) hCmin ht',
    norm_inv_le_of_scalar_le hP hl hfP⟩

end Submission.Obl.Root.WeakTransportNormalizationBounds
