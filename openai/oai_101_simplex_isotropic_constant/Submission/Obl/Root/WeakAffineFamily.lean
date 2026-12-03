import Submission.Obl.Root.NormalizationParameters
import Submission.Obl.Root.PositiveCompactSpectrum
import Submission.Obl.Root.WeakJacobianBounds
import Submission.Obl.Root.WeakGaussianTransport
import Submission.Obl.Root.LipschitzSupport

open Set MeasureTheory ProbabilityTheory
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential

/-- The affine Gaussian transports with the regularity and quantitative bounds
needed by weak normalization. Existence is proved from `Regular V`. -/
structure WeakAffineTransportFamily {m : ℕ} (V : EuclideanSpace ℝ (Fin m) → ℝ) where
  potential : NormalizationParameters m → EuclideanSpace ℝ (Fin m) → ℝ
  transport : NormalizationParameters m →
    (EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m))
  transport_eq : ∀ p, (transport p : _ → _) = gradient (potential p)
  contDiff : ∀ p, ContDiff ℝ 1 (potential p)
  convex : ∀ p, ConvexOn ℝ univ (potential p)
  law : ∀ p, Measure.map (gradient (potential p)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
    volume.withDensity (fun x => ENNReal.ofReal (affineDensity (positiveMatrixEquiv p.2) 0
      (density (normalizedPotential V p.1)) x))
  lowerConstant : ℝ
  upperConstant : ℝ
  lower_pos : 0 < lowerConstant
  upper_nonneg : 0 ≤ upperConstant
  lipschitz : ∀ p, LipschitzWith (Real.toNNReal (upperConstant * ‖p.2.val‖))
    (gradient (potential p))
  strong_monotone : ∀ p r, 0 < r → r • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ p.2.val →
    ∀ x y, (lowerConstant*r)*‖x-y‖^2 ≤
      inner ℝ (gradient (potential p) x-gradient (potential p) y) (x-y)

namespace WeakAffineTransportFamily
variable {m : ℕ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
variable (S : WeakAffineTransportFamily V)
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

lemma ae_differentiable (p : NormalizationParameters m) :
    ∀ᵐ x ∂γ, DifferentiableAt ℝ (gradient (S.potential p)) x :=
  WeakGaussianTransport.gaussian_absolutelyContinuous.ae_le (S.lipschitz p).ae_differentiableAt

lemma hermitian (p : NormalizationParameters m) :
    ∀ᵐ x ∂γ, (coordinateJacobian (gradient (S.potential p)) x).IsHermitian := by
  filter_upwards [S.ae_differentiable p] with x hx
  exact coordinateJacobian_isHermitian ((S.contDiff p).differentiable one_ne_zero) hx

lemma lower (p : NormalizationParameters m) {r : ℝ} (hr : 0 < r)
    (hP : r • (1 : Mat) ≤ p.2.val) :
    ∀ᵐ x ∂γ, (S.lowerConstant*r) • (1 : Mat) ≤
      coordinateJacobian (gradient (S.potential p)) x := by
  filter_upwards [S.ae_differentiable p] with x hx
  exact scalar_le_coordinateJacobian ((S.contDiff p).differentiable one_ne_zero)
    (S.strong_monotone p r hr hP) hx

lemma upper (p : NormalizationParameters m) :
    ∀ᵐ x ∂γ, coordinateJacobian (gradient (S.potential p)) x ≤
      (S.upperConstant*‖p.2.val‖) • (1 : Mat) := by
  filter_upwards [S.ae_differentiable p] with x hx
  simpa only [Real.coe_toNNReal (S.upperConstant*‖p.2.val‖)
    (mul_nonneg S.upper_nonneg (norm_nonneg _))] using
    coordinateJacobian_le_scalar ((S.contDiff p).differentiable one_ne_zero) (S.lipschitz p) hx

lemma positive (p : NormalizationParameters m) :
    ∀ᵐ x ∂γ, (coordinateJacobian (gradient (S.potential p)) x).PosDef := by
  obtain ⟨r,hr,hfloor⟩ := compact_positive_spectral_floor (isCompact_singleton (x := p.2))
  filter_upwards [S.lower p hr (hfloor p.2 (mem_singleton _))] with x hx
  exact Submission.Lib.GaussianTransport.posDef_of_pos_scalar_le (mul_pos S.lower_pos hr) hx

lemma inverse_lipschitz (p : NormalizationParameters m) {r : ℝ} (hr : 0 < r)
    (hP : r • (1 : Mat) ≤ p.2.val) :
    LipschitzWith (Real.toNNReal (S.lowerConstant*r))⁻¹ (S.transport p).symm := by
  have ha := LipschitzSupport.antilipschitz_of_strongly_monotone (mul_pos S.lower_pos hr)
    (S.strong_monotone p r hr hP)
  intro x y
  have hh := ha ((S.transport p).symm x) ((S.transport p).symm y)
  rw [← S.transport_eq p] at hh
  simpa only [Homeomorph.apply_symm_apply] using hh

/-- The weak Jacobians share positive spectral intervals on compact parameter sets. -/
theorem compact_spectral_bounds (K : Set (NormalizationParameters m)) (hK : IsCompact K) :
    ∃ a : ℝ, ∃ B : ℝ≥0, 0 < a ∧ ∀ p ∈ K, ∀ᵐ x ∂γ,
      spectrum ℝ (coordinateJacobian (gradient (S.potential p)) x) ⊆ Icc a (B : ℝ) := by
  obtain ⟨r,hr,hfloor⟩ := compact_positive_spectral_floor (hK.image continuous_snd)
  obtain ⟨M,hM,hnorm⟩ :=
    (hK.image (continuous_subtype_val.comp continuous_snd)).isBounded.exists_pos_norm_le
  refine ⟨S.lowerConstant*r,⟨S.upperConstant*M,mul_nonneg S.upper_nonneg hM.le⟩,
    mul_pos S.lower_pos hr,?_⟩
  intro p hp
  filter_upwards [S.hermitian p,S.lower p hr (hfloor p.2 ⟨p,hp,rfl⟩),S.upper p] with x hs hl hu
  intro z hz
  have hlo := (algebraMap_le_iff_le_spectrum hs.isSelfAdjoint).mp
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hl) z hz
  have hhi := (le_algebraMap_iff_spectrum_le hs.isSelfAdjoint).mp
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hu) z hz
  exact ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_left (hnorm _ ⟨p,hp,rfl⟩) S.upper_nonneg)⟩

end WeakAffineTransportFamily
end Submission.Obl.Root
