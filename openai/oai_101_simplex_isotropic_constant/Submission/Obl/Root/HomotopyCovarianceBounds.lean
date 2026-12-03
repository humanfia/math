import Submission.Obl.Root.PositiveMatrixLinear
import Submission.Obl.Root.HomotopyMean

open Set MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root
open Submission.Lib.EntropyTools
open Submission.Obl.Entropy__affine_exponential_moments
open Submission.Obl.Entropy__smooth_approximation
open HomotopyPotential

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma linMatrix_positiveMatrixEquiv (P : PositiveMatrix (Fin m)) :
    linMatrix (positiveMatrixEquiv P) = (P.val : Mat) := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (positiveMatrixEquiv P).toLinearMap = _
  have he : (positiveMatrixEquiv P).toLinearMap = Matrix.toEuclideanLin (P.val : Mat) := by
    convert! congrArg ContinuousLinearMap.toLinearMap (positiveMatrixEquiv_clm P) using 1
  rw [he]
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (Matrix.toEuclideanLin (P.val : Mat)) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

lemma matrix_bounds_of_quadratic {C : Mat} (hC : C.IsHermitian) {a b : ℝ}
    (hb : ∀ v : E, a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (C *ᵥ v.ofLp) ∧
      v.ofLp ⬝ᵥ (C *ᵥ v.ofLp) ≤ b * ‖v‖ ^ 2) :
    a • (1 : Mat) ≤ C ∧ C ≤ b • (1 : Mat) := by
  constructor
  · apply Matrix.le_iff.2
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hC.sub (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint a)))
    intro v
    have h := (hb (WithLp.toLp 2 v)).1
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      star_trivial, dotProduct] at h ⊢
    simpa only [WithLp.ofLp_toLp, pow_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm, mul_assoc] using
      sub_nonneg.mpr h
  · apply Matrix.le_iff.2
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint b)).sub hC)
    intro v
    have h := (hb (WithLp.toLp 2 v)).2
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      star_trivial, dotProduct] at h ⊢
    simpa only [WithLp.ofLp_toLp, pow_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm, mul_assoc] using
      sub_nonneg.mpr h

/-- Covariance matrices of the normalized interpolation have common Loewner bounds. -/
theorem homotopy_covariance_bounds [Nonempty (Fin m)] {V : E → ℝ} (hV : Regular V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ ∈ Icc (0 : ℝ) 1,
      c • (1 : Mat) ≤ densityCovariance (density (normalizedPotential V θ))
        (∫ x, density (normalizedPotential V θ) x • x) ∧
      densityCovariance (density (normalizedPotential V θ))
        (∫ x, density (normalizedPotential V θ) x • x) ≤ C • (1 : Mat) := by
  obtain ⟨_, c, C, hc, hcC, hb⟩ :=
    ExponentialInterpolation.gaussian_interpolation_covariance_continuous_and_bounded
      hV.1.1.continuous hV.2.1 hV.2.2.2.1
  refine ⟨c, C, hc, hc.trans_le hcC, ?_⟩
  intro θ hθ
  apply matrix_bounds_of_quadratic (densityCovariance_isHermitian _ _)
  have he := funext (HomotopyMean.density_normalizedPotential_eq hV.1.1.continuous hV.2.1 hθ)
  rw [he]
  exact hb θ hθ

/-- The covariance of an affine homotopy target is the congruence P C P. -/
theorem covariance_positive_affine_homotopy {V : E → ℝ} (hV : Regular V)
    (θ : Icc (0 : ℝ) 1) (P : PositiveMatrix (Fin m)) :
    let f := affineDensity (positiveMatrixEquiv P) 0 (density (normalizedPotential V θ))
    densityCovariance f (∫ x, f x • x) =
      (P.val : Mat) * densityCovariance (density (normalizedPotential V θ))
        (∫ x, density (normalizedPotential V θ) x • x) * (P.val : Mat) := by
  dsimp only
  have hr := InterpolationEntropy.regular_normalizedPotential hV θ.property
  have hp (x : E) : 0 ≤ density (normalizedPotential V θ) x := (Real.exp_pos _).le
  rw [mean_affineDensity _ _ hr.2.1
    (integrable_density_smul hp hr.2.1 hr.2.2.2.1) hr.2.2.1]
  rw [covariance_affineDensity _ _ _ hp hr.2.1 hr.2.2.2.1,
    linMatrix_positiveMatrixEquiv]
  congr 1
  exact P.property.isHermitian.eq

end Submission.Obl.Root
