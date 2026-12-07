import Submission.Obl.Entropy__gaussian_covariance_variational.Scalar

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- The Gaussian gradient and divergence are adjoint on their full L2 domains,
expressed through their Hermite coefficients. No classical derivatives are needed. -/
theorem inner_eq_sum_of_coefficients (H k : GaussianL2 m)
    (v K : Fin m → GaussianL2 m)
    (hH : ∀ a, gaussianCoeff H a =
      ∑ r, Real.sqrt (a r : ℝ) * gaussianCoeff (v r) (lowerIndex a r))
    (hK : ∀ r a, gaussianCoeff (K r) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff k (raiseIndex a r)) :
    inner ℝ H k = ∑ r, inner ℝ (v r) (K r) := by
  classical
  have hterm (r : Fin m) (a : Fin m → ℕ) :
      (Real.sqrt (a r : ℝ) * gaussianCoeff (v r) (lowerIndex a r)) * gaussianCoeff k a =
        if 0 < a r then gaussianCoeff (v r) (lowerIndex a r) *
          gaussianCoeff (K r) (lowerIndex a r) else 0 := by
    by_cases hr : 0 < a r
    · rw [if_pos hr, hK, raiseIndex_lowerIndex a r hr]
      have he : ((lowerIndex a r) r : ℝ) + 1 = (a r : ℝ) := by
        simp only [lowerIndex, Function.update_self]
        have hh : a r - 1 + 1 = a r := by omega
        exact_mod_cast hh
      rw [he]
      ring
    · have hz : a r = 0 := by omega
      simp [hz]
  have hs (r : Fin m) : Summable (fun a =>
      (Real.sqrt (a r : ℝ) * gaussianCoeff (v r) (lowerIndex a r)) * gaussianCoeff k a) := by
    simpa only [hterm] using summable_lowerIndex r (summable_gaussianCoeff_mul (v r) (K r))
  rw [← tsum_gaussianCoeff_mul]
  simp only [hH, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun r _ => hs r)]
  apply Finset.sum_congr rfl
  intro r _
  simp only [hterm]
  exact (tsum_lowerIndex r (fun a => gaussianCoeff (v r) a * gaussianCoeff (K r) a)).trans
    (tsum_gaussianCoeff_mul (v r) (K r))

/-- Compact distributional testing determines all divergence coefficients. -/
theorem divergence_coefficients {H : E → ℝ} {v : Fin m → E → ℝ}
    (hH : MemLp H 2 γ) (hv : ∀ r, MemLp (v r) 2 γ)
    (hw : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x * z x ∂γ) = ∑ r, ∫ x, v r x *
        fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ)
    (a : Fin m → ℕ) :
    gaussianCoeff (hH.toLp H) a =
      ∑ r, Real.sqrt (a r : ℝ) * gaussianCoeff ((hv r).toLp (v r)) (lowerIndex a r) := by
  have hh := weak_h1_testing hH hv hw (hermiteEuclidean a)
    (contDiff_hermiteEuclidean a) (memLp_hermiteEuclidean a) (memLp_hermiteEuclidean_deriv a)
  simp_rw [fderiv_hermiteEuclidean, mul_left_comm (v _ _) (Real.sqrt _), integral_const_mul] at hh
  simpa only [gaussianCoeff_toLp] using hh

/-- Distributional testing extends to every Gaussian H1 test whose gradient is
specified by its Hermite coefficients. -/
theorem weak_testing_of_coefficients {H k : E → ℝ} {v K : Fin m → E → ℝ}
    (hH : MemLp H 2 γ) (hv : ∀ r, MemLp (v r) 2 γ)
    (hk : MemLp k 2 γ) (hK : ∀ r, MemLp (K r) 2 γ)
    (hw : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x * z x ∂γ) = ∑ r, ∫ x, v r x *
        fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ)
    (hcoef : ∀ r a, gaussianCoeff ((hK r).toLp (K r)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff (hk.toLp k) (raiseIndex a r)) :
    (∫ x, H x * k x ∂γ) = ∑ r, ∫ x, v r x * K r x ∂γ := by
  have hh := inner_eq_sum_of_coefficients (hH.toLp H) (hk.toLp k)
    (fun r => (hv r).toLp (v r)) (fun r => (hK r).toLp (K r))
    (divergence_coefficients hH hv hw) hcoef
  simpa only [inner_toLp_real] using hh

end Submission.Obl.Root.GaussianH1Duality
