import Submission.Obl.Root.LipschitzDensityIBP
import Submission.Obl.Entropy__gaussian_covariance_variational.HermiteTests
import Submission.Obl.Entropy__gaussian_first_chaos_h1_projection.Projection
import Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.GaussianIBP

/-! Gaussian Hermite integration by parts for Lipschitz functions. Uses x0118's
LipschitzDensityIBP (source3915460) and the accepted Hermite calculus. -/

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LipschitzGaussianIBP

open Submission.Lib.GaussianTransport
open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational
open Submission.Obl.Entropy__continuous_jacobian_of_l2_limit

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma contDiff_gaussianDensity : ContDiff ℝ 1 (gaussianDensity : E → ℝ) :=
  Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.smooth_gaussianDensity.of_le (by simp)

lemma hasDerivAt_weighted_hermite (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => hermiteFunction n y * normalPDF y)
      (-(Real.sqrt (n+1 : ℝ)*hermiteFunction (n+1) x*normalPDF x)) x := by
  have hh := (hasDerivAt_hermitePoly_mul_pdf n x).div_const (Real.sqrt (n.factorial : ℝ))
  change HasDerivAt (fun y => (hermitePoly n).eval y*normalPDF y/Real.sqrt (n.factorial : ℝ))
    (-(hermitePoly (n+1)).eval x*normalPDF x/Real.sqrt (n.factorial : ℝ)) x at hh
  convert! hh using 1
  · ext y
    simp only [hermiteFunction]
    ring
  · simp only [hermiteFunction,sqrt_factorial_succ]
    have hn : Real.sqrt (n+1 : ℝ) ≠ 0 := by positivity
    field_simp

lemma hasFDerivAt_weighted_hermiteEuclidean (a : Fin m → ℕ) (x : E) :
    HasFDerivAt (fun x => hermiteEuclidean a x * gaussianDensity x)
      (∑ r : Fin m, (∏ s ∈ Finset.univ.erase r,
          hermiteFunction (a s) (x s)*normalPDF (x s)) •
        (-(Real.sqrt (a r+1 : ℝ)*hermiteFunction (a r+1) (x r)*normalPDF (x r)) •
          (EuclideanSpace.proj r : E →L[ℝ] ℝ))) x := by
  have he : (fun x => hermiteEuclidean a x * gaussianDensity x) =
      fun x : E => ∏ r, hermiteFunction (a r) (x r)*normalPDF (x r) := by
    ext y
    simp only [hermiteEuclidean,hermiteTensor,gaussianDensity,Finset.prod_mul_distrib]
    rfl
  rw [he]
  apply HasFDerivAt.finsetProd
  intro r _
  exact (hasDerivAt_weighted_hermite (a r) (x r)).comp_hasFDerivAt x
    (EuclideanSpace.proj r : E →L[ℝ] ℝ).hasFDerivAt

set_option synthInstance.maxHeartbeats 200000 in
lemma fderiv_weighted_hermiteEuclidean (a : Fin m → ℕ) (x : E) (r : Fin m) :
    fderiv ℝ (fun x => hermiteEuclidean a x * gaussianDensity x) x (PiLp.single 2 r (1 : ℝ)) =
      -(Real.sqrt (a r+1 : ℝ)*hermiteEuclidean (raiseIndex a r) x*gaussianDensity x) := by
  classical
  rw [(hasFDerivAt_weighted_hermiteEuclidean a x).fderiv]
  simp only [sum_apply,smul_apply,smul_eq_mul,EuclideanSpace.coe_proj,PiLp.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have he : hermiteEuclidean (raiseIndex a r) x*gaussianDensity x =
      (hermiteFunction (a r+1) (x r)*normalPDF (x r))*
        ∏ s ∈ Finset.univ.erase r, hermiteFunction (a s) (x s)*normalPDF (x s) := by
    simp only [hermiteEuclidean,hermiteTensor,gaussianDensity]
    rw [← Finset.prod_mul_distrib,← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    simp only [raiseIndex_self]
    congr 1
    apply Finset.prod_congr rfl
    intro s hs
    rw [raiseIndex,Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rfl
  rw [mul_assoc (Real.sqrt (a r+1 : ℝ)) (hermiteEuclidean (raiseIndex a r) x) (gaussianDensity x),he]
  ring

lemma memLp_coordinate_derivative {f : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (r : Fin m) : MemLp (fun x => fderiv ℝ f x (PiLp.single 2 r (1:ℝ))) 2 γ := by
  apply MemLp.of_bound (measurable_fderiv_apply_const ℝ f _).aestronglyMeasurable
    ((K:ℝ)*‖(PiLp.single 2 r (1:ℝ) : E)‖)
  apply Eventually.of_forall
  intro x
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lip' ℝ K.property (Eventually.of_forall fun y => hf.norm_sub_le y x))
      (norm_nonneg _))

/-- Hermite coefficients of an almost-everywhere Lipschitz derivative obey the
same raising-index identity as smooth derivatives. -/
theorem integral_coordinate_derivative_hermite {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hf2 : MemLp f 2 γ) (r : Fin m) (a : Fin m → ℕ) :
    (∫ x, fderiv ℝ f x (PiLp.single 2 r (1:ℝ))*hermiteEuclidean a x ∂γ) =
      Real.sqrt (a r+1 : ℝ)*(∫ x, f x*hermiteEuclidean (raiseIndex a r) x ∂γ) := by
  let ρ : E → ℝ := fun x => hermiteEuclidean a x*gaussianDensity x
  have hρ : ContDiff ℝ 1 ρ :=
    ((contDiff_hermiteEuclidean a).of_le (by simp)).mul contDiff_gaussianDensity
  have hρi : Integrable ρ volume := by
    convert integrable_density_smul ((memLp_hermiteEuclidean a).integrable (by norm_num)) using 1
    ext x
    simp only [ρ,smul_eq_mul,mul_comm]
  have hfρ : Integrable (fun x => f x*ρ x) volume := by
    convert integrable_density_smul (hf2.integrable_mul (memLp_hermiteEuclidean a)) using 1
    ext x
    simp only [ρ,smul_eq_mul,Pi.mul_apply]
    ring
  have hfdρ : Integrable (fun x => f x*fderiv ℝ ρ x (PiLp.single 2 r (1:ℝ))) volume := by
    simp only [ρ,fderiv_weighted_hermiteEuclidean]
    convert (integrable_density_smul
      (hf2.integrable_mul (memLp_hermiteEuclidean (raiseIndex a r)))).const_mul
      (-Real.sqrt (a r+1 : ℝ)) using 1
    ext x
    simp only [smul_eq_mul,Pi.mul_apply]
    ring
  have hh := LipschitzDensityIBP.density_ibp hf hρ hρi hfρ (PiLp.single 2 r (1:ℝ)) hfdρ
  simp only [ρ,fderiv_weighted_hermiteEuclidean] at hh
  rw [integral_gaussian_eq_density,integral_gaussian_eq_density]
  calc
    _ = ∫ x, ρ x*fderiv ℝ f x (PiLp.single 2 r (1:ℝ)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp [ρ]; ring
    _ = _ := hh
    _ = _ := by
      rw [← integral_neg,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring

end Submission.Obl.Root.LipschitzGaussianIBP
