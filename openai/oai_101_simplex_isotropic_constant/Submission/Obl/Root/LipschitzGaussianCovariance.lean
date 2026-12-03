import Submission.Obl.Root.LipschitzGaussianPoincare
import Submission.Obl.Root.GaussianCovarianceUpper

/-! Covariance bounds for Lipschitz Gaussian transports with an almost-everywhere
Jacobian. These retain the sharp constants of the smooth statements. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology BigOperators MatrixOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LipschitzGaussianCovariance

open Submission.Lib.EntropyTools
open Submission.Obl.Entropy__gaussian_covariance_variational
open Submission.Obl.Entropy__continuous_jacobian_of_l2_limit

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

set_option synthInstance.maxHeartbeats 200000 in
/-- Scalar row derivatives of a Lipschitz map agree almost everywhere with the
corresponding row combination of any measurable Jacobian representative. -/
lemma ae_scalar_derivative {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (L : E →L[ℝ] ℝ) (r : Fin m) :
    ∀ᵐ x ∂γ, fderiv ℝ (fun y => L (F y)) x (PiLp.single 2 r (1:ℝ)) =
      L (fderiv ℝ F x (PiLp.single 2 r (1:ℝ))) := by
  filter_upwards [gaussian_absolutelyContinuous_volume.ae_le hF.ae_differentiableAt] with x hx
  erw [(L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
  rfl

/-- The covariance dominates the Gram matrix of the mean a.e. Jacobian. -/
theorem mean_jacobian_gram_le_covariance
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {J : E → Mat} (hJ : ∀ i j, MemLp (fun x => J x i j) 2 γ)
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j=(fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i) :
    (Matrix.of fun i j => ∫ x, J x i j ∂γ)*
      (Matrix.of fun i j => ∫ x, J x i j ∂γ).transpose ≤
      densityCovariance f (∫ x, f x • x) := by
  let B : Mat := fun i j => ∫ x, J x i j ∂γ
  have hFlp := transport_memLp hf0 hf hf2 hF.continuous hlaw
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((densityCovariance_isHermitian f _).sub ?_)
  · intro u
    let L : E →L[ℝ] ℝ := ∑ i, u i • EuclideanSpace.proj i
    have hL (x : E) : L x=∑ i, u i*x i := by simp [L]
    have hd (r : Fin m) : ∀ᵐ x ∂γ,
        fderiv ℝ (fun y => L (F y)) x (PiLp.single 2 r (1:ℝ)) = ∑ i, u i*J x i r := by
      filter_upwards [ae_scalar_derivative hF L r,hJF] with x hx hJx
      rw [hx,hL]
      simp_rw [← hJx]
    have hi (r : Fin m) :
        (∫ x, fderiv ℝ (fun y => L (F y)) x (PiLp.single 2 r (1:ℝ)) ∂γ) =
          ∑ i, u i*B i r := by
      rw [integral_congr_ae (hd r),integral_finsetSum _
        (fun i _ => ((hJ i r).integrable (by norm_num)).const_mul (u i))]
      simp only [integral_const_mul,B]
    have hp := LipschitzGaussianPoincare.mean_derivative_sq_le_variance
      (f := fun y => L (F y)) (L.lipschitz.comp hF) (hFlp.continuousLinearMap_comp L)
    have hv : (∫ x, (L (F x)-∫ y, L (F y) ∂γ)^2 ∂γ) =
        u ⬝ᵥ (densityCovariance f (∫ x, f x • x) *ᵥ u) := by
      rw [L.integral_comp_comm (hFlp.integrable (by norm_num)),
        transport_mean hf0 hf hF.continuous hlaw,densityCovariance_quadratic hf0 hf hf2]
      simpa only [map_sub,hL,PiLp.sub_apply,Finset.sum_sub_distrib,mul_sub] using
        transport_integral hf0 hf hF.continuous hlaw
          (g := fun x => (L (x-∫ y, f y • y))^2) (by fun_prop)
    rw [hv] at hp
    simp_rw [hi] at hp
    simpa only [star_trivial,sub_mulVec,dotProduct_sub,GaussianCovariance.gram_quadratic,
      sub_nonneg,B,Matrix.of_apply] using hp
  · change (B*B.transpose).IsHermitian
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose B).isHermitian

/-- Sharp Gaussian Poincare in covariance-trace form for Lipschitz transports. -/
theorem trace_covariance_le_jacobian_energy
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {J : E → Mat} (hJ : ∀ i j, MemLp (fun x => J x i j) 2 γ)
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j=(fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i) :
    (densityCovariance f (∫ x, f x • x)).trace ≤
      ∫ x, ((J x).transpose*J x).trace ∂γ := by
  have hFlp := transport_memLp hf0 hf hf2 hF.continuous hlaw
  have hp (i : Fin m) : (densityCovariance f (∫ x, f x • x)) i i ≤
      ∑ j, ∫ x, (J x i j)^2 ∂γ := by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hh := LipschitzGaussianPoincare.variance_le_derivative_energy
      (f := fun y => L (F y)) (L.lipschitz.comp hF) (hFlp.continuousLinearMap_comp L)
    have hd (j : Fin m) : (∫ x, (fderiv ℝ (fun y => L (F y)) x
        (PiLp.single 2 j (1:ℝ)))^2 ∂γ) = ∫ x, (J x i j)^2 ∂γ := by
      apply integral_congr_ae
      filter_upwards [ae_scalar_derivative hF L j,hJF] with x hx hJx
      rw [hx]
      change ((fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i)^2=(J x i j)^2
      rw [hJx]
    simp_rw [hd] at hh
    have hmean : (∫ x, L (F x) ∂γ)=L (∫ x, F x ∂γ) :=
      L.integral_comp_comm (hFlp.integrable (by norm_num))
    rw [hmean] at hh
    have hcov := transport_covariance hf0 hf hF.continuous hlaw i i
    change (densityCovariance f (∫ x, f x • x)) i i = _ at hcov
    rw [hcov]
    simpa only [L,EuclideanSpace.coe_proj,pow_two] using hh
  calc
    _ ≤ ∑ i, ∑ j, ∫ x, (J x i j)^2 ∂γ := Finset.sum_le_sum fun i _ => hp i
    _ = _ := by
      simp only [Submission.Lib.MatrixEntropy.trace_transpose_mul,← pow_two]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
        (fun j _ => (hJ i j).integrable_sq))]
      congr 1
      funext i
      rw [integral_finsetSum _ (fun j _ => (hJ i j).integrable_sq)]

/-- A positive a.e. Jacobian bounded by L controls covariance by its mean trace. -/
theorem trace_covariance_le_bound_mul_mean_trace
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {J : E → Mat} (hJ : ∀ i j, MemLp (fun x => J x i j) 2 γ)
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j=(fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i)
    {L : ℝ} (hb : ∀ᵐ x ∂γ, (J x).PosSemidef ∧ J x ≤ L • (1 : Mat)) :
    (densityCovariance f (∫ x, f x • x)).trace ≤ L*(∫ x, (J x).trace ∂γ) := by
  have he : Integrable (fun x => ((J x).transpose*J x).trace) γ := by
    simp only [Submission.Lib.MatrixEntropy.trace_transpose_mul,← pow_two]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hJ i j).integrable_sq
  have ht : Integrable (fun x => (J x).trace) γ :=
    integrable_finsetSum _ fun i _ => (hJ i i).integrable (by norm_num)
  apply (trace_covariance_le_jacobian_energy hf0 hf hf2 hF hlaw hJ hJF).trans
  rw [← integral_const_mul]
  apply integral_mono_ae he (ht.const_mul L)
  filter_upwards [hb] with x hx
  have hs : (J x).transpose=J x := by simpa using hx.1.isHermitian.eq
  rw [hs]
  exact GaussianCovariance.trace_square_le_scalar_mul_trace hx.1 hx.2

end Submission.Obl.Root.LipschitzGaussianCovariance
