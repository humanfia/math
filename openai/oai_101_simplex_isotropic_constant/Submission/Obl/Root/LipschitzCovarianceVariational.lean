import Submission.Obl.Root.LipschitzGaussianIBP
import Submission.Obl.Root.GaussianH1Duality

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LipschitzCovarianceVariational

open Submission.Lib.EntropyTools
open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational
open LipschitzGaussianIBP

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The centered variational estimate depends only on the weak derivative's
Hermite coefficients and its distributional decomposition. -/
theorem scalar_centered_bound_of_coefficients {F : E → ℝ} {D : Fin m → E → ℝ}
    (hF : MemLp F 2 γ) (hD : ∀ j, MemLp (D j) 2 γ) (hmean : (∫ x, F x ∂γ) = 0)
    (hd : ∀ j a, gaussianCoeff ((hD j).toLp (D j)) a =
      Real.sqrt (a j + 1 : ℝ) * gaussianCoeff (hF.toLp F) (raiseIndex a j))
    (a : Fin m → E → ℝ) (b : Fin m → Fin m → E → ℝ)
    (ha : ∀ j, MemLp (a j) 2 γ) (hb : ∀ r j, MemLp (b r j) 2 γ)
    (hw : ∀ j z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, (a j x - D j x) * z x ∂γ) =
        ∑ r, ∫ x, b r j x * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ) :
    (∫ x, (F x)^2 ∂γ) ≤
      (∑ j, ∫ x, (a j x)^2 ∂γ) + ∑ r, ∑ j, ∫ x, (b r j x)^2 ∂γ := by
  let f := hF.toLp F
  let d : Fin m → GaussianL2 m := fun j => (hD j).toLp (D j)
  have hf0 : gaussianCoeff f 0 = 0 := by
    simpa only [f, gaussianCoeff_toLp, hermiteEuclidean_zero, mul_one] using hmean
  have he := sum_resolvent_inner_eq f f d d hf0 hd hd
  rw [real_inner_self_eq_norm_sq, show ‖f‖ ^ 2 = ∫ x, (F x)^2 ∂γ from norm_toLp_sq hF] at he
  rw [← he]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    resolvent_dual_bound (d j) ((ha j).toLp (a j)) (fun r => (hb r j).toLp (b r j))
      (weak_gaussianCoeff (hD j) (ha j) (fun r => hb r j) (hw j)))
  simp only [norm_toLp_sq, Finset.sum_add_distrib] at hh
  simpa only [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin m))) (f := fun j r => ∫ x, (b r j x)^2 ∂γ)] using hh

/-- The Gaussian variational covariance estimate for Lipschitz scalar observables. -/
theorem scalar_covariance_bound {F : E → ℝ} {C : NNReal}
    (hF : LipschitzWith C F) (hF2 : MemLp F 2 γ)
    (a : Fin m → E → ℝ) (b : Fin m → Fin m → E → ℝ)
    (ha : ∀ j, MemLp (a j) 2 γ) (hb : ∀ r j, MemLp (b r j) 2 γ)
    (hw : ∀ j z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, (a j x - fderiv ℝ F x (PiLp.single 2 j (1 : ℝ))) * z x ∂γ) =
        ∑ r, ∫ x, b r j x * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ) :
    (∫ x, (F x - ∫ y, F y ∂γ)^2 ∂γ) ≤
      (∑ j, ∫ x, (a j x)^2 ∂γ) + ∑ r, ∑ j, ∫ x, (b r j x)^2 ∂γ := by
  let c := ∫ y, F y ∂γ
  let G := fun x => F x - c
  have hG : LipschitzWith C G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [G, dist_sub_right] using hF.dist_le_mul x y
  have hG2 : MemLp G 2 γ := hF2.sub (memLp_const c)
  have hmean : (∫ x, G x ∂γ) = 0 := by
    rw [show G = fun x => F x - c from rfl, integral_sub (hF2.integrable (by norm_num))
      (integrable_const c)]
    simp [c]
  apply scalar_centered_bound_of_coefficients hG2 (memLp_coordinate_derivative hG) hmean
    (fun j a => ?_) a b ha hb
  · intro j z hz hzc
    simpa only [G, fderiv_sub_const] using hw j z hz hzc
  · simp only [gaussianCoeff_toLp]
    exact integral_coordinate_derivative_hermite hG hG2 j a

set_option synthInstance.maxHeartbeats 200000 in
/-- Matrix-weighted covariance with an arbitrary weak decomposition of an
almost-everywhere Lipschitz Jacobian. This is the weak counterpart of o044. -/
theorem covariance_bound
    {f : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hf2 : Integrable (fun x => f x * ‖x‖ ^ 2) volume)
    {F : E → E} {C : NNReal} (hF : LipschitzWith C F)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (J a : E → Mat) (b : Fin m → E → Mat)
    (hJ : ∀ i j, MemLp (fun x => J x i j) 2 γ)
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j = (fderiv ℝ F x (PiLp.single 2 j (1 : ℝ))) i)
    (ha : ∀ i j, MemLp (fun x => a x i j) 2 γ)
    (hb : ∀ r i j, MemLp (fun x => b r x i j) 2 γ)
    (hw : ∀ i j z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, (a x i j - J x i j) * z x ∂γ) =
        ∑ r, ∫ x, b r x i j * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ)
    (P : Mat) (hP : P.PosDef) :
    (P * densityCovariance f (∫ x, f x • x)).trace ≤
      (∫ x, ((a x).transpose * P * a x).trace ∂γ) +
        ∑ r, ∫ x, ((b r x).transpose * P * b r x).trace ∂γ := by
  have hFlp := transport_memLp hf0 hf hf2 hF.continuous hlaw
  apply weighted_bound_of_quadratic_bound _ a b ha hb _ P hP
  intro u
  let L : E →L[ℝ] ℝ := ∑ i, u i • EuclideanSpace.proj i
  have hL (x : E) : L x = ∑ i, u i * x i := by simp [L]
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have hd (j : Fin m) : ∀ᵐ x ∂γ,
      fderiv ℝ (fun y => L (F y)) x (PiLp.single 2 j (1 : ℝ)) = ∑ i, u i * J x i j := by
    filter_upwards [hac.ae_le hF.ae_differentiableAt, hJF] with x hx hJx
    erw [(L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hL, ← hJx]
  have h := scalar_covariance_bound (F := fun y => L (F y))
    (L.lipschitz.comp hF) (hFlp.continuousLinearMap_comp L)
    (fun j x => ∑ i, u i * a x i j) (fun r j x => ∑ i, u i * b r x i j)
    (fun j => memLp_row a ha u j) (fun r j => memLp_row (b r) (hb r) u j) (fun j z hz hzc => ?_)
  · rw [densityCovariance_quadratic hf0 hf hf2]
    convert! h using 1
    rw [L.integral_comp_comm (hFlp.integrable (by norm_num)), transport_mean hf0 hf hF.continuous hlaw]
    simpa only [map_sub, hL, PiLp.sub_apply, Finset.sum_sub_distrib, mul_sub] using
      (transport_integral hf0 hf hF.continuous hlaw
        (g := fun x => (L (x - ∫ y, f y • y))^2) (by fun_prop)).symm
  · have he : (fun x => ((∑ i, u i * a x i j) -
        fderiv ℝ (fun y => L (F y)) x (PiLp.single 2 j (1 : ℝ))) * z x) =ᵐ[γ]
        fun x => ((∑ i, u i * a x i j) - ∑ i, u i * J x i j) * z x := by
      filter_upwards [hd j] with x hx
      rw [hx]
    rw [integral_congr_ae he]
    exact weak_row J a b hJ ha hb hw u j z hz hzc

end Submission.Obl.Root.LipschitzCovarianceVariational
