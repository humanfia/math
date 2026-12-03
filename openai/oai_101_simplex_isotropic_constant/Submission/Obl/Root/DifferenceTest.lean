import Submission.Lib.EntropyRemainder.GaussianDensity

/-! Limits of finite-difference pairings with compact C1 tests. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Convolution

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.DifferenceTest

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

set_option synthInstance.maxHeartbeats 200000 in
/-- Translation of a compact C1 test can be differentiated even when the
observable is only locally integrable. -/
theorem hasDerivAt_test_translate {f ψ : E → ℝ}
    (hf : LocallyIntegrable f volume) (hψ : ContDiff ℝ 1 ψ)
    (hψK : HasCompactSupport ψ) (v : E) :
    HasDerivAt (fun t : ℝ => ∫ x, f x * ψ (x-t • v))
      (-(∫ x, f x * fderiv ℝ ψ x v)) 0 := by
  let g : E → ℝ := fun x => ψ (-x)
  have hg : ContDiff ℝ 1 g := hψ.comp contDiff_id.neg
  have hgK : HasCompactSupport g := hψK.comp_homeomorph (Homeomorph.neg E)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := hgK.hasFDerivAt_convolution_right L hf hg (0 : E)
  have he : ((f ⋆[L.precompR E, volume] fderiv ℝ g) 0) v =
      -(∫ x, f x * fderiv ℝ ψ x v) := by
    rw [convolution_precompR_apply L hf (hgK.fderiv ℝ)
      (hg.continuous_fderiv one_ne_zero), convolution_def, ← integral_neg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hg' : fderiv ℝ g (-x) = -(fderiv ℝ ψ x) := by
      have hh := (hψ.differentiable one_ne_zero (-(-x))).hasFDerivAt.comp (-x)
        ((hasFDerivAt_id (-x)).neg)
      simpa only [neg_neg, Function.comp_def, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.comp_id] using hh.fderiv
    simp only [zero_sub, hg', L, ContinuousLinearMap.mul_apply', neg_apply, mul_neg]
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd' : HasFDerivAt (f ⋆[L, volume] g)
      ((f ⋆[L.precompR E, volume] fderiv ℝ g) 0) ((0 : ℝ) • v) := by simpa using hd
  have hh := hd'.comp_hasDerivAt 0 hline
  rw [he] at hh
  convert! hh using 1
  ext t
  simp only [Function.comp_apply, convolution_def, L, ContinuousLinearMap.mul_apply', g, neg_sub]

/-- The distributional limit of a finite-difference quotient. -/
theorem pairing_tendsto {f ψ : E → ℝ}
    (hf : LocallyIntegrable f volume) (hψ : ContDiff ℝ 1 ψ)
    (hψK : HasCompactSupport ψ) (v : E) :
    Tendsto (fun t : ℝ => ∫ x, ((f (x+t • v)-f x)/t) * ψ x)
      (𝓝[≠] 0) (𝓝 (-(∫ x, f x * fderiv ℝ ψ x v))) := by
  have ht := (hasDerivAt_test_translate hf hψ hψK v).tendsto_slope_zero
  have he (t : ℝ) :
      (∫ x, ((f (x+t • v)-f x)/t) * ψ x) =
        t⁻¹ * ((∫ x, f x * ψ (x-t • v))-(∫ x, f x * ψ x)) := by
    have hi : Integrable (fun x => f x * ψ (x-t • v)) volume := by
      exact hf.integrable_smul_right_of_hasCompactSupport
        (hψ.continuous.comp (continuous_id.sub continuous_const))
        (hψK.comp_homeomorph (Homeomorph.subRight (t • v)))
    have hi' : Integrable (fun x => f (x+t • v) * ψ x) volume := by
      simpa only [add_sub_cancel_right] using hi.comp_add_right (t • v)
    have hi0 : Integrable (fun x => f x * ψ x) volume :=
      hf.integrable_smul_right_of_hasCompactSupport hψ.continuous hψK
    calc
      _ = t⁻¹ * (∫ x, f (x+t • v) * ψ x - f x * ψ x) := by
        rw [← integral_const_mul]
        congr 1
        ext x
        ring
      _ = t⁻¹ * ((∫ x, f (x+t • v) * ψ x)-(∫ x, f x * ψ x)) := by
        rw [integral_sub hi' hi0]
      _ = _ := by
        have hh := integral_add_right_eq_self (μ := (volume : Measure E))
          (fun x => f x * ψ (x-t • v)) (t • v)
        simp only [add_sub_cancel_right] at hh
        rw [hh]
  simpa only [zero_add, zero_smul, sub_zero, smul_eq_mul, he] using ht

/-- Gaussian finite differences converge against every compact C1 test to the
Gaussian adjoint derivative. -/
theorem gaussian_pairing_tendsto {f z : E → ℝ}
    (hf : LocallyIntegrable f volume) (hz : ContDiff ℝ 1 z)
    (hzK : HasCompactSupport z) (v : E) :
    Tendsto (fun t : ℝ => ∫ x, ((f (x+t • v)-f x)/t) * z x ∂stdGaussian E)
      (𝓝[≠] 0) (𝓝 (∫ x, f x * (inner ℝ x v * z x-fderiv ℝ z x v) ∂stdGaussian E)) := by
  let ρ : E → ℝ := Submission.Lib.EntropyRemainder.gaussianDensity
  have hρ : ContDiff ℝ 1 ρ := Submission.Lib.EntropyRemainder.gaussianDensity_contDiff
  have hd (x : E) : fderiv ℝ (fun y => ρ y*z y) x v =
      -(ρ x * (inner ℝ x v*z x-fderiv ℝ z x v)) := by
    erw [fderiv_mul (hρ.differentiable one_ne_zero x) (hz.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Submission.Lib.EntropyRemainder.fderiv_gaussianDensity, ρ]
    ring
  have ht := pairing_tendsto hf (hρ.mul hz) hzK.mul_left v
  have he (t : ℝ) :
      (∫ x, ((f (x+t • v)-f x)/t) * z x ∂stdGaussian E) =
        ∫ x, ((f (x+t • v)-f x)/t) * (ρ x*z x) := by
    rw [Submission.Lib.EntropyRemainder.gaussian_integral_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only [ρ]; ring
  have he' : -(∫ x, f x*fderiv ℝ (fun y => ρ y*z y) x v) =
      ∫ x, f x*(inner ℝ x v*z x-fderiv ℝ z x v) ∂stdGaussian E := by
    rw [← integral_neg, Submission.Lib.EntropyRemainder.gaussian_integral_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [hd]; dsimp only [ρ]; ring
  simpa only [he, he'] using ht

end Submission.Obl.Root.DifferenceTest
