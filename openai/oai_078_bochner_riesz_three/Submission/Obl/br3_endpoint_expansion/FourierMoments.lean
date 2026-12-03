import Submission.Obl.br3_endpoint_expansion.MomentAlgebra
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace Submission.Obl.br3_endpoint_expansion

open MeasureTheory Set
open scoped Interval Topology

noncomputable def fourierMomentIntegrand (f : ℝ → ℂ) (c : ℂ) (j : ℕ) (R t : ℝ) : ℂ :=
  f t * (c * (t : ℂ)) ^ j * Complex.exp ((c * (t : ℂ)) * (R : ℂ))

noncomputable def fourierMoment (a b : ℝ) (f : ℝ → ℂ) (c : ℂ) (j : ℕ) (R : ℝ) : ℂ :=
  ∫ t in a..b, fourierMomentIntegrand f c j R t

lemma hasDerivAt_fourierMomentIntegrand (f : ℝ → ℂ) (c : ℂ) (j : ℕ) (R t : ℝ) :
    HasDerivAt (fun R => fourierMomentIntegrand f c j R t)
      (fourierMomentIntegrand f c (j + 1) R t) R := by
  apply HasDerivAt.congr_deriv ((hasDerivAt_exp_mul_real (c * (t : ℂ)) R).const_mul
    (f t * (c * (t : ℂ)) ^ j))
  dsimp only [fourierMomentIntegrand]
  rw [pow_succ]
  ring

lemma hasDerivAt_fourierMoment (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (c : ℂ) (hc : c.re = 0) (j : ℕ) (R : ℝ) :
    HasDerivAt (fourierMoment a b f c j) (fourierMoment a b f c (j + 1) R) R := by
  have hcont : ∀ j R, Continuous (fourierMomentIntegrand f c j R) := by
    intro j R
    change Continuous (fun t : ℝ => f t * (c * (t : ℂ)) ^ j *
      Complex.exp ((c * (t : ℂ)) * (R : ℂ)))
    fun_prop
  have hbound : IntervalIntegrable
      (fun t : ℝ => ‖f t * (c * (t : ℂ)) ^ (j + 1)‖) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fourierMomentIntegrand f c j) (F' := fourierMomentIntegrand f c (j + 1))
    (s := univ) (bound := fun t : ℝ => ‖f t * (c * (t : ℂ)) ^ (j + 1)‖)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun R => (hcont j R).aestronglyMeasurable)
    ((hcont j R).intervalIntegrable a b)
    (hcont (j + 1) R).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ R _ => by
      dsimp only [fourierMomentIntegrand]
      rw [norm_mul, norm_exp_mul_real (c * (t : ℂ)) (by simp [Complex.mul_re, hc]) R, mul_one])
    hbound
    (Filter.Eventually.of_forall fun t _ R _ => hasDerivAt_fourierMomentIntegrand f c j R t)).2

lemma iteratedDeriv_fourierMoment (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (c : ℂ) (hc : c.re = 0) (j : ℕ) :
    iteratedDeriv j (fourierMoment a b f c 0) = fourierMoment a b f c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext R
    exact (hasDerivAt_fourierMoment a b hf c hc j R).deriv

lemma contDiff_fourierMoment (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (c : ℂ) (hc : c.re = 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fourierMoment a b f c 0) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [iteratedDeriv_fourierMoment a b hf c hc j]
  exact fun R => (hasDerivAt_fourierMoment a b hf c hc j R).differentiableAt

lemma endpointAmplitude_eq_fourierMoment (β : ℝ) (c : ℂ) :
    endpointAmplitude β c = fourierMoment 0 2 (endpointWeight β) c 0 := by
  funext R
  unfold endpointAmplitude fourierMoment
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [fourierMomentIntegrand]
  rw [pow_zero, mul_one, mul_comm (R : ℂ)]

lemma contDiff_endpointAmplitude {β : ℝ} (hβ : 0 ≤ β) (c : ℂ) (hc : c.re = 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (endpointAmplitude β c) := by
  rw [endpointAmplitude_eq_fourierMoment]
  exact contDiff_fourierMoment 0 2 (continuous_endpointWeight hβ) c hc

theorem iteratedDeriv_endpointAmplitude {β : ℝ} (hβ : 0 ≤ β) (c : ℂ) (hc : c.re = 0)
    (j : ℕ) (R : ℝ) :
    iteratedDeriv j (endpointAmplitude β c) R =
      c ^ j * (∫ t in (0 : ℝ)..2, ((t ^ (β + (j : ℝ)) : ℝ) : ℂ) * endpointFactor β t *
        Complex.exp ((c * (R : ℂ)) * (t : ℂ))) := by
  rw [endpointAmplitude_eq_fourierMoment,
    iteratedDeriv_fourierMoment 0 2 (continuous_endpointWeight hβ) c hc j]
  change (∫ t in (0 : ℝ)..2, fourierMomentIntegrand (endpointWeight β) c j R t) = _
  rw [← endpoint_moment_integral hβ c j R]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [fourierMomentIntegrand]
  rw [mul_comm (R : ℂ)]

end Submission.Obl.br3_endpoint_expansion
