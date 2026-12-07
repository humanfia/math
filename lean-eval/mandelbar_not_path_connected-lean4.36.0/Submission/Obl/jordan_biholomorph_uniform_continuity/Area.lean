import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set MeasureTheory
open scoped ENNReal

/-- The real Jacobian of multiplication by a complex scalar is its squared norm. -/
lemma det_complex_mul (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

/-- The area formula for an injective holomorphic map on an open set. -/
lemma lintegral_norm_deriv_sq {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    (∫⁻ z in U, ENNReal.ofReal (‖deriv f z‖ ^ 2)) = volume (f '' U) := by
  have hd (z : ℂ) (hz : z ∈ U) :
      HasFDerivWithinAt f
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) U z :=
    ((hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  simpa only [det_complex_mul, abs_sq] using
    lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet hd hinj

/-- A bounded conformal image gives finite Dirichlet energy. -/
lemma lintegral_norm_deriv_sq_lt_top {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hb : Bornology.IsBounded (f '' U)) :
    (∫⁻ z in U, ENNReal.ofReal (‖deriv f z‖ ^ 2)) < ⊤ := by
  rw [lintegral_norm_deriv_sq hU hf hinj]
  exact hb.measure_lt_top

/-- The energy estimate specialized to the open partial homeomorphism in the obligation. -/
lemma biholomorph_finite_energy {U V : Set ℂ} (hU : IsOpen U)
    (hVb : Bornology.IsBounded V) (e : OpenPartialHomeomorph ℂ ℂ)
    (hUs : U ⊆ e.source) (he : AnalyticOnNhd ℂ (fun z : ℂ => e z) e.source)
    (hUV : (fun z : ℂ => e z) '' U = V) :
    (∫⁻ z in U, ENNReal.ofReal (‖deriv (fun w : ℂ => e w) z‖ ^ 2)) < ⊤ := by
  apply lintegral_norm_deriv_sq_lt_top hU
    (he.differentiableOn.mono hUs) (e.injOn.mono hUs)
  rwa [hUV]

end Submission.Obl.jordan_biholomorph_uniform_continuity
