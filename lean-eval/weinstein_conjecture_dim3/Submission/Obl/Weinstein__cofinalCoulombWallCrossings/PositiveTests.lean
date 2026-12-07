-- Adapted from this LOT tree, o070/x0183 at fb27250, PositiveTests.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, PositiveTests.lean.
-- Adapted from this LOT tree, o060/x0156 at 41bfad9, PositiveTests.lean.
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Recovering pointwise inequalities from interval and smooth spatial tests -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open Filter MeasureTheory Set
open scoped Manifold ContDiff Interval Topology

/-- The primitive of a continuous function with this interval bound has slope at most b. -/
theorem le_of_interval_tests {f : ℝ → ℝ} (cf : Continuous f) {b : ℝ}
    (upper : ∀ s t : ℝ, s ≤ t → (∫ u in s..t, f u) ≤ (t-s)*b) (t : ℝ) : f t ≤ b := by
  let A := fun u : ℝ => (∫ v in (0:ℝ)..u, f v) - u*b
  have anti : Antitone A := by
    intro s t hst
    have add := intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (μ := volume) 0 s)
      (cf.intervalIntegrable (μ := volume) s t)
    have bound := upper s t hst
    dsimp only [A]
    linarith only [add,bound]
  have der : HasDerivAt A (f t-b) t := by
    simpa only [A,Pi.sub_def,one_mul,id_eq] using!
      (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
        cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).sub ((hasDerivAt_id t).mul_const b)
  have nonpos := anti.deriv_nonpos (x := t)
  rw [der.deriv] at nonpos
  exact sub_nonpos.mp nonpos

theorem abs_le_of_interval_tests {f : ℝ → ℝ} (cf : Continuous f) {b : ℝ}
    (bound : ∀ s t : ℝ, s ≤ t → |∫ u in s..t, f u| ≤ (t-s)*b) (t : ℝ) : |f t| ≤ b := by
  have pos := le_of_interval_tests cf (fun s t h => (le_abs_self _).trans (bound s t h)) t
  have neg := le_of_interval_tests cf.neg (b := b) (fun s t h => by
    simp only [Pi.neg_apply,intervalIntegral.integral_neg]
    exact (neg_le_abs _).trans (bound s t h)) t
  exact abs_le.mpr ⟨neg_le.mp neg,pos⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A smooth nonnegative test concentrated on the positive excess detects a point
above the bound. The measure needs to assign positive mass to every nonempty open set. -/
theorem le_of_positive_tests {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) {b : ℝ}
    (upper : ∀ ζ : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ → (∀ x, 0 ≤ ζ x) →
      (∫ x, ζ x*f x ∂μ) ≤ b*(∫ x, ζ x ∂μ)) (x : M) : f x ≤ b := by
  let ζ := fun p => expNegInvGlue (f p-b)
  have sc : ContDiff ℝ ∞ (fun u : ℝ => expNegInvGlue (u-b)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ := sc.contMDiff.comp hf
  have nonneg (p : M) : 0 ≤ ζ p := expNegInvGlue.nonneg _
  let q := fun p => ζ p*(f p-b)
  have cq : Continuous q := smooth.continuous.mul (hf.continuous.sub continuous_const)
  have hq (p : M) : 0 ≤ q p := by
    rcases le_or_gt (f p) b with hp|hp
    · simp only [q,ζ,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hp),zero_mul,le_refl]
    · exact mul_nonneg (nonneg p) (sub_nonneg.mpr hp.le)
  have integrable' {v : M → ℝ} (cv : Continuous v) : Integrable v μ :=
    cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ub := upper ζ smooth nonneg
  have eq : (∫ p, q p ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hq)
    simp only [q,mul_sub]
    rw [integral_sub (f := fun p => ζ p*f p) (g := fun p => ζ p*b) (integrable' (smooth.continuous.mul hf.continuous))
      (integrable' (smooth.continuous.mul continuous_const)), integral_mul_const]
    linarith only [ub]
  have ae := (integral_eq_zero_iff_of_nonneg hq (integrable' cq)).mp eq
  have v := congrFun (Measure.eq_of_ae_eq ae cq continuous_zero) x
  by_contra! hx
  exact (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hx)) (sub_pos.mpr hx)).ne' v

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
