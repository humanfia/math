import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Submission.Obl.iharm_propagation_joint_limit

/-- Uniform integral bounds on increasing nonnegative deficits give a finite pointwise bound. -/
lemma ae_lower_bound_of_antitone {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (f : ℕ → X → ℝ) (C H : ℝ)
    (hf : ∀ n, Integrable (f n) (ν : Measure X))
    (hmeas : ∀ n, Measurable (f n)) (hanti : Antitone f)
    (hupper : ∀ n x, f n x ≤ C)
    (hlower : ∀ n, H ≤ ∫ x, f n x ∂(ν : Measure X)) :
    ∀ᵐ x ∂(ν : Measure X), ∃ L : ℝ, ∀ n, L ≤ f n x := by
  let g : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (C - f n x)
  have hgmeas : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.sub (hmeas n))
  have hgmono : Monotone g := by
    intro n m hnm x
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti hnm x) C)
  have hgbound : ∀ n, ∫⁻ x, g n x ∂(ν : Measure X) ≤ ENNReal.ofReal (C - H) := by
    intro n
    have heq : ENNReal.ofReal (∫ x, C - f n x ∂(ν : Measure X)) =
        ∫⁻ x, g n x ∂(ν : Measure X) :=
      ofReal_integral_eq_lintegral_ofReal ((integrable_const C).sub (hf n))
        (Eventually.of_forall (fun x => sub_nonneg.mpr (hupper n x)))
    rw [← heq]
    apply ENNReal.ofReal_le_ofReal
    simpa [integral_sub (integrable_const C) (hf n)] using sub_le_sub_left (hlower n) C
  have hint : ∫⁻ x, ⨆ n, g n x ∂(ν : Measure X) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_iSup hgmeas hgmono]
    exact iSup_le hgbound
  filter_upwards [ae_lt_top (Measurable.iSup hgmeas) hint] with x hx
  refine ⟨C - (⨆ n, g n x).toReal, fun n => ?_⟩
  have hb : C - f n x ≤ (⨆ n, g n x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (le_iSup (fun n => g n x) n)
  linarith

end Submission.Obl.iharm_propagation_joint_limit
