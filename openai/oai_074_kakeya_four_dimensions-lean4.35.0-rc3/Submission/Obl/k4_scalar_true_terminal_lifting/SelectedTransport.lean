/- Adapted from this LOT tree, o131, session x0435, commit
   499b59e9f608a4903a16e12b411068af56e1de91,
   Submission/Obl/k4_scalar_chart_normalization/ChartTransport.lean and
   Submission/Obl/k4_scalar_chart_normalization/LiftingNumerics.lean.
   Only the general normalized-measure lemmas are retained. -/
import Mathlib

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem normalized_weight_cancellation {w dt Z : ℝ} {m X : ENNReal}
    (hw : 0 ≤ w) (hdt : 0 < dt) (hZ : 0 < Z) (hm : m ≠ 0) (hmtop : m ≠ ⊤) :
    ENNReal.ofReal (w * dt * m.toReal / Z) * ((ENNReal.ofReal dt * m)⁻¹ * X) =
      ENNReal.ofReal (w / Z) * X := by
  have hdt0 : ENNReal.ofReal dt ≠ 0 := (ENNReal.ofReal_pos.mpr hdt).ne'
  have hdtm0 : ENNReal.ofReal dt * m ≠ 0 := mul_ne_zero hdt0 hm
  have hdtmtop : ENNReal.ofReal dt * m ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmtop
  have hw' : ENNReal.ofReal (w * dt * m.toReal / Z) =
      ENNReal.ofReal (w / Z) * (ENNReal.ofReal dt * m) := by
    have heq : w * dt * m.toReal / Z = (w / Z) * (dt * m.toReal) := by ring
    rw [heq, ENNReal.ofReal_mul (div_nonneg hw hZ.le), ENNReal.ofReal_mul hdt.le,
      ENNReal.ofReal_toReal hmtop]
  rw [hw', mul_assoc, ← mul_assoc (ENNReal.ofReal dt * m),
    ENNReal.mul_inv_cancel hdtm0 hdtmtop, one_mul]

theorem undo_normalized_pushforward {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (C : Set X)
    (F : X → Y) (hF : Measurable F) (D : Set Y) (hD : MeasurableSet D)
    {budget : ENNReal} (hb : budget ≠ 0) (hbtop : budget ≠ ⊤) :
    budget * ((budget⁻¹ • (μ.restrict C).map F) D) = μ (C ∩ F ⁻¹' D) := by
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hF hD,
    Measure.restrict_apply (hF hD), ← mul_assoc, ENNReal.mul_inv_cancel hb hbtop,
    one_mul, inter_comm]

theorem normalized_pushforward_null_iff {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (C : Set X)
    (F : X → Y) (hF : Measurable F) (D : Set Y) (hD : MeasurableSet D)
    {budget : ENNReal} (hbtop : budget ≠ ⊤) :
    ((budget⁻¹ • (μ.restrict C).map F) D) = 0 ↔ μ (C ∩ F ⁻¹' D) = 0 := by
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hF hD,
    Measure.restrict_apply (hF hD), mul_eq_zero, ENNReal.inv_eq_zero]
  simp only [hbtop, false_or, inter_comm]

theorem weighted_normalized_pushforward {X Y ι Γ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    (μ : Γ → Measure X) (γ : ι → Γ) (C : ι → Set X)
    (F : ι → X → Y) (hF : ∀ i, Measurable (F i))
    (D : ι → Set Y) (hD : ∀ i, MeasurableSet (D i))
    (w : Γ → ℝ) (hw : ∀ g, 0 ≤ w g) (m : ι → ENNReal)
    (hm : ∀ i, m i ≠ 0) (hmtop : ∀ i, m i ≠ ⊤)
    {dt Z : ℝ} (hdt : 0 < dt) (hZ : 0 < Z) :
    (∑ i, ENNReal.ofReal (w (γ i) * dt * (m i).toReal / Z) *
      (((ENNReal.ofReal dt * m i)⁻¹ • ((μ (γ i)).restrict (C i)).map (F i)) (D i))) =
      ENNReal.ofReal Z⁻¹ * ∑ i, ENNReal.ofReal (w (γ i)) *
        μ (γ i) (C i ∩ (F i ⁻¹' D i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hF i) (hD i),
    Measure.restrict_apply (hF i (hD i)),
    normalized_weight_cancellation (hw _) hdt hZ (hm i) (hmtop i)]
  rw [Set.inter_comm, div_eq_mul_inv, ENNReal.ofReal_mul (hw _)]
  ring

end Submission.Obl.k4_scalar_true_terminal_lifting
