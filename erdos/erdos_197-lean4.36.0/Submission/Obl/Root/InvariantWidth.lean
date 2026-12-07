import Mathlib

open MeasureTheory Filter

namespace Submission.Obl.Root

/-- A nonnegative width cannot double under a map preserving a finite measure unless it vanishes. -/
theorem ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul
    {State : Type*} [MeasurableSpace State] (law : Measure State) [IsFiniteMeasure law]
    {dilation : State → State} (hdilation : MeasurePreserving dilation law law)
    {width : State → ℝ} (hwidth : Measurable width) (hpositive : ∀ᵐ s ∂law, 0 ≤ width s)
    (hdouble : ∀ᵐ s ∂law, width (dilation s) = 2 * width s) : width =ᵐ[law] 0 := by
  let f := Real.arctan ∘ width
  have hm : Measurable f := Real.continuous_arctan.measurable.comp hwidth
  have hint : Integrable f law := by
    refine (memLp_one_iff_integrable).mp (MemLp.of_bound hm.aestronglyMeasurable (Real.pi / 2) ?_)
    exact Eventually.of_forall fun s => abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hle : f ≤ᵐ[law] f ∘ dilation := by
    filter_upwards [hpositive, hdouble] with s hs hd
    apply Real.arctan_mono
    change width s ≤ width (dilation s)
    linarith
  have heq : f =ᵐ[law] f ∘ dilation := by
    apply (integral_eq_iff_of_ae_le hint (hdilation.integrable_comp_of_integrable hint) hle).mp
    calc
      ∫ s, f s ∂law = ∫ s, f s ∂law.map dilation := by rw [hdilation.map_eq]
      _ = _ := integral_map hdilation.measurable.aemeasurable hm.aestronglyMeasurable
  filter_upwards [heq, hdouble] with s he hd
  have hw : width s = width (dilation s) := Real.arctan_injective he
  change width s = 0
  linarith

/-- The law of a strictly positive real random variable changes under doubling. -/
theorem not_map_two_mul_eq_of_ae_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpositive : ∀ᵐ value ∂μ, 0 < value) : Measure.map (fun value => 2 * value) μ ≠ μ := by
  intro h
  have hp : MeasurePreserving (fun value : ℝ => 2 * value) μ μ := ⟨by fun_prop, h⟩
  have hz := ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul μ hp measurable_id
    (hpositive.mono fun _ h => h.le) (Eventually.of_forall fun _ => rfl)
  obtain ⟨x, hx, he⟩ := (hpositive.and hz).exists
  exact hx.ne' he

end Submission.Obl.Root
