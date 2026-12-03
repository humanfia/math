import Mathlib

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open MeasureTheory Set Filter
open scoped Topology

/-- The plane region between two graphs `lo < x.1 < hi` over a set of times `I`. -/
def slab (I : Set ℝ) (lo hi : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | x.2 ∈ I ∧ lo x.2 < x.1 ∧ x.1 < hi x.2}

theorem measurableSet_slab {I : Set ℝ} {lo hi : ℝ → ℝ} (hI : MeasurableSet I)
    (hlo : Measurable lo) (hhi : Measurable hi) : MeasurableSet (slab I lo hi) := by
  have h1 : MeasurableSet {x : ℝ × ℝ | x.2 ∈ I} := measurable_snd hI
  have h2 : MeasurableSet {x : ℝ × ℝ | lo x.2 < x.1} :=
    measurableSet_lt (hlo.comp measurable_snd) measurable_fst
  have h3 : MeasurableSet {x : ℝ × ℝ | x.1 < hi x.2} :=
    measurableSet_lt measurable_fst (hhi.comp measurable_snd)
  exact h1.inter (h2.inter h3)

private theorem slab_slice_indicator (I : Set ℝ) (lo hi : ℝ → ℝ) (F : ℝ × ℝ → ℝ) :
    (fun t => ∫ y, (slab I lo hi).indicator F (y, t)) =
      I.indicator (fun t => ∫ y in Ioo (lo t) (hi t), F (y, t)) := by
  classical
  funext t
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext y
    simp only [slab, indicator_apply, mem_ofPred_eq, mem_Ioo, ht, true_and]
  · rw [indicator_of_notMem ht]
    have : (fun y => (slab I lo hi).indicator F (y, t)) = fun _ => 0 := by
      funext y
      apply indicator_of_notMem
      intro hy
      exact ht hy.1
    rw [this, integral_zero]

/-- Fubini on a slab: integrate first along the horizontal slices. -/
theorem integral_slab {I : Set ℝ} {lo hi : ℝ → ℝ} (hI : MeasurableSet I)
    (hlo : Measurable lo) (hhi : Measurable hi) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (slab I lo hi)) :
    (∫ x in slab I lo hi, F x) = ∫ t in I, ∫ y in Ioo (lo t) (hi t), F (y, t) := by
  have hR := measurableSet_slab hI hlo hhi
  have hInt : Integrable ((slab I lo hi).indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hR).mpr hF
  rw [← integral_indicator hR, Measure.volume_eq_prod, integral_prod_symm _ hInt,
    slab_slice_indicator, integral_indicator hI]

/-- The slices of an integrable function on a slab are integrable for almost every time,
and the slice integrals are integrable in time. -/
theorem integrableOn_slab_slices {I : Set ℝ} {lo hi : ℝ → ℝ} (hI : MeasurableSet I)
    (hlo : Measurable lo) (hhi : Measurable hi) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (slab I lo hi)) :
    IntegrableOn (fun t => ∫ y in Ioo (lo t) (hi t), F (y, t)) I := by
  have hR := measurableSet_slab hI hlo hhi
  have hInt : Integrable ((slab I lo hi).indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hR).mpr hF
  have hout := hInt.integral_prod_right
  rw [slab_slice_indicator] at hout
  exact (integrable_indicator_iff hI).mp hout

/-- The area of a slab of finite area. -/
theorem volume_real_slab {I : Set ℝ} {lo hi : ℝ → ℝ} (hI : MeasurableSet I)
    (hlo : Measurable lo) (hhi : Measurable hi) (hfin : volume (slab I lo hi) < ⊤)
    (hle : ∀ t ∈ I, lo t ≤ hi t) :
    volume.real (slab I lo hi) = ∫ t in I, (hi t - lo t) := by
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1:ℝ)) (slab I lo hi) :=
    integrableOn_const hfin.ne
  have := integral_slab hI hlo hhi h1
  rw [setIntegral_const, smul_eq_mul, mul_one] at this
  rw [this]
  apply setIntegral_congr_fun hI
  intro t ht
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (hle t ht)]

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
