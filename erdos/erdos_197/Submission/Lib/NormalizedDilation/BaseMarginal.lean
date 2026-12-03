-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation.Cumulative

open Filter Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

noncomputable def realWeight (t x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (x - x/t) / t)

theorem measurable_realWeight (t : ℝ) : Measurable (realWeight t) := by
  unfold realWeight
  fun_prop

/-- The exponential change of density is the Jacobian for dilation of the real coordinate. -/
theorem rescale_expMeasure {t : ℝ} (ht : 0 < t) :
    ((expMeasure 1).withDensity (realWeight t)).map (fun x ↦ x / t) = expMeasure 1 := by
  let f (x : ℝ) := x / t
  have hf : Measurable f := measurable_id.div_const t
  have hpdf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have hdensity : exponentialPDF 1 * realWeight t =
      ENNReal.ofReal t⁻¹ • (exponentialPDF 1 ∘ f) := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, comp_apply]
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg (div_nonneg hx ht.le)]
      unfold realWeight
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
      simp only [one_mul, mul_div_assoc', ← Real.exp_add]
      congr 1
      ring_nf
    · have hfneg : f x < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hx) ht
      rw [exponentialPDF_of_neg (lt_of_not_ge hx), exponentialPDF_of_neg hfneg, zero_mul, mul_zero]
  have hmap : volume.map f = ENNReal.ofReal t • volume := by
    change volume.map (fun x : ℝ ↦ x/t) = _
    simpa only [div_eq_mul_inv, inv_inv, abs_of_pos ht] using Real.map_volume_mul_right (inv_ne_zero ht.ne')
  change ((volume.withDensity (exponentialPDF 1)).withDensity (realWeight t)).map f = _
  rw [← withDensity_mul _ hpdf (measurable_realWeight t), hdensity, withDensity_smul _ (hpdf.comp hf),
    Measure.map_smul _ hf.aemeasurable, ← withDensity_map_eq volume hf hpdf, hmap,
    withDensity_smul_measure, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
    inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_smul]
  rfl

theorem base_rescale {μ : Measure Entry} {h : Measure Phase} [SFinite h]
    (hbase : μ.map Prod.fst = (expMeasure 1).prod h) {t : ℝ} (ht : 0 < t) :
    (rescale t μ).map Prod.fst = (expMeasure 1).prod h := by
  let f := fun x : ℝ ↦ x/t
  have hf : Measurable f := measurable_id.div_const t
  let μ' := μ.withDensity (densityChange t)
  have hb : μ'.map Prod.fst = ((expMeasure 1).withDensity (realWeight t)).prod h := by
    rw [prod_withDensity_left (measurable_realWeight _), ← hbase]
    exact (withDensity_map_eq μ measurable_fst ((measurable_realWeight t).comp measurable_fst)).symm
  calc
    _ = (μ'.map (rankChange t μ')).map Prod.fst := rfl
    _ = (μ'.map Prod.fst).map (Prod.map f id) := by
      rw [Measure.map_map measurable_fst (measurable_rankChange _ _),
        Measure.map_map (hf.prodMap measurable_id) measurable_fst]
      rfl
    _ = _ := by rw [hb, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, rescale_expMeasure ht]

theorem probability_reweighted {μ : Measure Entry} {h : Measure Phase} [IsProbabilityMeasure h]
    (hbase : μ.map Prod.fst = (expMeasure 1).prod h) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (μ.withDensity (densityChange t)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hb := congrArg (fun m : Measure (ℝ × Phase) ↦ m univ) (base_rescale hbase ht)
  change ((Measure.map (rankChange t _) _).map Prod.fst) univ = _ at hb
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.map_apply (measurable_rankChange _ _) MeasurableSet.univ, preimage_univ,
    measure_univ (μ := (expMeasure 1).prod h)] at hb
  exact ⟨hb⟩

theorem probability_rescale {μ : Measure Entry} {h : Measure Phase} [IsProbabilityMeasure h]
    (hbase : μ.map Prod.fst = (expMeasure 1).prod h) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (rescale t μ) := by
  have := probability_reweighted hbase ht
  constructor
  change Measure.map (rankChange t _) _ univ = 1
  rw [Measure.map_apply (measurable_rankChange _ _) MeasurableSet.univ, preimage_univ, measure_univ]

end Submission.Lib.NormalizedDilation
