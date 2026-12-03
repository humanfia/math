import Mathlib

/-!
# Change of variables for Lipschitz homeomorphisms

Rademacher differentiation on a conull set and preservation of null sets give a
global Jacobian formula without continuous differentiability of the map.
-/

open MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Submission.Obl.Root.LipschitzChangeVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A Lipschitz map preserves Haar-null sets in finite dimension. -/
lemma image_null_of_lipschitz {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} (hs : μ s = 0) :
    μ (F '' s) = 0 := by
  let H : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E)
  have hH : H s = 0 := (Measure.absolutelyContinuous_isAddHaarMeasure H μ) hs
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ H
  have h := hF.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ Module.finrank ℝ E) s
  change H (F '' s) ≤ (K : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * H s at h
  rw [hH, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

/-- A law whose image under a Lipschitz map is absolutely continuous must itself
be absolutely continuous, because Lipschitz maps preserve null sets. -/
lemma absolutelyContinuous_of_lipschitz_map {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) {η μ v : Measure E} [v.IsAddHaarMeasure]
    (hmap : Measure.map F η = μ) (hμ : μ ≪ v) : η ≪ v := by
  intro s hs
  let t := toMeasurable v (F '' s)
  have ht : MeasurableSet t := measurableSet_toMeasurable v _
  have hvol : v t = 0 := by
    rw [show t = toMeasurable v (F '' s) from rfl, measure_toMeasurable]
    exact image_null_of_lipschitz hF v hs
  have hpre : η (F ⁻¹' t) = 0 := by
    have hh := hμ hvol
    rwa [← hmap, Measure.map_apply hF.continuous.measurable ht] at hh
  apply measure_mono_null _ hpre
  intro x hx
  exact subset_toMeasurable v (F '' s) (mem_image_of_mem F hx)

/-- A Lipschitz map transporting to an absolutely continuous law has an
invertible derivative almost everywhere for its source law. -/
theorem ae_differentiable_det_ne_zero_of_lipschitz_map {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) {η μ v : Measure E} [v.IsAddHaarMeasure]
    (hmap : Measure.map F η = μ) (hμ : μ ≪ v) :
    ∀ᵐ x ∂η, DifferentiableAt ℝ F x ∧ (fderiv ℝ F x).det ≠ 0 := by
  have hη := absolutelyContinuous_of_lipschitz_map hF hmap hμ
  have hd : ∀ᵐ x ∂η, DifferentiableAt ℝ F x := hη.ae_le hF.ae_differentiableAt
  let C : Set E := {x | DifferentiableAt ℝ F x ∧ (fderiv ℝ F x).det = 0}
  have hC : v (F '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero v
      (f' := fun x => fderiv ℝ F x)
    · intro x hx
      exact hx.1.hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact hx.2
  let t := toMeasurable v (F '' C)
  have ht : MeasurableSet t := measurableSet_toMeasurable v _
  have hvt : v t = 0 := by
    rw [show t = toMeasurable v (F '' C) from rfl, measure_toMeasurable]
    exact hC
  have hηt : η (F ⁻¹' t) = 0 := by
    have hh := hμ hvt
    rwa [← hmap, Measure.map_apply hF.continuous.measurable ht] at hh
  have hsub : C ⊆ F ⁻¹' t := by
    intro x hx
    exact subset_toMeasurable v (F '' C) (mem_image_of_mem F hx)
  have hzero : η C = 0 := measure_mono_null hsub hηt
  have hnot : ∀ᵐ x ∂η, x ∉ C := by
    rw [ae_iff]
    convert hzero using 1
    congr 1
    ext x
    simp only [mem_setOf_eq, not_not]
  filter_upwards [hd,hnot] with x hx hnx
  exact ⟨hx, fun hz => hnx ⟨hx,hz⟩⟩

/-- The Jacobian measure of a Lipschitz homeomorphism pushes forward to Haar
measure, with the derivative defined almost everywhere by Rademacher. -/
theorem map_jacobian_withDensity (F : E ≃ₜ E) {K : ℝ≥0} (hF : LipschitzWith K F)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    Measure.map F (μ.withDensity (fun x => ENNReal.ofReal |(fderiv ℝ F x).det|)) = μ := by
  let s : Set E := {x | DifferentiableAt ℝ F x}
  have hs : MeasurableSet s := measurableSet_of_differentiableAt ℝ F
  have hsae : ∀ᵐ x ∂μ, x ∈ s := hF.ae_differentiableAt
  have himage : ∀ᵐ x ∂μ, x ∈ F '' s := by
    change μ (F '' s)ᶜ = 0
    rw [← F.image_compl]
    exact image_null_of_lipschitz hF μ hsae
  have h := map_withDensity_abs_det_fderiv_eq_addHaar μ hs.nullMeasurableSet
    (fun x hx => (show DifferentiableAt ℝ F x from hx).hasFDerivAt.hasFDerivWithinAt)
    F.injective.injOn
  rwa [Measure.restrict_eq_self_of_ae_mem hsae, Measure.restrict_eq_self_of_ae_mem himage] at h

end Submission.Obl.Root.LipschitzChangeVariables
