import Submission.Obl.br3_essential_gradient_offset_trace.Geometry
import Submission.Obl.br3_essential_gradient_offset_trace.Translation
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

open Submission.Lib.BR3CharacteristicTools

local instance planeVolumeRightInvariantFullOffset :
    Measure.IsAddRightInvariant (volume : Measure (ℝ × ℝ)) := by
  change Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

/-- Plane translation turns a fixed-coordinate trace into a trace for all
good interior cone offsets, with the same measurable field. -/
theorem full_offset_trace_of_fixed_coordinate_trace {n : ℕ}
    (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {K : ℝ≥0} (f : (Fin (n + 1) → ℝ) → ℝ) (hf : LipschitzWith K f)
    (α : Fin (n + 1)) {G : Set (Fin (n + 1) → ℝ)}
    (hGi : ∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G)
    (A : (ℝ × ℝ) → ℝ) (hAm : Measurable A) {d : ℝ}
    (hAb : ∀ q, 0 ≤ A q ∧ A q ≤ d)
    (htrace : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ planeStrip →
      ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
        ∀ η ∈ G, η ∈ interior (depthCone c E) → ‖η‖ < r → η α = 0 →
          (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A q|) ≤ M * ‖η‖) :
    ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ planeStrip →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ η ∈ G, η ∈ interior (depthCone c E) → ‖η‖ < δ →
          (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A q|) ≤ ε := by
  intro Q hQ hQW ε hε
  obtain ⟨σ, hσ, hcollar⟩ := hQ.exists_cthickening_subset_open isOpen_planeStrip hQW
  let Q' : Set (ℝ × ℝ) := cthickening σ Q
  have hQ' : IsCompact Q' := hQ.cthickening
  obtain ⟨r, hr, M, hM, hfixed⟩ := htrace Q' hQ' hcollar
  have hrem : Tendsto (removeCoordinate c α) (𝓝 0) (𝓝 0) := by
    simpa only [removeCoordinate_zero] using (continuous_removeCoordinate c α).tendsto 0
  have hremnorm : Tendsto (fun η => ‖removeCoordinate c α η‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa using hrem.norm
  have hshift : Tendsto (coordinateShift α) (𝓝 0) (𝓝 0) := by
    simpa only [coordinateShift_zero] using (continuous_coordinateShift α).tendsto 0
  have hshiftnorm : Tendsto (fun η => ‖coordinateShift α η‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa using hshift.norm
  have hrate : Tendsto (fun η => M * ‖removeCoordinate c α η‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul hremnorm (a := M)
  have hAb' (q : ℝ × ℝ) : |A q| ≤ d := by
    rw [abs_of_nonneg (hAb q).1]
    exact (hAb q).2
  have htranslate : Tendsto (fun η => ∫ q in Q, |A (q + coordinateShift α η) - A q|)
      (𝓝 0) (𝓝 (0 : ℝ)) :=
    (tendsto_setIntegral_abs_translate hAm hAb' hQ).comp hshift
  have hsmall : ∀ᶠ η in 𝓝 (0 : Fin (n + 1) → ℝ),
      ‖removeCoordinate c α η‖ < r ∧ ‖coordinateShift α η‖ < σ ∧
        M * ‖removeCoordinate c α η‖ < ε / 2 ∧
        (∫ q in Q, |A (q + coordinateShift α η) - A q|) < ε / 2 :=
    (hremnorm.eventually (gt_mem_nhds hr)).and
      ((hshiftnorm.eventually (gt_mem_nhds hσ)).and
        ((hrate.eventually (gt_mem_nhds (half_pos hε))).and
          (htranslate.eventually (gt_mem_nhds (half_pos hε)))))
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨δ, hδ, ?_⟩
  intro η hηG hηC hηnorm
  obtain ⟨hremr, hshiftσ, hrateε, htranslateε⟩ := hδsmall (by simpa using hηnorm)
  let ζ := removeCoordinate c α η
  let τ := coordinateShift α η
  have hζG : ζ ∈ G := removeCoordinate_mem_of_invariant c α hGi hηG
  have hζC : ζ ∈ interior (depthCone c E) :=
    (removeCoordinate_mem_interior_iff c E α η).mpr hηC
  have hbound := hfixed ζ hζG hζC hremr (removeCoordinate_apply c α η)
  have hder (z : Fin (n + 1) → ℝ) :
      |fderiv ℝ f z (Pi.single α 1)| ≤ (K : ℝ) := by
    simpa only [Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using
      (ContinuousLinearMap.le_opNorm (fderiv ℝ f z) (Pi.single α 1)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hint {T : Set (ℝ × ℝ)} (hT : IsCompact T)
      (ξ : Fin (n + 1) → ℝ) (a : ℝ × ℝ) :
      IntegrableOn (fun q => |fderiv ℝ f (planeMap c (q + a) + ξ) (Pi.single α 1) -
        A (q + a)|) T := by
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by simpa using hT.measure_lt_top⟩
    have hm : Measurable (fun q => fderiv ℝ f (planeMap c (q + a) + ξ) (Pi.single α 1)) :=
      (measurable_fderiv_apply_const ℝ f (Pi.single α 1)).comp
        (((planeMap c).continuous.comp (continuous_id.add continuous_const)).measurable.add
          measurable_const)
    apply (integrable_const ((K : ℝ) + d)).mono'
      (hm.sub (hAm.comp (measurable_id.add_const a))).abs.aestronglyMeasurable
    exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hder _) (hAb' _))
  have hAint (a : ℝ × ℝ) : IntegrableOn (fun q => A (q + a)) Q := by
    haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ.measure_lt_top⟩
    apply (integrable_const d).mono'
      (hAm.comp (measurable_id.add_const a)).aestronglyMeasurable
    exact Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hAb' (q + a)
  have hAerror : IntegrableOn (fun q => |A (q + τ) - A q|) Q := by
    simpa only [IntegrableOn, Pi.sub_apply, add_zero] using ((hAint τ).sub (hAint 0)).abs
  let H : (ℝ × ℝ) → ℝ :=
    fun q => |fderiv ℝ f (planeMap c q + ζ) (Pi.single α 1) - A q|
  have hHQ' : IntegrableOn H Q' := by simpa only [add_zero] using hint hQ' ζ 0
  have himage : (fun q : ℝ × ℝ => q + τ) '' Q ⊆ Q' := by
    rintro _ ⟨q, hq, rfl⟩
    apply thickening_subset_cthickening σ Q
    apply mem_thickening_iff.mpr
    exact ⟨q, hq, by simpa [dist_eq_norm] using hshiftσ⟩
  have hshiftbound : (∫ q in Q, H (q + τ)) ≤ M * ‖ζ‖ := by
    calc
      _ = ∫ q in (fun q : ℝ × ℝ => q + τ) '' Q, H q :=
        ((measurePreserving_add_right volume τ).setIntegral_image_emb
          (Homeomorph.addRight τ).measurableEmbedding H Q).symm
      _ ≤ ∫ q in Q', H q := setIntegral_mono_set hHQ'
        (Eventually.of_forall fun q => abs_nonneg _) himage.eventuallySubset
      _ ≤ M * ‖ζ‖ := hbound
  calc
    (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A q|) ≤
        ∫ q in Q, (H (q + τ) + |A (q + τ) - A q|) := by
      apply integral_mono (by simpa only [IntegrableOn, add_zero] using hint hQ η 0)
        ((hint hQ ζ τ).add hAerror)
      intro q
      change |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A q| ≤
        H (q + τ) + |A (q + τ) - A q|
      dsimp only [H]
      rw [show planeMap c (q + τ) + ζ = planeMap c q + η from
        planeMap_add_removeCoordinate c α q η]
      exact abs_sub_le _ _ _
    _ = (∫ q in Q, H (q + τ)) + ∫ q in Q, |A (q + τ) - A q| :=
      integral_add (hint hQ ζ τ) hAerror
    _ ≤ M * ‖ζ‖ + ∫ q in Q, |A (q + τ) - A q| := add_le_add hshiftbound le_rfl
    _ ≤ ε := by linarith

end Submission.Obl.br3_essential_gradient_offset_trace
