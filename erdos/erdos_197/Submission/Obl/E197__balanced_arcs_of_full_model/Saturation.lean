import Submission.Lib.ResidueArcs
import Submission.Lib.PhaseFibreGeometry

namespace Submission.Obl.E197__balanced_arcs_of_full_model

open MeasureTheory Set Filter Submission.Lib.RankedDilation Submission.Lib.ResidueArcs
open Submission.Lib.PhaseFibreGeometry
open scoped ENNReal

noncomputable section

abbrev circleArc (t : ℝ) : Set Torus := ((↑) : ℝ → Torus) '' Ioo t (t + 1/2)

private theorem mem_arc_add (t cut : ℝ) (z : Torus) :
    (t : Torus) + z ∈ circleArc (t + cut) ↔ z ∈ circleArc cut := by
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨y-t, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [AddCircle.coe_sub, he]
    abel
  · rintro ⟨y, hy, rfl⟩
    exact ⟨t+y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, AddCircle.coe_add _ _ _⟩

/-- The projected rank law tests constancy on the positive colour support and
evaluates the colour mass on the whole fibre. -/
theorem noncommon_and_mass {K : AddSubgroup Phase} (a : Phase) (H : Measure K) (ν : Measure Phase)
    (hcoset : MeasurePreserving (fun k : K ↦ a + (k : Phase)) H ν)
    (w R : Phase → ℝ) (hw : Measurable w) (hR : Measurable R) (V : Measure ℝ)
    [IsProbabilityMeasure V]
    (hv : ¬ ∃ r : ℝ, ∀ᵐ v ∂V, v = r)
    (hlaw : (1/2 : ℝ≥0∞) • V = (ν.withDensity (fun z ↦ ENNReal.ofReal (w z))).map R) :
    (¬ ∃ r : ℝ, ∀ᵐ k : K ∂H.restrict {k : K | 0 < w (a+k)}, R (a+k) = r) ∧
    (∫⁻ k : K, ENNReal.ofReal (w (a+k)) ∂H) = 1/2 := by
  let L (k : K) := a + (k : Phase)
  have hm := hcoset.measurable
  have hs : MeasurableSet {k : K | 0 < w (L k)} := measurableSet_lt measurable_const (hw.comp hm)
  constructor
  · rintro ⟨r,hr⟩
    apply hv
    refine ⟨r, ?_⟩
    apply (Measure.ae_ennreal_smul_measure_iff (by norm_num : (1/2 : ℝ≥0∞) ≠ 0)).mp
    rw [hlaw]
    apply (ae_map_iff hR.aemeasurable (measurableSet_singleton r)).mpr
    apply (ae_withDensity_iff hw.ennreal_ofReal).mpr
    rw [← hcoset.map_eq]
    apply (ae_map_iff hm.aemeasurable
      ((hw.ennreal_ofReal (measurableSet_singleton 0)).compl.imp (hR (measurableSet_singleton r)))).mpr
    filter_upwards [(ae_restrict_iff' hs).mp hr] with k hk hpos
    exact hk (ENNReal.ofReal_ne_zero_iff.mp hpos)
  · have h := congrArg (fun μ : Measure ℝ ↦ μ univ) hlaw
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Measure.map_apply hR MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [h, ← hcoset.map_eq, lintegral_map hw.ennreal_ofReal hm]

/-- At equality in the support bound, the weight is its support indicator. A character
cutting out that support on the kernel gives a uniformly distributed ambient character
after translating back to the residue fibre. -/
theorem halfArc_of_support_bound {K : AddSubgroup Phase} (hK : IsClosed (K : Set Phase))
    (a : Phase) (H : Measure K) [H.IsAddHaarMeasure] [IsProbabilityMeasure H] (ν : Measure Phase)
    (hcoset : MeasurePreserving (fun k : K ↦ a + (k : Phase)) H ν)
    (w : Phase → ℝ) (hw : Measurable w) (hwpos : ∀ z, 0 ≤ w z)
    (hwle : ∀ᵐ z ∂ν, w z ≤ 1) (hmass : (∫⁻ k : K, ENNReal.ofReal (w (a+k)) ∂H) = 1/2)
    (hbound : H {k : K | 0 < w (a+k)} ≤ 1/2)
    (hequality : H {k : K | 0 < w (a+k)} = 1/2 →
      ∃ (χ : K →+ Torus) (cut : ℝ), Continuous χ ∧ Function.Surjective χ ∧
        ∀ᵐ k : K ∂H, (0 < w (a+k) ↔ χ k ∈ circleArc cut)) :
    IsHalfArc ν w := by
  classical
  let L (k : K) := a + (k : Phase)
  let S := {k : K | 0 < w (L k)}
  let f (k : K) := ENNReal.ofReal (w (L k))
  let g := S.indicator (fun _ : K ↦ (1 : ℝ≥0∞))
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hw.comp hcoset.measurable)
  have hg : Measurable g := measurable_const.indicator hS
  have hgint : ∫⁻ k, g k ∂H = H S := by simp [g, lintegral_indicator hS]
  have hle : f ≤ᵐ[H] g := by
    filter_upwards [hcoset.quasiMeasurePreserving.ae hwle] with k hk
    by_cases h : k ∈ S
    · simpa [f, g, indicator_of_mem h] using (ENNReal.ofReal_le_ofReal hk)
    · simpa [f, g, indicator_of_notMem h] using
        (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h) : ENNReal.ofReal (w (L k)) = 0)
  have hsat : H S = 1/2 := hbound.antisymm (by
    rw [← hgint, ← hmass]
    exact lintegral_mono_ae hle)
  have hfg : f =ᵐ[H] g := ae_eq_of_ae_le_of_lintegral_le hle
    (by change (∫⁻ k : K, ENNReal.ofReal (w (a+k)) ∂H) ≠ ∞; rw [hmass]; norm_num)
    hg.aemeasurable (by rw [hgint, hsat]; exact hmass.symm.le)
  obtain ⟨χ,cut,hχ,honto,htile⟩ := hequality hsat
  obtain ⟨γ,hγ⟩ := exists_character_extension K hK χ hχ
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (characterValue γ a)
  have hangle (k : K) : characterValue γ (L k) = (t : Torus) + χ k :=
    (Submission.Lib.PhaseFlows.characterValue_add_phase γ _ _).trans (congrArg₂ (·+·) ht.symm (hγ k))
  have hγm : Measurable (characterValue γ) := (continuous_evalChar γ).measurable
  let : (H.map χ).IsAddHaarMeasure := Measure.isAddHaarMeasure_map_of_isFiniteMeasure H χ hχ honto
  let : IsProbabilityMeasure (volume : Measure Torus) := ⟨by simp [AddCircle.measure_univ]⟩
  have hunif : H.map χ = volume := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  refine ⟨γ, t+cut, ?_, ?_⟩
  · rw [← hcoset.map_eq, Measure.map_map hγm hcoset.measurable]
    change H.map (characterValue γ ∘ L) = _
    rw [show characterValue γ ∘ L = (fun y ↦ (t : Torus)+y) ∘ χ from funext hangle,
      ← Measure.map_map (measurable_const_add _) hχ.measurable, hunif,
      (measurePreserving_add_left volume (t : Torus)).map_eq]
  · let A := circleArc (t+cut)
    have hA : MeasurableSet A := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
    change ∀ᵐ z ∂ν, w z = A.indicator (fun _ ↦ (1 : ℝ)) (characterValue γ z)
    rw [← hcoset.map_eq]
    apply (ae_map_iff hcoset.measurable.aemeasurable
      (measurableSet_eq_fun hw ((measurable_const.indicator hA).comp hγm))).mpr
    filter_upwards [hfg, htile] with k hk ht
    change w (L k) = A.indicator _ (characterValue γ (L k))
    have hc : characterValue γ (L k) ∈ A ↔ k ∈ S := by
      rw [hangle]
      exact (mem_arc_add t cut (χ k)).trans ht.symm
    by_cases h : k ∈ S
    · rw [indicator_of_mem (hc.mpr h)]
      have he := congrArg ENNReal.toReal hk
      simpa [f, g, indicator_of_mem h, ENNReal.toReal_ofReal (hwpos _)] using he
    · rw [indicator_of_notMem (mt hc.mp h)]
      exact le_antisymm (le_of_not_gt h) (hwpos _)

end
end Submission.Obl.E197__balanced_arcs_of_full_model
