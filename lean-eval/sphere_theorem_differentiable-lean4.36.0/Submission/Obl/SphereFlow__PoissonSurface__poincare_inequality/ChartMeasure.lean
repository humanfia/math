import Mathlib

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure X} {ν : Measure E}

/-- Change of variables through a chart with a positive continuous density. -/
lemma chart_setIntegral (φ : OpenPartialHomeomorph X E) {ρ : E → ℝ}
    (hρ : ContinuousOn ρ φ.target) (hρpos : ∀ y ∈ φ.target, 0 < ρ y)
    (hmap : (μ.restrict φ.source).map φ =
      (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {V : Set E} (hV : IsOpen V) (hVT : V ⊆ φ.target)
    {F : X → ℝ} (hF : ContinuousOn F φ.source) :
    (∫ x in φ.source ∩ φ ⁻¹' V, F x ∂μ) = ∫ y in V, ρ y * F (φ.symm y) ∂ν := by
  have hφ : AEMeasurable φ (μ.restrict φ.source) :=
    φ.continuousOn.aemeasurable φ.open_source.measurableSet
  have hFc : ContinuousOn (fun y => F (φ.symm y)) φ.target :=
    hF.comp φ.continuousOn_symm (fun y hy => φ.map_target hy)
  have hFm : AEStronglyMeasurable (fun y => F (φ.symm y)) ((μ.restrict φ.source).map φ) := by
    rw [hmap]
    exact (hFc.aestronglyMeasurable φ.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hchange := setIntegral_map hV.measurableSet hFm hφ
  rw [restrict_restrict' φ.open_source.measurableSet, inter_comm] at hchange
  have hleft : (∫ x in φ.source ∩ φ ⁻¹' V, F (φ.symm (φ x)) ∂μ) =
      ∫ x in φ.source ∩ φ ⁻¹' V, F x ∂μ := by
    apply setIntegral_congr_fun (φ.isOpen_inter_preimage hV).measurableSet
    intro x hx
    dsimp only
    rw [φ.left_inv hx.1]
  rw [hleft, hmap, restrict_withDensity hV.measurableSet, restrict_restrict_of_subset hVT] at hchange
  have hρm : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (ν.restrict V) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hρ.mono hVT)).aemeasurable hV.measurableSet
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρm
    (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)] at hchange
  rw [← hchange]
  apply setIntegral_congr_fun hV.measurableSet
  intro y hy
  dsimp only
  rw [ENNReal.toReal_ofReal (hρpos y (hVT hy)).le, smul_eq_mul]

/-- A positive chart density detects every nonempty open neighborhood meeting the source. -/
lemma chart_measure_ne_zero [IsOpenPosMeasure ν] (φ : OpenPartialHomeomorph X E)
    {ρ : E → ℝ} (hρ : ContinuousOn ρ φ.target)
    (hρpos : ∀ y ∈ φ.target, 0 < ρ y)
    (hmap : (μ.restrict φ.source).map φ =
      (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (hxS : x ∈ φ.source) : μ U ≠ 0 := by
  let V : Set E := φ.target ∩ φ.symm ⁻¹' U
  have hV : IsOpen V := φ.isOpen_inter_preimage_symm hU
  have hVne : V.Nonempty := ⟨φ x, φ.map_source hxS, by simpa [φ.left_inv hxS]⟩
  have hρm : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (ν.restrict φ.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable φ.open_target.measurableSet
  have hac : ν.restrict φ.target ≪ (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) :=
    withDensity_absolutelyContinuous' hρm (by
      filter_upwards [ae_restrict_mem φ.open_target.measurableSet] with y hy
      exact (ENNReal.ofReal_pos.mpr (hρpos y hy)).ne')
  intro hzero
  have hzmap : (μ.restrict φ.source).map φ V = 0 := by
    rw [map_apply_of_aemeasurable (φ.continuousOn.aemeasurable φ.open_source.measurableSet)
      hV.measurableSet, restrict_apply' φ.open_source.measurableSet]
    apply measure_mono_null _ hzero
    intro y hy
    have hyU := hy.1.2
    change φ.symm (φ y) ∈ U at hyU
    simpa only [φ.left_inv hy.2] using hyU
  rw [hmap] at hzmap
  have hzν := hac hzmap
  rw [restrict_apply hV.measurableSet, inter_eq_left.mpr (show V ⊆ φ.target from inter_subset_left)] at hzν
  exact (hV.measure_pos ν hVne).ne' hzν

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
