import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume.Measure
import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume.Gluing

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

lemma exists_measure_charts [CompactSpace M] (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    [Measure.IsAddHaarMeasure ν] :
    ∃ μ : Measure M, ∀ x₀ : M, μ.restrict (extChartAt I x₀).source =
      chartMeasure (I := I) b ν x₀ := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x₀ : M => (extChartAt I x₀).source) (fun x₀ => isOpen_extChartAt_source x₀)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  let c : Fin s.card → M := fun i => (s.equivFin.symm i).val
  have hcover : ⋃ i, (extChartAt I (c i)).source = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    refine mem_iUnion.mpr ⟨s.equivFin ⟨j, hj⟩, ?_⟩
    simpa only [c, Equiv.symm_apply_apply] using hx
  refine ⟨glueMeasure (fun i => (extChartAt I (c i)).source)
    (fun i => chartMeasure (I := I) b ν (c i)), fun x₀ => ?_⟩
  exact glueMeasure_restrict _ _
    (fun i => (isOpen_extChartAt_source (c i)).measurableSet) hcover _ _
    (fun i => chartMeasure_compatible b ν (c i) x₀)

lemma chartMeasure_finite_neighborhood (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    [Measure.IsAddHaarMeasure ν] (x₀ : M) :
    ∃ V : Set M, V ∈ 𝓝 x₀ ∧ V ⊆ (extChartAt I x₀).source ∧
      MeasurableSet V ∧ chartMeasure (I := I) b ν x₀ V < ⊤ := by
  let φ := extChartAt I x₀
  obtain ⟨K, hK, hxK, hKT⟩ := exists_compact_subset (isOpen_extChartAt_target (I := I) x₀)
    (mem_extChartAt_target (I := I) x₀)
  let V := φ.source ∩ φ ⁻¹' K
  have hVm : MeasurableSet V := measurableSet_continuousOn_preimage (0 : E)
    (continuousOn_extChartAt x₀) (isOpen_extChartAt_source (I := I) x₀).measurableSet
    hK.measurableSet
  have hVn : V ∈ 𝓝 x₀ := by
    refine inter_mem ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)) ?_
    apply (continuousOn_extChartAt x₀).continuousAt
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
    exact mem_interior_iff_mem_nhds.mp hxK
  have hVK : chartSet (I := I) x₀ V = K := by
    ext y
    constructor
    · rintro ⟨hy, _, hyK⟩
      simpa only [mem_preimage, φ, (extChartAt I x₀).right_inv hy] using hyK
    · intro hyK
      refine ⟨hKT hyK, φ.map_target (hKT hyK), ?_⟩
      simpa only [mem_preimage, φ, (extChartAt I x₀).right_inv (hKT hyK)] using hyK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_chartDensity (I := I) b ν x₀).continuousOn.mono hKT)
  refine ⟨V, hVn, inter_subset_left, hVm, ?_⟩
  rw [chartMeasure_apply b ν x₀ hVm, hVK]
  calc
    (∫⁻ y in K, ENNReal.ofReal (chartDensity (I := I) b ν x₀ y) ∂ν) ≤
        ∫⁻ _ in K, ENNReal.ofReal C ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC y hy))
    _ = ENNReal.ofReal C * ν K := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

lemma locallyFinite_of_chart_restrict (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    [Measure.IsAddHaarMeasure ν] (μ : Measure M)
    (hμ : ∀ x₀, μ.restrict (extChartAt I x₀).source = chartMeasure (I := I) b ν x₀) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  obtain ⟨V, hVn, hVS, hVm, hVf⟩ := chartMeasure_finite_neighborhood (I := I) b ν x
  refine ⟨V, hVn, ?_⟩
  rw [← hμ x, Measure.restrict_apply hVm, inter_eq_left.mpr hVS] at hVf
  exact hVf

lemma chartMeasure_ne_zero (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    [Measure.IsAddHaarMeasure ν] (x₀ : M) : chartMeasure (I := I) b ν x₀ ≠ 0 := by
  intro hzero
  have hη := (map_chartMeasure (I := I) b ν x₀).symm
  rw [hzero, Measure.map_zero] at hη
  have hm := ((contDiffOn_chartDensity (I := I) b ν x₀).continuousOn.aemeasurable
    (μ := ν) (isOpen_extChartAt_target (I := I) x₀).measurableSet).ennreal_ofReal
  have hz := (withDensity_eq_zero_iff hm).mp hη
  have hf : ∀ᵐ y ∂ν.restrict (extChartAt I x₀).target, False := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := I) x₀).measurableSet, hz]
      with y hy hz
    have hp := ENNReal.ofReal_pos.mpr (chartDensity_pos (I := I) b ν x₀ hy)
    exact hp.ne' hz
  have hT : ν (extChartAt I x₀).target = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hf
  exact (ne_of_gt ((isOpen_extChartAt_target (I := I) x₀).measure_pos ν
    ⟨extChartAt I x₀ x₀, mem_extChartAt_target (I := I) x₀⟩)) hT

lemma exists_finite_measure_charts [CompactSpace M] [Nonempty M]
    (b : Basis (Fin 2) ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν] :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      ∀ x₀ : M, Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
        (ν.restrict (extChartAt I x₀).target).withDensity
          (fun y => ENNReal.ofReal (chartDensity (I := I) b ν x₀ y)) := by
  obtain ⟨μ, hμ⟩ := exists_measure_charts (I := I) (M := M) b ν
  letI : IsLocallyFiniteMeasure μ := locallyFinite_of_chart_restrict b ν μ hμ
  have hn : μ ≠ 0 := by
    intro hz
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have h := hμ x₀
    rw [hz, Measure.restrict_zero] at h
    exact chartMeasure_ne_zero b ν x₀ h.symm
  refine ⟨μ, inferInstance, hn, fun x₀ => ?_⟩
  rw [hμ x₀, map_chartMeasure]

end Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
