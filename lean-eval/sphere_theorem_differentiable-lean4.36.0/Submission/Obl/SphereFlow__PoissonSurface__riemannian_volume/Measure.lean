import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume.Chart

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume

lemma measurableSet_continuousOn_preimage
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {U : Set X} (y₀ : Y) (hf : ContinuousOn f U) (hU : MeasurableSet U)
    {s : Set Y} (hs : MeasurableSet s) : MeasurableSet (U ∩ f ⁻¹' s) := by
  classical
  have hm := hf.measurable_piecewise (continuousOn_const (c := y₀)) hU
  convert hU.inter (hm hs) using 1
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The part of a set visible in a given chart, in Euclidean coordinates. -/
noncomputable def chartSet (x₀ : M) (s : Set M) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' s

lemma measurableSet_chartSet (x₀ : M) {s : Set M} (hs : MeasurableSet s) :
    MeasurableSet (chartSet (I := I) x₀ s) :=
  measurableSet_continuousOn_preimage x₀ (continuousOn_extChartAt_symm x₀)
    (isOpen_extChartAt_target (I := I) x₀).measurableSet hs

noncomputable def chartMeasure (b : Basis (Fin 2) ℝ E) (ν : Measure E) (x₀ : M) : Measure M :=
  Measure.map (extChartAt I x₀).symm
    ((ν.restrict (extChartAt I x₀).target).withDensity
      (fun y => ENNReal.ofReal (chartDensity (I := I) b ν x₀ y)))

lemma chartMeasure_apply (b : Basis (Fin 2) ℝ E) (ν : Measure E) (x₀ : M)
    {s : Set M} (hs : MeasurableSet s) :
    chartMeasure (I := I) b ν x₀ s =
      ∫⁻ y in chartSet (I := I) x₀ s, ENNReal.ofReal (chartDensity (I := I) b ν x₀ y) ∂ν := by
  have hm : AEMeasurable (extChartAt I x₀).symm (ν.restrict (extChartAt I x₀).target) :=
    (continuousOn_extChartAt_symm x₀).aemeasurable (isOpen_extChartAt_target (I := I) x₀).measurableSet
  rw [chartMeasure, Measure.map_apply_of_aemeasurable
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply₀ _ (hm.nullMeasurableSet_preimage hs),
    Measure.restrict_restrict₀ (hm.nullMeasurableSet_preimage hs)]
  rw [inter_comm]
  rfl

lemma chartSet_source_inter (x₀ : M) (s : Set M) :
    chartSet (I := I) x₀ (s ∩ (extChartAt I x₀).source) = chartSet (I := I) x₀ s := by
  ext y
  constructor
  · rintro ⟨hy, hs, _⟩
    exact ⟨hy, hs⟩
  · rintro ⟨hy, hs⟩
    exact ⟨hy, hs, (extChartAt I x₀).map_target hy⟩

lemma chartMeasure_restrict_source (b : Basis (Fin 2) ℝ E) (ν : Measure E) (x₀ : M) :
    (chartMeasure (I := I) b ν x₀).restrict (extChartAt I x₀).source =
      chartMeasure (I := I) b ν x₀ := by
  ext s hs
  rw [Measure.restrict_apply hs, chartMeasure_apply (I := I) b ν x₀
    (hs.inter (isOpen_extChartAt_source (I := I) x₀).measurableSet), chartSet_source_inter,
    chartMeasure_apply (I := I) b ν x₀ hs]

lemma chart_change_image_set (x₀ x₁ : M) (s : Set M) :
    ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) ''
      chartSet (I := I) x₀ (s ∩ (extChartAt I x₁).source) =
        chartSet (I := I) x₁ (s ∩ (extChartAt I x₀).source) := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hs, hx₁⟩, rfl⟩
    refine ⟨(extChartAt I x₁).map_source hx₁, ?_⟩
    simpa only [mem_preimage, mem_inter_iff, Function.comp_apply, (extChartAt I x₁).left_inv hx₁] using
      And.intro hs ((extChartAt I x₀).map_target hy)
  · rintro ⟨hz, hs, hx₀⟩
    refine ⟨extChartAt I x₀ ((extChartAt I x₁).symm z),
      ⟨(extChartAt I x₀).map_source hx₀, ?_⟩, ?_⟩
    · simpa only [mem_preimage, mem_inter_iff, (extChartAt I x₀).left_inv hx₀] using
        And.intro hs ((extChartAt I x₁).map_target hz)
    · simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx₀,
        (extChartAt I x₁).right_inv hz]

lemma chartMeasure_compatible (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    [Measure.IsAddHaarMeasure ν] (x₀ x₁ : M) :
    (chartMeasure (I := I) b ν x₀).restrict (extChartAt I x₁).source =
      (chartMeasure (I := I) b ν x₁).restrict (extChartAt I x₀).source := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    chartMeasure_apply (I := I) b ν x₀ (hs.inter (isOpen_extChartAt_source (I := I) x₁).measurableSet),
    chartMeasure_apply (I := I) b ν x₁ (hs.inter (isOpen_extChartAt_source (I := I) x₀).measurableSet)]
  let U := chartSet (I := I) x₀ (s ∩ (extChartAt I x₁).source)
  have hU := measurableSet_chartSet (I := I) x₀
    (hs.inter (isOpen_extChartAt_source (I := I) x₁).measurableSet)
  have hsub : U ⊆ chartOverlap (I := I) x₀ x₁ := fun y hy => ⟨hy.1, hy.2.2⟩
  have hinj : InjOn ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) U := by
    intro y hy z hz heq
    apply (extChartAt I x₀).symm.injOn hy.1 hz.1
    exact (extChartAt I x₁).injOn hy.2.2 hz.2.2 heq
  rw [← chart_change_image_set (I := I) x₀ x₁ s]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hU
    (fun y hy => ((chart_change_contDiffAt (I := I) x₀ x₁ (hsub hy)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply setLIntegral_congr_fun hU
  intro y hy
  dsimp only [Function.comp_apply]
  rw [chart_change_density (I := I) b ν x₀ x₁ (hsub hy), ENNReal.ofReal_mul (abs_nonneg _)]

lemma map_chartMeasure (b : Basis (Fin 2) ℝ E) (ν : Measure E) (x₀ : M) :
    Measure.map (extChartAt I x₀) (chartMeasure (I := I) b ν x₀) =
      (ν.restrict (extChartAt I x₀).target).withDensity
        (fun y => ENNReal.ofReal (chartDensity (I := I) b ν x₀ y)) := by
  let η := (ν.restrict (extChartAt I x₀).target).withDensity
    (fun y => ENNReal.ofReal (chartDensity (I := I) b ν x₀ y))
  have hInv : AEMeasurable (extChartAt I x₀).symm η :=
    ((continuousOn_extChartAt_symm x₀).aemeasurable
      (isOpen_extChartAt_target (I := I) x₀).measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
  have hφ : AEMeasurable (extChartAt I x₀) (chartMeasure (I := I) b ν x₀) := by
    rw [← chartMeasure_restrict_source b ν x₀]
    exact (continuousOn_extChartAt x₀).aemeasurable
      (isOpen_extChartAt_source (I := I) x₀).measurableSet
  change Measure.map (extChartAt I x₀) (Measure.map (extChartAt I x₀).symm η) = η
  rw [hφ.map_map_of_aemeasurable hInv]
  calc
    Measure.map ((extChartAt I x₀) ∘ (extChartAt I x₀).symm) η = Measure.map id η := by
      apply Measure.map_congr
      apply (withDensity_absolutelyContinuous _ _).ae_le
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := I) x₀).measurableSet]
        with y hy
      exact (extChartAt I x₀).right_inv hy
    _ = η := Measure.map_id

end Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
