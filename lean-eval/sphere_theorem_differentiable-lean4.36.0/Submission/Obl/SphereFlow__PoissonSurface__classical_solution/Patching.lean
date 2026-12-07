import Mathlib

/-!
# Patching local smooth representatives

For a measure `μ` on a manifold `M` which in every chart `φ = extChartAt I x₀` has a positive
continuous density `ρ` with respect to a measure `ν` on the model space
(`ChartDensity I μ ν x₀`: `φ₊(μ|_S) = ρ · ν|_T`):

* `ae_chart_of_ae`: a property holding `ν`-a.e. on the chart target holds `μ`-a.e. on the source;
* `isOpenPosMeasure_of_chartDensity`: `μ` charges every nonempty open set (if `ν` does);
* `exists_smooth_ae_eq`: a function which in every chart is a.e. equal to a function smooth on the
  chart target is `μ`-a.e. equal to a smooth function on `M` (compact `M`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__PoissonSurface__classical_solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

variable (I) in
/-- The density part of the chart description of a measure `μ` on `M` relative to a measure `ν`
on the model space, in the chart at `x₀`. -/
def ChartDensity (μ : Measure M) (ν : Measure E) (x₀ : M) : Prop :=
  ∃ ρ : E → ℝ, ContinuousOn ρ (extChartAt I x₀).target ∧
    (∀ y ∈ (extChartAt I x₀).target, 0 < ρ y) ∧
    Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
      (ν.restrict (extChartAt I x₀).target).withDensity (fun y => ENNReal.ofReal (ρ y))

/-- A property holding `ν`-a.e. on the target of a chart holds `μ`-a.e. on its source. -/
theorem ae_chart_of_ae {μ : Measure M} {ν : Measure E} {x₀ : M} (hD : ChartDensity I μ ν x₀)
    {p : M → Prop}
    (h : ∀ᵐ y ∂ν.restrict (extChartAt I x₀).target, p ((extChartAt I x₀).symm y)) :
    ∀ᵐ x ∂μ.restrict (extChartAt I x₀).source, p x := by
  obtain ⟨ρ, -, -, hmap⟩ := hD
  have hS : MeasurableSet (extChartAt I x₀).source :=
    (isOpen_extChartAt_source x₀).measurableSet
  have hφ : AEMeasurable (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) :=
    (continuousOn_extChartAt x₀).aemeasurable hS
  have h1 : ∀ᵐ y ∂(Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source)),
      p ((extChartAt I x₀).symm y) := by
    rw [hmap]
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  have h2 := ae_of_ae_map hφ h1
  filter_upwards [h2, ae_restrict_mem hS] with x hx hxS
  rwa [(extChartAt I x₀).left_inv hxS] at hx

/-- A measure with positive continuous chart densities relative to `ν` charges nonempty open
sets if `ν` does. -/
theorem isOpenPosMeasure_of_chartDensity [I.Boundaryless] {μ : Measure M} {ν : Measure E}
    [ν.IsOpenPosMeasure] (hD : ∀ x₀, ChartDensity I μ ν x₀) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne hμU => ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, hρc, hρp, hmap⟩ := hD x
  have hT : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hS : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  set V := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U with hVdef
  have hVo : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage hT hU
  have hxV : extChartAt I x x ∈ V := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact hx
  have hφ : AEMeasurable (extChartAt I x) (μ.restrict (extChartAt I x).source) :=
    (continuousOn_extChartAt x).aemeasurable hS
  have h1 : Measure.map (extChartAt I x) (μ.restrict (extChartAt I x).source) V = 0 := by
    rw [Measure.map_apply_of_aemeasurable hφ hVo.measurableSet, Measure.restrict_apply' hS]
    refine measure_mono_null ?_ hμU
    rintro y ⟨⟨-, hyU⟩, hyS⟩
    rw [mem_preimage, (extChartAt I x).left_inv hyS] at hyU
    exact hyU
  have hac : ν.restrict (extChartAt I x).target ≪
      Measure.map (extChartAt I x) (μ.restrict (extChartAt I x).source) := by
    rw [hmap]
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact (ENNReal.continuous_ofReal.comp_continuousOn hρc).aemeasurable hT.measurableSet
    · filter_upwards [ae_restrict_mem hT.measurableSet] with y hy
      exact (ENNReal.ofReal_pos.mpr (hρp y hy)).ne'
  have h2 := hac h1
  rw [Measure.restrict_apply hVo.measurableSet,
    inter_eq_left.mpr (inter_subset_left : V ⊆ (extChartAt I x).target)] at h2
  exact hVo.measure_ne_zero ν ⟨_, hxV⟩ h2

/-- Local smooth representatives patch to a global smooth function. -/
theorem exists_smooth_ae_eq [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
    {μ : Measure M} [μ.IsOpenPosMeasure] {ν : Measure E} (hD : ∀ x₀, ChartDensity I μ ν x₀)
    {u : M → ℝ}
    (hloc : ∀ x₀ : M, ∃ w : E → ℝ, ContDiffOn ℝ ∞ w (extChartAt I x₀).target ∧
      ∀ᵐ y ∂ν.restrict (extChartAt I x₀).target, u ((extChartAt I x₀).symm y) = w y) :
    ∃ W : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ W ∧ u =ᵐ[μ] W := by
  choose wl hwl hwu using hloc
  have hae : ∀ x₀, ∀ᵐ x ∂μ.restrict (extChartAt I x₀).source,
      u x = wl x₀ (extChartAt I x₀ x) := by
    intro x₀
    refine ae_chart_of_ae (hD x₀) (p := fun x => u x = wl x₀ (extChartAt I x₀ x)) ?_
    filter_upwards [hwu x₀, ae_restrict_mem (isOpen_extChartAt_target (I := I) x₀).measurableSet]
      with y hy hyT
    show u ((extChartAt I x₀).symm y) = wl x₀ (extChartAt I x₀ ((extChartAt I x₀).symm y))
    rw [(extChartAt I x₀).right_inv hyT]
    exact hy
  have hcont : ∀ x₀, ContinuousOn (fun x => wl x₀ (extChartAt I x₀ x)) (extChartAt I x₀).source :=
    fun x₀ => (hwl x₀).continuousOn.comp (continuousOn_extChartAt x₀)
      (fun x hx => (extChartAt I x₀).map_source hx)
  set W : M → ℝ := fun x => wl x (extChartAt I x x) with hW
  have hkey : ∀ x₀, ∀ x ∈ (extChartAt I x₀).source, W x = wl x₀ (extChartAt I x₀ x) := by
    intro x₀ x hx
    have hU : IsOpen ((extChartAt I x₀).source ∩ (extChartAt I x).source) :=
      (isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source x)
    have h1 : (fun y => wl x₀ (extChartAt I x₀ y)) =ᵐ[μ.restrict
        ((extChartAt I x₀).source ∩ (extChartAt I x).source)]
        (fun y => wl x (extChartAt I x y)) := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : (extChartAt I x₀).source ∩ (extChartAt I x).source ⊆ _) (hae x₀)
      have a2 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right : (extChartAt I x₀).source ∩ (extChartAt I x).source ⊆ _) (hae x)
      filter_upwards [a1, a2] with y hy1 hy2
      rw [← hy1, ← hy2]
    exact (Measure.eqOn_open_of_ae_eq h1 hU ((hcont x₀).mono inter_subset_left)
      ((hcont x).mono inter_subset_right) ⟨hx, mem_extChartAt_source x⟩).symm
  refine ⟨W, ?_, ?_⟩
  · intro x₀
    have hsm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => wl x₀ (extChartAt I x₀ x))
        (extChartAt I x₀).source := by
      refine (hwl x₀).contMDiffOn.comp ?_ (fun x hx => (extChartAt I x₀).map_source hx)
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have hev : W =ᶠ[𝓝 x₀] (fun x => wl x₀ (extChartAt I x₀ x)) := by
      filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds
        (mem_extChartAt_source (I := I) x₀)] with x hx
      exact hkey x₀ x hx
    exact (hsm.contMDiffAt ((isOpen_extChartAt_source (I := I) x₀).mem_nhds
      (mem_extChartAt_source (I := I) x₀))).congr_of_eventuallyEq hev
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : M => (extChartAt I x).source) (fun x => isOpen_extChartAt_source x)
      (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
    have hall : ∀ᵐ x ∂μ.restrict (⋃ x₀ ∈ t, (extChartAt I x₀).source), u x = W x := by
      rw [ae_restrict_biUnion_finset_iff]
      intro x₀ _
      filter_upwards [hae x₀, ae_restrict_mem (isOpen_extChartAt_source x₀).measurableSet]
        with x hx hxS
      rw [hx, hkey x₀ x hxS]
    have hU : (⋃ x₀ ∈ t, (extChartAt I x₀).source) = univ := eq_univ_of_univ_subset ht
    rwa [hU, Measure.restrict_univ] at hall

end Submission.Obl.SphereFlow__PoissonSurface__classical_solution
