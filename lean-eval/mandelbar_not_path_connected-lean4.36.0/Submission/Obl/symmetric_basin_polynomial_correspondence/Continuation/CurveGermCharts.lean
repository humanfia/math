import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveGerms
import Submission.LeanPool.JacobianDiffgeo.Surface.ChartedSpaceKit

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- A primitive parameter domain is a complex chart of the image-germ space. -/
def PowerCurveModel.chart (M : PowerCurveModel) (t₀ : M.source) :
    OpenPartialHomeomorph PowerCurveGerm ℂ := by
  letI : Nonempty M.source := ⟨t₀⟩
  exact (M.isOpenEmbedding_germ.toOpenPartialHomeomorph M.germ).symm.trans
    (M.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem PowerCurveModel.chart_source (M : PowerCurveModel) (t₀ : M.source) :
    (M.chart t₀).source = range M.germ := by
  simp [chart, OpenPartialHomeomorph.trans_source]

theorem PowerCurveModel.chart_apply (M : PowerCurveModel) (t₀ t : M.source) :
    M.chart t₀ (M.germ t) = (t : ℂ) := by
  simp only [chart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem PowerCurveModel.chart_symm_apply (M : PowerCurveModel) (t₀ : M.source)
    {t : ℂ} (ht : t ∈ M.source) :
    (M.chart t₀).symm t = M.germ ⟨t, ht⟩ := by
  have hs : M.germ ⟨t, ht⟩ ∈ (M.chart t₀).source := by
    rw [M.chart_source]
    exact mem_range_self _
  simpa only [M.chart_apply] using (M.chart t₀).left_inv hs

theorem PowerCurveModel.chart_target (M : PowerCurveModel) (t₀ : M.source) :
    (M.chart t₀).target = M.source := by
  apply Subset.antisymm
  · intro t ht
    have hs := (M.chart t₀).map_target ht
    rw [M.chart_source] at hs
    obtain ⟨s, hs⟩ := hs
    have he : M.chart t₀ (M.germ s) = t := by rw [hs, (M.chart t₀).right_inv ht]
    rw [M.chart_apply] at he
    exact he ▸ s.property
  · intro t ht
    have hs : M.germ ⟨t, ht⟩ ∈ (M.chart t₀).source := by
      rw [M.chart_source]
      exact mem_range_self _
    simpa only [M.chart_apply] using (M.chart t₀).map_source hs

/-- Choose one of the defining charts at each germ. -/
def PowerCurveGerm.representative (g : PowerCurveGerm) : Σ M : PowerCurveModel, M.source :=
  ⟨g.property.choose, ⟨g.property.choose_spec.choose, g.property.choose_spec.choose_spec.1⟩⟩

theorem PowerCurveGerm.representative_eq (g : PowerCurveGerm) :
    g.representative.1.germ g.representative.2 = g := by
  apply Subtype.ext
  exact g.property.choose_spec.choose_spec.2

scoped instance instPowerCurveGermChartedSpace : ChartedSpace ℂ PowerCurveGerm where
  atlas := range (fun t : Σ M : PowerCurveModel, M.source => t.1.chart t.2)
  chartAt g := g.representative.1.chart g.representative.2
  mem_chart_source g := by
    rw [PowerCurveModel.chart_source]
    exact ⟨g.representative.2, g.representative_eq⟩
  chart_mem_atlas g := ⟨g.representative, rfl⟩

/-- The transitions between normalization charts are holomorphic. -/
theorem PowerCurveModel.analytic_chart_transition (M N : PowerCurveModel)
    (a₀ : M.source) (b₀ : N.source) :
    AnalyticOnNhd ℂ ((M.chart a₀).symm.trans (N.chart b₀))
      ((M.chart a₀).symm.trans (N.chart b₀)).source := by
  intro a ha
  have haM : a ∈ M.source := by
    have h := ha.1
    change a ∈ (M.chart a₀).target at h
    rwa [M.chart_target] at h
  have hNa : (M.chart a₀).symm a ∈ range N.germ := by
    have h := ha.2
    rwa [N.chart_source] at h
  obtain ⟨b, hb⟩ := hNa
  have hdata : M.germData a = N.germData b := by
    have he : M.germ ⟨a, haM⟩ = N.germ b :=
      (M.chart_symm_apply a₀ haM).symm.trans hb.symm
    exact congrArg Subtype.val he
  obtain ⟨φ, haφ, hφb, hφa, hφsa, hloc⟩ := M.local_germ_change N haM b.property hdata
  apply (hφa a haφ).congr
  filter_upwards [hloc] with t ht
  have he : M.germ ⟨t, ht.1⟩ = N.germ ⟨φ t, ht.2.1⟩ := Subtype.ext ht.2.2
  have hs : (M.chart a₀).symm t = N.germ ⟨φ t, ht.2.1⟩ :=
    (M.chart_symm_apply a₀ ht.1).trans he
  change φ t = N.chart b₀ ((M.chart a₀).symm t)
  rw [hs, N.chart_apply]

scoped instance instPowerCurveGermIsManifold : IsManifold 𝓘(ℂ) ω PowerCurveGerm := by
  apply RS.isManifold_of_analyticOn_transitions
  rintro _ ⟨⟨M, a₀⟩, rfl⟩ _ ⟨⟨N, b₀⟩, rfl⟩
  exact M.analytic_chart_transition N a₀ b₀

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
