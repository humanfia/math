import Submission.HopfRinowExt.NormalNeighborhood

namespace Submission.Compatibility

open Bundle
open Submission.GeodesicFlow
open Submission.NormalNeighborhood
open scoped ContDiff Manifold

noncomputable def rebuildChartLocalVariationPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : ChartLocalVariationPackage I M p state₀ t₀) :
    ChartLocalVariationPackage I M p state₀ t₀ := {
  ε := package.ε
  ε_pos := package.ε_pos
  radius := package.radius
  radius_pos := package.radius_pos
  flow := package.flow
  field := package.field
  derivativeField := package.derivativeField
  localDomain := package.localDomain
  selected := package.selected
  initialVariation := package.initialVariation
  localDomain_open := package.localDomain_open
  localDomain_subset_chart := package.localDomain_subset_chart
  field_eq_coordinate := package.field_eq_coordinate
  field_hasFDerivAt := package.field_hasFDerivAt
  selected_contDiffAt := package.selected_contDiffAt
  selected_center_mem := package.selected_center_mem
  flow_eventually := package.flow_eventually
  variation_eq := package.variation_eq
  variation_anchor := package.variation_anchor
  variation_hasDerivWithinAt := package.variation_hasDerivWithinAt
  variation_unique := package.variation_unique
}

noncomputable def rebuildChartLocalFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : ChartLocalFlowPackage I M p state₀ t₀) :
    ChartLocalFlowPackage I M p state₀ t₀ := {
  variation := package.variation
  stateDomain := package.stateDomain
  jointFlow := package.jointFlow
  stateDomain_open := package.stateDomain_open
  state₀_mem := package.state₀_mem
  selected_contDiffOn := package.selected_contDiffOn
  jointFlow_contDiffOn := package.jointFlow_contDiffOn
  jointFlow_eq_selected := package.jointFlow_eq_selected
  jointFlow_eq_flow := package.jointFlow_eq_flow
  flow_initial := package.flow_initial
  flow_hasDerivWithinAt := package.flow_hasDerivWithinAt
  selected_mem_localDomain := package.selected_mem_localDomain
  selected_picard := package.selected_picard
  selected_mem_chart := package.selected_mem_chart
}

noncomputable def rebuildTotallyNormalCoordinatePackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TotallyNormalCoordinatePackage I M p) :
    TotallyNormalCoordinatePackage I M p := {
  center := package.center
  center_eq := package.center_eq
  flowPackage := package.flowPackage
  time := package.time
  time_eq := package.time_eq
  time_pos := package.time_pos
  time_mem := package.time_mem
  endpointEquiv := package.endpointEquiv
  endpointEquiv_apply := package.endpointEquiv_apply
  endpointEquiv_contDiffOn := package.endpointEquiv_contDiffOn
  endpointEquiv_symm_contDiffAt_center := package.endpointEquiv_symm_contDiffAt_center
  centerState_mem_source := package.centerState_mem_source
  map_centerState := package.map_centerState
  source_subset_flowDomain := package.source_subset_flowDomain
  pairRadius := package.pairRadius
  pairRadius_pos := package.pairRadius_pos
  pairBall_subset_target := package.pairBall_subset_target
}

end Submission.Compatibility
