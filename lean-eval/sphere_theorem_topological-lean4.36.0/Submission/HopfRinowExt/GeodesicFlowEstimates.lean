import Submission.HopfRinowExt.GeodesicFlowRegularity

open Bundle Metric Set
open scoped NNReal ContDiff Manifold Topology Interval

namespace Submission.GeodesicFlow

private noncomputable def compactPackageAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (K : Set (E × E))
    (hKchart : K ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (center : K) : ChartLocalFlowPackage I M p center 0 :=
  Classical.choice
    (exists_chartLocalFlowPackage I M p center (hKchart center.2) 0)

/-- A compact family of chart states is covered by finitely many regular-flow
packages, so the corresponding positive existence times have a common positive
lower bound. -/
theorem compact_exists_uniform_time_fixedChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (K : Set (E × E)) (hKcompact : IsCompact K)
    (hKchart : K ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ state ∈ K,
      ∃ center : K, ∃ package : ChartLocalFlowPackage I M p center 0,
        state ∈ package.stateDomain ∧ ε ≤ package.variation.ε := by
  classical
  by_cases hKnonempty : K.Nonempty
  · let packageAt := compactPackageAt I M p K hKchart
    let flowDomain : K → Set (E × E) := fun center =>
      (packageAt center).stateDomain
    have hdomainOpen (center : K) : IsOpen (flowDomain center) :=
      (packageAt center).stateDomain_open
    have hcover : K ⊆ ⋃ center, flowDomain center := by
      intro state hstate
      apply Set.mem_iUnion.mpr
      refine ⟨⟨state, hstate⟩, ?_⟩
      exact (packageAt ⟨state, hstate⟩).state₀_mem
    obtain ⟨centers, hcentersCover⟩ :=
      hKcompact.elim_finite_subcover flowDomain hdomainOpen hcover
    obtain ⟨state, hstateK⟩ := hKnonempty
    have hstateCovered := hcentersCover hstateK
    simp only [Set.mem_iUnion] at hstateCovered
    obtain ⟨center, hcenterMem, hstateDomain⟩ := hstateCovered
    have hcentersNonempty : centers.Nonempty := ⟨center, hcenterMem⟩
    obtain ⟨centerMin, hcenterMinMem, hcenterMin⟩ :=
      centers.exists_min_image
        (fun center => (packageAt center).variation.ε) hcentersNonempty
    refine ⟨(packageAt centerMin).variation.ε,
      (packageAt centerMin).variation.ε_pos, ?_⟩
    intro initial hinitial
    have hinitialCovered := hcentersCover hinitial
    simp only [Set.mem_iUnion] at hinitialCovered
    obtain ⟨coverCenter, hcoverCenterMem, hinitialDomain⟩ := hinitialCovered
    refine ⟨coverCenter, packageAt coverCenter, hinitialDomain, ?_⟩
    exact hcenterMin coverCenter hcoverCenterMem
  · refine ⟨1, zero_lt_one, ?_⟩
    intro state hstate
    exact (hKnonempty ⟨state, hstate⟩).elim

/-- A chart-local flow package centered intrinsically at one tangent state. -/
structure IntrinsicLocalFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (state₀ : TangentBundle I M) (t₀ : ℝ) where
  coordinatePackage : ChartLocalFlowPackage I M state₀.1
    (GeodesicODE.centeredStateCoordinates I state₀) t₀

namespace IntrinsicLocalFlowPackage

noncomputable def stateDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀) :
    Set (TangentBundle I M) :=
  (chartAt (ModelProd H E) state₀).source ∩
    extChartAt I.tangent state₀ ⁻¹' package.coordinatePackage.stateDomain

theorem stateDomain_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀) :
    IsOpen package.stateDomain :=
  isOpen_extChartAt_preimage state₀ package.coordinatePackage.stateDomain_open

theorem state₀_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀) :
  state₀ ∈ package.stateDomain := by
  constructor
  · rw [← extChartAt_source I.tangent state₀]
    exact mem_extChartAt_source (I := I.tangent) state₀
  · change extChartAt I.tangent state₀ state₀ ∈
      package.coordinatePackage.stateDomain
    rw [GeodesicODE.extChartAt_tangent_self]
    exact package.coordinatePackage.state₀_mem

noncomputable def flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀)
    (initial : TangentBundle I M) (time : ℝ) : TangentBundle I M :=
  (extChartAt I.tangent state₀).symm
    (package.coordinatePackage.jointFlow
      (extChartAt I.tangent state₀ initial, time))

theorem flow_initial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain) :
    package.flow initial t₀ = initial := by
  have htime : t₀ ∈ Icc
      (t₀ - package.coordinatePackage.variation.ε)
      (t₀ + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hjoint := package.coordinatePackage.jointFlow_eq_flow
    (extChartAt I.tangent state₀ initial, t₀) ⟨hinitial.2, htime⟩
  have hcoordinate := package.coordinatePackage.flow_initial
    (extChartAt I.tangent state₀ initial) hinitial.2
  rw [flow, hjoint, hcoordinate]
  apply (extChartAt I.tangent state₀).left_inv
  simpa only [extChartAt_source] using hinitial.1

private theorem coordinate_mem_tangentTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (state₀ : TangentBundle I M) {coordinate : E × E}
    (hcoordinate : coordinate ∈
      (extChartAt I state₀.1).target ×ˢ (Set.univ : Set E)) :
    coordinate ∈ (extChartAt I.tangent state₀).target := by
  rw [extChartAt_target] at hcoordinate ⊢
  rcases hcoordinate.1 with ⟨hchart, ⟨base, hbase⟩⟩
  constructor
  · apply (TangentBundle.mem_chart_target_iff
      (I.tangent.symm coordinate) state₀).2
    change I.symm coordinate.1 ∈ (chartAt H state₀.1).target
    exact hchart
  · refine ⟨(base, coordinate.2), ?_⟩
    change (I base, coordinate.2) = coordinate
    exact Prod.ext hbase rfl

/-- The intrinsic flow reconstructed from the coordinate package remains in
the tangent chart throughout the certified interval. -/
theorem flow_mem_chartSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain)
    {time : ℝ}
    (_htime : time ∈ Icc
      (t₀ - package.coordinatePackage.variation.ε)
      (t₀ + package.coordinatePackage.variation.ε)) :
    package.flow initial time ∈ (extChartAt I.tangent state₀).source := by
  rw [flow]
  apply (extChartAt I.tangent state₀).map_target
  rw [package.coordinatePackage.jointFlow_eq_selected]
  let projectedTime := projIcc
    (t₀ - package.coordinatePackage.variation.ε)
    (t₀ + package.coordinatePackage.variation.ε)
    (by linarith [package.coordinatePackage.variation.ε_pos]) time
  have hselected := package.coordinatePackage.selected_mem_chart
    (extChartAt I.tangent state₀ initial) hinitial.2 projectedTime
  simpa only [projectedTime] using coordinate_mem_tangentTarget state₀ hselected

/-- Applying the tangent chart to the intrinsic flow recovers the selected
coordinate flow on the whole certified interval. -/
theorem flow_inCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain)
    {time : ℝ}
    (_htime : time ∈ Icc
      (t₀ - package.coordinatePackage.variation.ε)
      (t₀ + package.coordinatePackage.variation.ε)) :
    extChartAt I.tangent state₀ (package.flow initial time) =
      package.coordinatePackage.jointFlow
        (extChartAt I.tangent state₀ initial, time) := by
  apply (extChartAt I.tangent state₀).right_inv
  rw [package.coordinatePackage.jointFlow_eq_selected]
  let projectedTime := projIcc
    (t₀ - package.coordinatePackage.variation.ε)
    (t₀ + package.coordinatePackage.variation.ε)
    (by linarith [package.coordinatePackage.variation.ε_pos]) time
  have hselected := package.coordinatePackage.selected_mem_chart
    (extChartAt I.tangent state₀ initial) hinitial.2 projectedTime
  simpa only [projectedTime] using coordinate_mem_tangentTarget state₀ hselected

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic reconstruction is an integral curve of the geodesic spray
throughout the common open time interval. -/
theorem flow_isMIntegralCurveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain) :
    IsMIntegralCurveOn (package.flow initial) (GeodesicODE.geodesicSpray I M)
      (Ioo (t₀ - package.coordinatePackage.variation.ε)
        (t₀ + package.coordinatePackage.variation.ε)) := by
  intro time htime
  let interval := Ioo (t₀ - package.coordinatePackage.variation.ε)
    (t₀ + package.coordinatePackage.variation.ε)
  let closedInterval := Icc (t₀ - package.coordinatePackage.variation.ε)
    (t₀ + package.coordinatePackage.variation.ε)
  let orbit := package.flow initial
  let coordinateCurve : ℝ → E × E := fun s =>
    extChartAt I.tangent state₀ (orbit s)
  have htimeClosed : time ∈ closedInterval := Ioo_subset_Icc_self htime
  have hcoordinateDerivative : HasDerivWithinAt coordinateCurve
      (GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time))
      interval time := by
    have hactual := package.coordinatePackage.flow_hasDerivWithinAt
      (extChartAt I.tangent state₀ initial) hinitial.2 time htimeClosed
    let jointCurve : ℝ → E × E := fun s =>
      package.coordinatePackage.jointFlow
        (extChartAt I.tangent state₀ initial, s)
    have hjoint : HasDerivWithinAt jointCurve
        (GeodesicODE.coordinateField I M state₀.1 (jointCurve time))
        interval time := by
      have hclosed : HasDerivWithinAt jointCurve
          (GeodesicODE.coordinateField I M state₀.1
            (package.coordinatePackage.variation.flow
              (extChartAt I.tangent state₀ initial, time)))
          closedInterval time := by
        apply hactual.congr
        · intro s hs
          exact package.coordinatePackage.jointFlow_eq_flow
            (extChartAt I.tangent state₀ initial, s) ⟨hinitial.2, hs⟩
        · exact package.coordinatePackage.jointFlow_eq_flow
            (extChartAt I.tangent state₀ initial, time) ⟨hinitial.2, htimeClosed⟩
      apply (hclosed.mono Ioo_subset_Icc_self).congr_deriv
      exact congrArg (GeodesicODE.coordinateField I M state₀.1)
        (package.coordinatePackage.jointFlow_eq_flow
          (extChartAt I.tangent state₀ initial, time)
          ⟨hinitial.2, htimeClosed⟩).symm
    have hcoordinate := hjoint.congr (fun s hs =>
      package.flow_inCoordinates hinitial (Ioo_subset_Icc_self hs))
      (package.flow_inCoordinates hinitial htimeClosed)
    apply hcoordinate.congr_deriv
    exact congrArg (GeodesicODE.coordinateField I M state₀.1)
      (package.flow_inCoordinates hinitial htimeClosed).symm
  have horbitSource : orbit time ∈ (extChartAt I.tangent state₀).source :=
    package.flow_mem_chartSource hinitial htimeClosed
  have horbitChartSource : orbit time ∈ (chartAt (ModelProd H E) state₀).source := by
    rwa [← extChartAt_source I.tangent state₀]
  have horbitBaseChartSource : (orbit time).1 ∈ (chartAt H state₀.1).source :=
    (TangentBundle.mem_chart_source_iff (orbit time) state₀).mp horbitChartSource
  have horbitBaseSource : (orbit time).1 ∈ (extChartAt I state₀.1).source := by
    rwa [extChartAt_source I state₀.1]
  have hcoordinateTarget : coordinateCurve time ∈ (extChartAt I.tangent state₀).target :=
    (extChartAt I.tangent state₀).map_source horbitSource
  have hfieldCoordinates :
      mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
          (GeodesicODE.geodesicSpray I M (orbit time)) =
        GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) := by
    have htrivialization :
        ((trivializationAt (E × E) (TangentSpace I.tangent) state₀)
            (⟨orbit time, GeodesicODE.geodesicSpray I M (orbit time)⟩ :
              TangentBundle I.tangent (TangentBundle I M))).2 =
          GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) :=
      GeodesicODE.geodesicSpray_inCoordinates I M state₀ (orbit time)
        horbitBaseSource
    have htrivializationApply :
        (trivializationAt (E × E) (TangentSpace I.tangent) state₀).continuousLinearMapAt
            ℝ (orbit time) (GeodesicODE.geodesicSpray I M (orbit time)) =
          GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt (E × E) (TangentSpace I.tangent) state₀)
        horbitChartSource]
      exact htrivialization
    rw [TangentBundle.continuousLinearMapAt_trivializationAt horbitChartSource]
      at htrivializationApply
    exact htrivializationApply
  have hinverseDerivative :=
    (mdifferentiableWithinAt_extChartAt_symm hcoordinateTarget).hasMFDerivWithinAt
  have hcoordinateMapsTo : MapsTo coordinateCurve interval (Set.range I.tangent) := by
    intro s hs
    apply extChartAt_target_subset_range state₀
    exact (extChartAt I.tangent state₀).map_source
      (package.flow_mem_chartSource hinitial (Ioo_subset_Icc_self hs))
  have hcomposed := HasMFDerivWithinAt.comp time hinverseDerivative
    hcoordinateDerivative.hasFDerivWithinAt.hasMFDerivWithinAt hcoordinateMapsTo
  have hinverseCoordinate :
      (extChartAt I.tangent state₀).symm (coordinateCurve time) = orbit time :=
    (extChartAt I.tangent state₀).left_inv horbitSource
  have hcomposedOrbit := hcomposed.congr_of_eventuallyEq (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change orbit s = (extChartAt I.tangent state₀).symm (coordinateCurve s)
    exact ((extChartAt I.tangent state₀).left_inv
      (package.flow_mem_chartSource hinitial (Ioo_subset_Icc_self hs))).symm)
    hinverseCoordinate.symm
  apply hcomposedOrbit.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro scalar
  change ℝ at scalar
  apply (isInvertible_mfderiv_extChartAt horbitSource).injective
  have hcancel := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    hcoordinateTarget
  rw [hinverseCoordinate] at hcancel
  rw [ContinuousLinearMap.comp_apply]
  calc
    mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
        (mfderivWithin 𝓘(ℝ, E × E) I.tangent
          (extChartAt I.tangent state₀).symm (Set.range I.tangent)
          (coordinateCurve time)
          (ContinuousLinearMap.toSpanSingleton ℝ
            (GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time)) scalar)) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time)) scalar := by
      have hcancelApplied := congrArg
        (fun linearMap => linearMap (ContinuousLinearMap.toSpanSingleton ℝ
          (GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time)) scalar)) hcancel
      simp only [coordinateCurve, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] at hcancelApplied
      convert hcancelApplied using 1 <;> rfl
    _ = scalar • GeodesicODE.coordinateField I M state₀.1 (coordinateCurve time) := by
      rw [ContinuousLinearMap.toSpanSingleton_apply]
    _ = mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
          (scalar • GeodesicODE.geodesicSpray I M (orbit time)) := by
      rw [map_smul, hfieldCoordinates]
    _ = mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent state₀) (orbit time)
          ((ContinuousLinearMap.smulRight 1
            (GeodesicODE.geodesicSpray I M (orbit time))) scalar) := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]

/-- Every intrinsic spray orbit through the same initial state agrees with the
package flow on the common open time interval. -/
theorem flow_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain)
    {candidate : ℝ → TangentBundle I M}
    (hcandidate : IsMIntegralCurveOn candidate (GeodesicODE.geodesicSpray I M)
      (Ioo (t₀ - package.coordinatePackage.variation.ε)
        (t₀ + package.coordinatePackage.variation.ε)))
    (hcandidateInitial : candidate t₀ = initial) :
    EqOn candidate (package.flow initial)
      (Ioo (t₀ - package.coordinatePackage.variation.ε)
        (t₀ + package.coordinatePackage.variation.ε)) := by
  apply localOrbit_unique I M
    (a := t₀ - package.coordinatePackage.variation.ε)
    (b := t₀ + package.coordinatePackage.variation.ε)
    (t₀ := t₀)
  · constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  · exact hcandidate
  · exact package.flow_isMIntegralCurveOn hinitial
  · calc
      candidate t₀ = initial := hcandidateInitial
      _ = package.flow initial t₀ := (package.flow_initial hinitial).symm

/-- The intrinsic reconstruction is jointly `C¹` in initial state and time on
the common open state-time domain. -/
theorem flow_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀) :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (fun stateTime => package.flow stateTime.1 stateTime.2)
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) := by
  let coordinateInput : (TangentBundle I M) × ℝ → (E × E) × ℝ :=
    fun stateTime => (extChartAt I.tangent state₀ stateTime.1, stateTime.2)
  let coordinateFlow : (TangentBundle I M) × ℝ → E × E :=
    fun stateTime => package.coordinatePackage.jointFlow (coordinateInput stateTime)
  have hinput : ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (E × E) × ℝ) 1
      coordinateInput
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) := by
    exact ((contMDiffOn_extChartAt (I := I.tangent)).comp
      contMDiffOn_fst
        (fun (stateTime : (TangentBundle I M) × ℝ)
          (hstateTime : stateTime ∈ package.stateDomain ×ˢ
            Ioo (t₀ - package.coordinatePackage.variation.ε)
              (t₀ + package.coordinatePackage.variation.ε)) => hstateTime.1.1)).prodMk_space
        contMDiffOn_snd
  have hcoordinate : ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × E) 1
      coordinateFlow
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) := by
    exact package.coordinatePackage.jointFlow_contDiffOn.contMDiffOn.comp
      hinput (fun stateTime hstateTime => ⟨hstateTime.1.2, hstateTime.2⟩)
  have hmaps : ∀ stateTime ∈
      package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε),
      coordinateFlow stateTime ∈ (extChartAt I.tangent state₀).target := by
    intro stateTime hstateTime
    change package.coordinatePackage.jointFlow
      (extChartAt I.tangent state₀ stateTime.1, stateTime.2) ∈ _
    rw [package.coordinatePackage.jointFlow_eq_selected]
    let projectedTime := projIcc
      (t₀ - package.coordinatePackage.variation.ε)
      (t₀ + package.coordinatePackage.variation.ε)
      (by linarith [package.coordinatePackage.variation.ε_pos]) stateTime.2
    have hselected := package.coordinatePackage.selected_mem_chart
      (extChartAt I.tangent state₀ stateTime.1) hstateTime.1.2 projectedTime
    simpa only [projectedTime] using coordinate_mem_tangentTarget state₀ hselected
  have hresult := (contMDiffOn_extChartAt_symm state₀).comp hcoordinate hmaps
  simpa only [Function.comp_def, coordinateFlow, coordinateInput, flow] using hresult

/-- The intrinsic reconstruction is jointly continuous on its common open
state-time domain. -/
theorem flow_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowPackage I M state₀ t₀) :
    ContinuousOn (fun stateTime => package.flow stateTime.1 stateTime.2)
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) :=
  package.flow_contMDiffOn.continuousOn

end IntrinsicLocalFlowPackage

private noncomputable def intrinsicPackageAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (state₀ : TangentBundle I M) : IntrinsicLocalFlowPackage I M state₀ 0 := by
  refine ⟨Classical.choice (exists_chartLocalFlowPackage I M state₀.1
    (GeodesicODE.centeredStateCoordinates I state₀) ?_ 0)⟩
  exact ⟨mem_extChartAt_target state₀.1, Set.mem_univ _⟩

/-- One positive chart-local flow time works around every state of a compact
intrinsic tangent-state set. -/
theorem compact_exists_uniform_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (K : Set (TangentBundle I M)) (hKcompact : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ state ∈ K,
      ∃ center : K, ∃ package : IntrinsicLocalFlowPackage I M center 0,
        state ∈ package.stateDomain ∧
          ε ≤ package.coordinatePackage.variation.ε := by
  classical
  by_cases hKnonempty : K.Nonempty
  · let packageAt (center : K) : IntrinsicLocalFlowPackage I M center 0 :=
      intrinsicPackageAt I M center
    let flowDomain : K → Set (TangentBundle I M) := fun center =>
      (packageAt center).stateDomain
    have hdomainOpen (center : K) : IsOpen (flowDomain center) :=
      (packageAt center).stateDomain_open
    have hcover : K ⊆ ⋃ center, flowDomain center := by
      intro state hstate
      apply Set.mem_iUnion.mpr
      refine ⟨⟨state, hstate⟩, ?_⟩
      exact (packageAt ⟨state, hstate⟩).state₀_mem
    obtain ⟨centers, hcentersCover⟩ :=
      hKcompact.elim_finite_subcover flowDomain hdomainOpen hcover
    obtain ⟨state, hstateK⟩ := hKnonempty
    have hstateCovered := hcentersCover hstateK
    simp only [Set.mem_iUnion] at hstateCovered
    obtain ⟨center, hcenterMem, hstateDomain⟩ := hstateCovered
    have hcentersNonempty : centers.Nonempty := ⟨center, hcenterMem⟩
    obtain ⟨centerMin, hcenterMinMem, hcenterMin⟩ :=
      centers.exists_min_image
        (fun center => (packageAt center).coordinatePackage.variation.ε)
        hcentersNonempty
    refine ⟨(packageAt centerMin).coordinatePackage.variation.ε,
      (packageAt centerMin).coordinatePackage.variation.ε_pos, ?_⟩
    intro initial hinitial
    have hinitialCovered := hcentersCover hinitial
    simp only [Set.mem_iUnion] at hinitialCovered
    obtain ⟨coverCenter, hcoverCenterMem, hinitialDomain⟩ := hinitialCovered
    refine ⟨coverCenter, packageAt coverCenter, hinitialDomain, ?_⟩
    exact hcenterMin coverCenter hcoverCenterMem
  · refine ⟨1, zero_lt_one, ?_⟩
    intro state hstate
    exact (hKnonempty ⟨state, hstate⟩).elim

private theorem modelFiberScale_smul_coordinateField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (ρ : ℝ) (state : E × E) :
    modelFiberScale ρ (ρ • GeodesicODE.coordinateField I M p state) =
      GeodesicODE.coordinateField I M p (modelFiberScale ρ state) := by
  simp only [modelFiberScale_apply]
  rw [GeodesicODE.coordinateField_velocity_homogeneous I M p state.1 state.2 ρ]
  simp [GeodesicODE.coordinateField, smul_smul, pow_two]

private theorem bilinear_diagonal_sub_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E →L[ℝ] E) (v u : E) :
    ‖A v v - B u u‖ ≤
      ‖A - B‖ * ‖v‖ * ‖v‖ +
        ‖B‖ * ‖v - u‖ * ‖v‖ +
        ‖B‖ * ‖u‖ * ‖v - u‖ := by
  have heq : A v v - B u u =
      (A - B) v v + B (v - u) v + B u (v - u) := by
    simp only [sub_apply, map_sub]
    abel
  rw [heq]
  calc
    ‖(A - B) v v + B (v - u) v + B u (v - u)‖ ≤
        ‖(A - B) v v‖ + ‖B (v - u) v‖ + ‖B u (v - u)‖ := norm_add₃_le
    _ ≤ ‖A - B‖ * ‖v‖ * ‖v‖ +
          ‖B‖ * ‖v - u‖ * ‖v‖ +
          ‖B‖ * ‖u‖ * ‖v - u‖ := by
      gcongr
      · exact ContinuousLinearMap.le_opNorm₂ (A - B) v v
      · exact ContinuousLinearMap.le_opNorm₂ B (v - u) v
      · exact ContinuousLinearMap.le_opNorm₂ B u (v - u)

structure TimeOneFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) where
  u₀ : E
  u₀_eq : u₀ = extChartAt I p p
  radius : ℝ
  radius_pos : 0 < radius
  stateRadius : ℝ≥0
  fieldLipschitz : ℝ≥0
  flow : E → ℝ → E × E
  initial : ∀ w, ‖w‖ < radius → flow w 0 = (u₀, w)
  continuousOn : ∀ w, ‖w‖ < radius →
    ContinuousOn (flow w) (Icc (-1 : ℝ) 1)
  hasDerivWithinAt : ∀ w, ‖w‖ < radius → ∀ time ∈ Icc (-1 : ℝ) 1,
    HasDerivWithinAt (flow w)
      (GeodesicODE.coordinateField I M p (flow w time))
      (Icc (-1 : ℝ) 1) time
  mem_stateBall : ∀ w, ‖w‖ < radius → ∀ time ∈ Icc (-1 : ℝ) 1,
    flow w time ∈ closedBall (u₀, 0) stateRadius
  stateBall_mem_chart :
    closedBall (u₀, 0) stateRadius ⊆
      (extChartAt I p).target ×ˢ (Set.univ : Set E)
  coordinateField_lipschitz : LipschitzOnWith fieldLipschitz
    (GeodesicODE.coordinateField I M p) (closedBall (u₀, 0) stateRadius)

noncomputable def TimeOneFlowPackage.endpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p) (w : E) : E :=
  (package.flow w 1).1 - package.u₀

set_option synthInstance.maxHeartbeats 100000 in

/-- Rescaling the local flow at zero velocity gives a chosen coordinate flow
on the whole interval `[-1, 1]` for all sufficiently small velocities. -/
theorem exists_timeOneFlowCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (TimeOneFlowPackage I M p) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let u₀ : E := extChartAt I p p
  let state₀ : E × E := (u₀, 0)
  have hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E) := by
    exact ⟨mem_extChartAt_target p, Set.mem_univ _⟩
  obtain ⟨ε, hε, a, r, L, K, hr, hplAll⟩ :=
    actualCoordinate_isPicardLindelof I M p state₀ hstate₀
  obtain ⟨hstateBallChart, hpl⟩ := hplAll 0
  obtain ⟨baseFlow, hbaseFlow, hbaseMem, hbaseContinuous⟩ :=
    Submission.GeodesicFlow.IsPicardLindelof.exists_flow_continuous_mem_closedBall hpl
  let ρ : ℝ := min ε 1
  have hρ : 0 < ρ := lt_min hε zero_lt_one
  have hρleε : ρ ≤ ε := min_le_left ε 1
  have hρleOne : ρ ≤ 1 := min_le_right ε 1
  let initialBase : E → E × E := fun w => (u₀, ρ⁻¹ • w)
  let flow : E → ℝ → E × E := fun w time =>
    modelFiberScale ρ (baseFlow (initialBase w, ρ * time))
  let radius : ℝ := ρ * r
  have hradius : 0 < radius := mul_pos hρ hr
  have hinitialBase (w : E) (hw : ‖w‖ < radius) :
      initialBase w ∈ closedBall state₀ r := by
    have hvelocity : ‖ρ⁻¹ • w‖ ≤ (r : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
      change ρ⁻¹ * ‖w‖ ≤ (r : ℝ)
      rw [inv_mul_eq_div]
      apply ((div_lt_iff₀ hρ).mpr ?_).le
      simpa only [radius, mul_comm] using hw
    rw [Metric.mem_closedBall]
    simpa [initialBase, state₀, Prod.dist_eq] using hvelocity
  have htimeMap : MapsTo (fun time : ℝ => ρ * time)
      (Icc (-1 : ℝ) 1) (Icc (0 - ε) (0 + ε)) := by
    intro time htime
    have hlower := mul_le_mul_of_nonneg_left htime.1 hρ.le
    have hupper := mul_le_mul_of_nonneg_left htime.2 hρ.le
    constructor
    · simp only [mul_neg, mul_one] at hlower hupper ⊢
      linarith
    · simp only [mul_neg, mul_one] at hlower hupper ⊢
      linarith
  have hscaledBall (state : E × E) (hstate : state ∈ closedBall state₀ a) :
      modelFiberScale ρ state ∈ closedBall state₀ a := by
    rw [Metric.mem_closedBall] at hstate ⊢
    simp only [modelFiberScale_apply, state₀, Prod.dist_eq, dist_zero_right]
    calc
      max (dist state.1 u₀) ‖ρ • state.2‖ ≤
          max (dist state.1 u₀) ‖state.2‖ := by
        apply max_le_max_left
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
        exact mul_le_of_le_one_left (norm_nonneg state.2) hρleOne
      _ = dist state state₀ := by
        simp [state₀, Prod.dist_eq]
      _ ≤ a := hstate
  have hinitial (w : E) (hw : ‖w‖ < radius) : flow w 0 = (u₀, w) := by
    change modelFiberScale ρ (baseFlow (initialBase w, ρ * 0)) = (u₀, w)
    rw [mul_zero, (hbaseFlow (initialBase w) (hinitialBase w hw)).1]
    simp only [initialBase, modelFiberScale_apply]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ), one_smul]
  have hflowMem (w : E) (hw : ‖w‖ < radius) (time : ℝ)
      (htime : time ∈ Icc (-1 : ℝ) 1) :
      flow w time ∈ closedBall state₀ a := by
    apply hscaledBall
    exact hbaseMem (initialBase w) (hinitialBase w hw) (ρ * time) (htimeMap htime)
  have hflowContinuous (w : E) (hw : ‖w‖ < radius) :
      ContinuousOn (flow w) (Icc (-1 : ℝ) 1) := by
    have hinner : ContinuousOn
        (fun time : ℝ => baseFlow (initialBase w, ρ * time))
        (Icc (-1 : ℝ) 1) := by
      exact hbaseContinuous.comp
        (continuous_const.prodMk (continuous_const_mul ρ)).continuousOn
        (fun time htime => ⟨hinitialBase w hw, htimeMap htime⟩)
    change ContinuousOn
      ((modelFiberScale ρ) ∘ fun time : ℝ => baseFlow (initialBase w, ρ * time))
      (Icc (-1 : ℝ) 1)
    exact (modelFiberScale ρ).continuous.comp_continuousOn hinner
  have hflowDeriv (w : E) (hw : ‖w‖ < radius) (time : ℝ)
      (htime : time ∈ Icc (-1 : ℝ) 1) :
      HasDerivWithinAt (flow w)
        (GeodesicODE.coordinateField I M p (flow w time))
        (Icc (-1 : ℝ) 1) time := by
    have hbaseDeriv := (hbaseFlow (initialBase w) (hinitialBase w hw)).2
      (ρ * time) (htimeMap htime)
    have htimeDeriv : HasDerivWithinAt (fun s : ℝ => ρ * s) ρ
        (Icc (-1 : ℝ) 1) time :=
      (hasDerivAt_const_mul ρ).hasDerivWithinAt
    have hcomposed := HasFDerivWithinAt.comp_hasDerivWithinAt
      time hbaseDeriv htimeDeriv htimeMap
    have hscaled := (modelFiberScale ρ).hasFDerivAt.comp_hasDerivWithinAt time hcomposed
    rw [ContinuousLinearMap.toSpanSingleton_apply,
      modelFiberScale_smul_coordinateField I M p ρ] at hscaled
    convert hscaled using 1 <;> rfl
  refine ⟨{
    u₀ := u₀
    u₀_eq := rfl
    radius := radius
    radius_pos := hradius
    stateRadius := a
    fieldLipschitz := K
    flow := flow
    initial := hinitial
    continuousOn := hflowContinuous
    hasDerivWithinAt := hflowDeriv
    mem_stateBall := hflowMem
    stateBall_mem_chart := hstateBallChart
    coordinateField_lipschitz := hpl.lipschitzOnWith 0 (by
      simpa only [zero_sub, zero_add] using
        (show (0 : ℝ) ∈ Icc (-ε) ε from ⟨neg_nonpos.mpr hε.le, hε.le⟩))
  }⟩

/-- Two solutions through the same interior state agree on a closed interval
when one solution remains in an open region on which the autonomous vector
field is `C¹`. The competing solution needs no separate range hypothesis. -/
theorem coordinate_solution_unique_on_Icc_of_contDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {field : F → F} {domain : Set F} {a b t₀ : ℝ}
    {first second : ℝ → F}
    (hdomain : IsOpen domain) (hfield : ContDiffOn ℝ 1 field domain)
    (ht₀ : t₀ ∈ Ioo a b)
    (hfirst : ContinuousOn first (Icc a b))
    (hfirst' : ∀ time ∈ Ioo a b,
      HasDerivAt first (field (first time)) time)
    (hfirstMem : ∀ time ∈ Icc a b, first time ∈ domain)
    (hsecond : ContinuousOn second (Icc a b))
    (hsecond' : ∀ time ∈ Ioo a b,
      HasDerivAt second (field (second time)) time)
    (hinitial : first t₀ = second t₀) :
    Set.EqOn first second (Icc a b) := by
  have hlocal (time : ℝ) (htime : time ∈ Ioo a b)
      (heq : first time = second time) : first =ᶠ[𝓝 time] second := by
    have hfieldAt : ContDiffAt ℝ 1 field (first time) :=
      (hfield (first time) (hfirstMem time (Ioo_subset_Icc_self htime))).contDiffAt
        (hdomain.mem_nhds (hfirstMem time (Ioo_subset_Icc_self htime)))
    obtain ⟨K, localDomain, hlocalDomain, hlipschitz⟩ :=
      hfieldAt.exists_lipschitzOnWith
    apply ODE_solution_unique_of_eventually (.of_forall fun _ => hlipschitz)
    · filter_upwards [Ioo_mem_nhds htime.1 htime.2,
        ((hfirst.continuousAt (Icc_mem_nhds htime.1 htime.2)).preimage_mem_nhds
          hlocalDomain)] with nearby hnearby hnearbyDomain
      exact ⟨hfirst' nearby hnearby, hnearbyDomain⟩
    · filter_upwards [Ioo_mem_nhds htime.1 htime.2,
        ((hsecond.continuousAt (Icc_mem_nhds htime.1 htime.2)).preimage_mem_nhds
          (heq ▸ hlocalDomain))] with nearby hnearby hnearbyDomain
      exact ⟨hsecond' nearby hnearby, hnearbyDomain⟩
    · exact heq
  have hinterior : Set.EqOn first second (Ioo a b) := by
    let equalSet : Set ℝ := {time | first time = second time} ∩ Ioo a b
    suffices hsubset : Ioo a b ⊆ equalSet by
      intro time htime
      exact (hsubset htime).1
    apply isPreconnected_Ioo.subset_of_closure_inter_subset
      (s := Ioo a b) (u := equalSet)
    · rw [isOpen_iff_mem_nhds]
      intro time htime
      exact Filter.inter_mem (hlocal time htime.2 htime.1)
        (Ioo_mem_nhds htime.2.1 htime.2.2)
    · exact ⟨t₀, ht₀, hinitial, ht₀⟩
    · change closure ({time | first time = second time} ∩ Ioo a b) ∩ Ioo a b ⊆
        {time | first time = second time} ∩ Ioo a b
      rw [inter_comm, ← Subtype.image_preimage_val,
        inter_comm, ← Subtype.image_preimage_val,
        image_subset_image_iff Subtype.val_injective, preimage_setOf_eq]
      intro time htime
      replace htime : (time : ℝ) ∈ closure _ := htime
      rw [← closure_subtype] at htime
      revert htime time
      apply IsClosed.closure_subset (isClosed_eq _ _)
      · rw [continuous_iff_continuousAt]
        rintro ⟨time, htime⟩
        exact (hfirst.continuousAt (Icc_mem_nhds htime.1 htime.2)).comp
          continuousAt_subtype_val
      · rw [continuous_iff_continuousAt]
        rintro ⟨time, htime⟩
        exact (hsecond.continuousAt (Icc_mem_nhds htime.1 htime.2)).comp
          continuousAt_subtype_val
  let equalSet : Set ℝ := {time | first time = second time} ∩ Icc a b
  have hclosed : closure equalSet ∩ Icc a b ⊆ equalSet := by
    change closure ({time | first time = second time} ∩ Icc a b) ∩ Icc a b ⊆
      {time | first time = second time} ∩ Icc a b
    rw [inter_comm, ← Subtype.image_preimage_val,
      inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_setOf_eq]
    intro time htime
    replace htime : (time : ℝ) ∈ closure _ := htime
    rw [← closure_subtype] at htime
    revert htime time
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      intro time
      exact (continuousOn_iff_continuous_restrict.mp hfirst).continuousAt
    · rw [continuous_iff_continuousAt]
      intro time
      exact (continuousOn_iff_continuous_restrict.mp hsecond).continuousAt
  intro time htime
  have hab : a ≠ b := ne_of_lt (ht₀.1.trans ht₀.2)
  have htimeClosure : time ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab]
    exact htime
  have hinteriorSubset : Ioo a b ⊆ equalSet := by
    intro nearby hnearby
    exact ⟨hinterior hnearby, Ioo_subset_Icc_self hnearby⟩
  exact (hclosed ⟨closure_mono hinteriorSubset htimeClosure, htime⟩).1

/-- The chosen time-one flow is the unique coordinate solution in the chart
domain. No externally supplied Picard-ball range certificate is needed. -/
theorem timeOneFlowNearZero_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p)
    (w : E) (hw : ‖w‖ < package.radius)
    (candidate : ℝ → E × E)
    (hcandidateInitial : candidate 0 = (package.u₀, w))
    (hcandidateContinuous : ContinuousOn candidate (Icc (-1 : ℝ) 1))
    (hcandidateDeriv : ∀ time ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt candidate
        (GeodesicODE.coordinateField I M p (candidate time))
        (Icc (-1 : ℝ) 1) time) :
    Set.EqOn (package.flow w) candidate (Icc (-1 : ℝ) 1) := by
  apply coordinate_solution_unique_on_Icc_of_contDiffOn
    (domain := (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (field := GeodesicODE.coordinateField I M p) (t₀ := 0)
  · exact (isOpen_extChartAt_target p).prod isOpen_univ
  · exact GeodesicODE.coordinateField_contDiffOn I M p
  · norm_num
  · exact package.continuousOn w hw
  · intro time htime
    exact (package.hasDerivWithinAt w hw time (Ioo_subset_Icc_self htime)).hasDerivAt
      (Icc_mem_nhds htime.1 htime.2)
  · intro time htime
    exact package.stateBall_mem_chart (package.mem_stateBall w hw time htime)
  · exact hcandidateContinuous
  · intro time htime
    exact (hcandidateDeriv time (Ioo_subset_Icc_self htime)).hasDerivAt
      (Icc_mem_nhds htime.1 htime.2)
  · rw [package.initial w hw, hcandidateInitial]

private theorem timeOneFlow_state_dist_le_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p)
    (w : E) (hw : ‖w‖ < package.radius) (time : ℝ)
    (htime : time ∈ Icc (0 : ℝ) 1) :
    dist (package.flow w time) (package.u₀, 0) ≤
      ‖w‖ * Real.exp ((package.fieldLipschitz : ℝ) * time) := by
  let constantState : ℝ → E × E := fun _ => (package.u₀, 0)
  have hinterval : Icc (0 : ℝ) time ⊆ Icc (-1 : ℝ) 1 := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2, htime.2]
  have hflowContinuous : ContinuousOn (package.flow w) (Icc (0 : ℝ) time) :=
    (package.continuousOn w hw).mono hinterval
  have hflowDeriv : ∀ s ∈ Ico (0 : ℝ) time,
      HasDerivWithinAt (package.flow w)
        (GeodesicODE.coordinateField I M p (package.flow w s)) (Ici s) s := by
    intro s hs
    have hsInterior : s ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> linarith [hs.1, hs.2, htime.2]
    exact (package.hasDerivWithinAt w hw s (Ioo_subset_Icc_self hsInterior)).hasDerivAt
      (Icc_mem_nhds hsInterior.1 hsInterior.2) |>.hasDerivWithinAt
  have hconstantDeriv : ∀ s ∈ Ico (0 : ℝ) time,
      HasDerivWithinAt constantState
        (GeodesicODE.coordinateField I M p (constantState s)) (Ici s) s := by
    intro s hs
    have hconst : HasDerivWithinAt (fun _ : ℝ => (package.u₀, (0 : E))) 0
        (Ici s) s :=
      (hasDerivAt_const s (package.u₀, (0 : E))).hasDerivWithinAt
    convert hconst using 1
    simp [constantState, GeodesicODE.coordinateField]
  have hcenterMem : (package.u₀, (0 : E)) ∈
      closedBall (package.u₀, 0) package.stateRadius :=
    mem_closedBall_self package.stateRadius.coe_nonneg
  have hresult := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => GeodesicODE.coordinateField I M p)
    (s := fun _ => closedBall (package.u₀, 0) package.stateRadius)
    (K := package.fieldLipschitz) (f := package.flow w) (g := constantState)
    (a := 0) (b := time) (δ := ‖w‖)
    (fun _ _ => package.coordinateField_lipschitz)
    hflowContinuous hflowDeriv
    (fun s hs => package.mem_stateBall w hw s (hinterval (Ico_subset_Icc_self hs)))
    continuousOn_const hconstantDeriv (fun _ _ => hcenterMem) ?_ time
      ⟨htime.1, le_rfl⟩
  · simpa only [sub_zero] using hresult
  · rw [package.initial w hw]
    simp [constantState, Prod.dist_eq]

/-- The selected orbit with zero initial velocity is the constant state at
time one, so the coordinate endpoint map sends zero to zero. -/
theorem timeOneFlow_endpoint_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p) :
    package.endpoint I M p 0 = 0 := by
  have hdist := timeOneFlow_state_dist_le_zero I M p package 0
    (by simpa using package.radius_pos) 1 (by norm_num)
  have hdistZero : dist (package.flow 0 1) (package.u₀, 0) ≤ 0 := by
    simpa using hdist
  have hstate : package.flow 0 1 = (package.u₀, 0) :=
    dist_eq_zero.mp (le_antisymm hdistZero dist_nonneg)
  simp [TimeOneFlowPackage.endpoint, hstate]

private theorem timeOneFlow_velocity_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p)
    (w : E) (hw : ‖w‖ < package.radius) (time : ℝ)
    (htime : time ∈ Icc (0 : ℝ) 1) :
    ‖(package.flow w time).2‖ ≤
      ‖w‖ * Real.exp ((package.fieldLipschitz : ℝ) * time) := by
  calc
    ‖(package.flow w time).2‖ ≤
        dist (package.flow w time) (package.u₀, 0) := by
      rw [Prod.dist_eq, dist_zero_right]
      exact le_max_right _ _
    _ ≤ _ := timeOneFlow_state_dist_le_zero I M p package w hw time htime

private theorem timeOneFlow_state_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p)
    (w z : E) (hw : ‖w‖ < package.radius) (hz : ‖z‖ < package.radius)
    (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
    dist (package.flow w time) (package.flow z time) ≤
      ‖w - z‖ * Real.exp ((package.fieldLipschitz : ℝ) * time) := by
  have hinterval : Icc (0 : ℝ) time ⊆ Icc (-1 : ℝ) 1 := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2, htime.2]⟩
  have hderiv (initial : E) (hinitial : ‖initial‖ < package.radius) :
      ∀ s ∈ Ico (0 : ℝ) time,
        HasDerivWithinAt (package.flow initial)
          (GeodesicODE.coordinateField I M p (package.flow initial s))
          (Ici s) s := by
    intro s hs
    have hsInterior : s ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> linarith [hs.1, hs.2, htime.2]
    exact (package.hasDerivWithinAt initial hinitial s
      (Ioo_subset_Icc_self hsInterior)).hasDerivAt
        (Icc_mem_nhds hsInterior.1 hsInterior.2) |>.hasDerivWithinAt
  have hresult := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => GeodesicODE.coordinateField I M p)
    (s := fun _ => closedBall (package.u₀, 0) package.stateRadius)
    (K := package.fieldLipschitz) (f := package.flow w) (g := package.flow z)
    (a := 0) (b := time) (δ := ‖w - z‖)
    (fun _ _ => package.coordinateField_lipschitz)
    ((package.continuousOn w hw).mono hinterval) (hderiv w hw)
    (fun s hs => package.mem_stateBall w hw s (hinterval (Ico_subset_Icc_self hs)))
    ((package.continuousOn z hz).mono hinterval) (hderiv z hz)
    (fun s hs => package.mem_stateBall z hz s (hinterval (Ico_subset_Icc_self hs)))
    ?_ time ⟨htime.1, le_rfl⟩
  · simpa only [sub_zero] using hresult
  · rw [package.initial w hw, package.initial z hz]
    simp [dist_eq_norm]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in

/-- The velocity component of the time-one flow changes only quadratically in
the initial velocity. -/
theorem exists_velocity_quadratic_estimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, ‖w‖ < package.radius →
      ∀ time ∈ Icc (0 : ℝ) 1,
        ‖(package.flow w time).2 - w‖ ≤ C * ‖w‖ ^ 2 := by
  let positionBall : Set E := closedBall package.u₀ package.stateRadius
  have hpositionBallChart : positionBall ⊆ (extChartAt I p).target := by
    intro u hu
    have hpair : (u, (0 : E)) ∈
        closedBall (package.u₀, 0) package.stateRadius := by
      rw [Metric.mem_closedBall] at hu ⊢
      simpa [positionBall, Prod.dist_eq] using hu
    exact (package.stateBall_mem_chart hpair).1
  have hchristoffelContDiff : ContDiffOn ℝ 1
      (GeodesicODE.christoffel I M p) positionBall :=
    (GeodesicODE.christoffel_contDiffOn I M p).mono hpositionBallChart
  have hpositionBallNonempty : positionBall.Nonempty :=
    ⟨package.u₀, mem_closedBall_self package.stateRadius.coe_nonneg⟩
  have hpositionBallCompact : IsCompact positionBall := by
    exact isCompact_closedBall package.u₀ package.stateRadius
  obtain ⟨christoffelLipschitz, hchristoffelLipschitz⟩ :=
    hchristoffelContDiff.exists_lipschitzOnWith (by norm_num)
      (convex_closedBall package.u₀ package.stateRadius) hpositionBallCompact
  let christoffelBound : ℝ :=
    christoffelLipschitz * package.stateRadius +
      ‖GeodesicODE.christoffel I M p package.u₀‖ + 1
  have hchristoffelBoundPos : 0 < christoffelBound := by
    dsimp [christoffelBound]
    positivity
  have hchristoffelBound (u : E) (hu : u ∈ positionBall) :
      ‖GeodesicODE.christoffel I M p u‖ ≤ christoffelBound := by
    have hcenter : package.u₀ ∈ positionBall :=
      mem_closedBall_self package.stateRadius.coe_nonneg
    calc
      ‖GeodesicODE.christoffel I M p u‖ =
          ‖(GeodesicODE.christoffel I M p u -
              GeodesicODE.christoffel I M p package.u₀) +
            GeodesicODE.christoffel I M p package.u₀‖ := by
        rw [sub_add_cancel]
      _ ≤
          ‖GeodesicODE.christoffel I M p u -
              GeodesicODE.christoffel I M p package.u₀‖ +
            ‖GeodesicODE.christoffel I M p package.u₀‖ :=
        @norm_add_le (E →L[ℝ] E →L[ℝ] E) _ _ _
      _ ≤ christoffelLipschitz * ‖u - package.u₀‖ +
            ‖GeodesicODE.christoffel I M p package.u₀‖ := by
        gcongr
        exact hchristoffelLipschitz.norm_sub_le hu hcenter
      _ ≤ christoffelLipschitz * package.stateRadius +
            ‖GeodesicODE.christoffel I M p package.u₀‖ := by
        gcongr
        have hu' : dist u package.u₀ ≤ package.stateRadius := by
          simpa only [positionBall, Metric.mem_closedBall] using hu
        simpa only [dist_eq_norm] using hu'
      _ ≤ christoffelBound := le_add_of_nonneg_right zero_le_one
  let growth : ℝ := Real.exp (package.fieldLipschitz : ℝ)
  have hgrowthPos : 0 < growth := Real.exp_pos _
  let C : ℝ := christoffelBound * growth ^ 2
  have hC : 0 < C := mul_pos hchristoffelBoundPos (sq_pos_of_pos hgrowthPos)
  refine ⟨C, hC, ?_⟩
  intro w hw time htime
  let acceleration : ℝ → E := fun s =>
    (GeodesicODE.coordinateField I M p (package.flow w s)).2
  have hIccSubset : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hvelocityDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => (package.flow w t).2) (acceleration s)
        (Icc (0 : ℝ) 1) s := by
    have hstateDeriv := (package.hasDerivWithinAt w hw s (hIccSubset hs)).mono hIccSubset
    have hprojected := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
      |>.comp_hasDerivWithinAt s hstateDeriv
    convert hprojected using 1 <;> rfl
  have hpositionMem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (package.flow w s).1 ∈ positionBall := by
    have hstate := package.mem_stateBall w hw s (hIccSubset hs)
    rw [Metric.mem_closedBall] at hstate ⊢
    exact (le_max_left _ _).trans (by simpa [Prod.dist_eq] using hstate)
  have hvelocityGrowth (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(package.flow w s).2‖ ≤ ‖w‖ * growth := by
    refine (timeOneFlow_velocity_norm_le I M p package w hw s hs).trans ?_
    gcongr
    exact Real.exp_le_exp.mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2
        package.fieldLipschitz.coe_nonneg)
  have haccelerationBound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖acceleration s‖ ≤ C * ‖w‖ ^ 2 := by
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    let Γ := GeodesicODE.christoffel I M p (package.flow w s).1
    have hΓ : ‖Γ‖ ≤ christoffelBound :=
      hchristoffelBound _ (hpositionMem s hsIcc)
    have hv := hvelocityGrowth s hsIcc
    calc
      ‖acceleration s‖ =
          ‖Γ (package.flow w s).2 (package.flow w s).2‖ := by
        simp [acceleration, Γ, GeodesicODE.coordinateField]
      _ ≤ ‖Γ‖ * ‖(package.flow w s).2‖ * ‖(package.flow w s).2‖ :=
        ContinuousLinearMap.le_opNorm₂ Γ _ _
      _ ≤ christoffelBound * (‖w‖ * growth) * (‖w‖ * growth) := by
        gcongr
      _ = C * ‖w‖ ^ 2 := by
        dsimp [C]
        ring
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment'
    hvelocityDeriv haccelerationBound time htime
  rw [package.initial w hw] at hmean
  simpa only [Prod.snd, sub_zero, mul_one] using hmean.trans (by
    exact mul_le_of_le_one_right (mul_nonneg hC.le (sq_nonneg ‖w‖))
      (by simpa only [sub_zero] using htime.2))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in

/-- The coordinate endpoint map has a strict two-point remainder controlled
by the sum of the two initial velocity norms. -/
theorem exists_endpoint_strict_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowPackage I M p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ r ≤ package.radius ∧
      ∀ w z, ‖w‖ < r → ‖z‖ < r →
        ‖(package.endpoint I M p w - package.endpoint I M p z) - (w - z)‖ ≤
          C * (‖w‖ + ‖z‖) * ‖w - z‖ := by
  let positionBall : Set E := closedBall package.u₀ package.stateRadius
  have hpositionBallChart : positionBall ⊆ (extChartAt I p).target := by
    intro u hu
    have hpair : (u, (0 : E)) ∈
        closedBall (package.u₀, 0) package.stateRadius := by
      rw [Metric.mem_closedBall] at hu ⊢
      simpa [positionBall, Prod.dist_eq] using hu
    exact (package.stateBall_mem_chart hpair).1
  have hchristoffelContDiff : ContDiffOn ℝ 1
      (GeodesicODE.christoffel I M p) positionBall :=
    (GeodesicODE.christoffel_contDiffOn I M p).mono hpositionBallChart
  have hpositionBallCompact : IsCompact positionBall := by
    exact isCompact_closedBall package.u₀ package.stateRadius
  obtain ⟨christoffelLipschitz, hchristoffelLipschitz⟩ :=
    hchristoffelContDiff.exists_lipschitzOnWith (by norm_num)
      (convex_closedBall package.u₀ package.stateRadius) hpositionBallCompact
  let christoffelBound : ℝ :=
    christoffelLipschitz * package.stateRadius +
      ‖GeodesicODE.christoffel I M p package.u₀‖ + 1
  have hchristoffelBoundPos : 0 < christoffelBound := by
    dsimp [christoffelBound]
    positivity
  have hchristoffelBound (u : E) (hu : u ∈ positionBall) :
      ‖GeodesicODE.christoffel I M p u‖ ≤ christoffelBound := by
    have hcenter : package.u₀ ∈ positionBall :=
      mem_closedBall_self package.stateRadius.coe_nonneg
    have hu' : ‖u - package.u₀‖ ≤ package.stateRadius := by
      have : dist u package.u₀ ≤ package.stateRadius := by
        simpa only [positionBall, Metric.mem_closedBall] using hu
      simpa only [dist_eq_norm] using this
    calc
      ‖GeodesicODE.christoffel I M p u‖ =
          ‖(GeodesicODE.christoffel I M p u -
              GeodesicODE.christoffel I M p package.u₀) +
            GeodesicODE.christoffel I M p package.u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖GeodesicODE.christoffel I M p u -
              GeodesicODE.christoffel I M p package.u₀‖ +
            ‖GeodesicODE.christoffel I M p package.u₀‖ :=
        @norm_add_le (E →L[ℝ] E →L[ℝ] E) _ _ _
      _ ≤ christoffelLipschitz * ‖u - package.u₀‖ +
            ‖GeodesicODE.christoffel I M p package.u₀‖ := by
        gcongr
        exact hchristoffelLipschitz.norm_sub_le hu hcenter
      _ ≤ christoffelLipschitz * package.stateRadius +
            ‖GeodesicODE.christoffel I M p package.u₀‖ := by gcongr
      _ ≤ christoffelBound := le_add_of_nonneg_right zero_le_one
  let growth : ℝ := Real.exp (package.fieldLipschitz : ℝ)
  have hgrowthPos : 0 < growth := Real.exp_pos _
  let r : ℝ := min package.radius 1
  have hr : 0 < r := lt_min package.radius_pos zero_lt_one
  have hrPackage : r ≤ package.radius := min_le_left _ _
  have hrOne : r ≤ 1 := min_le_right _ _
  let C : ℝ :=
    (christoffelLipschitz : ℝ) * growth ^ 3 +
      2 * christoffelBound * growth ^ 2 + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨r, C, hr, hC, hrPackage, ?_⟩
  intro w z hw hz
  have hwPackage : ‖w‖ < package.radius := hw.trans_le hrPackage
  have hzPackage : ‖z‖ < package.radius := hz.trans_le hrPackage
  have hwOne : ‖w‖ ≤ 1 := (hw.trans_le hrOne).le
  have hzOne : ‖z‖ ≤ 1 := (hz.trans_le hrOne).le
  have hIccSubset : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hpositionMem (initial : E) (hinitial : ‖initial‖ < package.radius)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (package.flow initial s).1 ∈ positionBall := by
    have hstate := package.mem_stateBall initial hinitial s (hIccSubset hs)
    rw [Metric.mem_closedBall] at hstate ⊢
    exact (le_max_left _ _).trans (by simpa [Prod.dist_eq] using hstate)
  have hgrowth (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Real.exp ((package.fieldLipschitz : ℝ) * s) ≤ growth := by
    exact Real.exp_le_exp.mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2
        package.fieldLipschitz.coe_nonneg)
  have hstateDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      dist (package.flow w s) (package.flow z s) ≤ ‖w - z‖ * growth :=
    (timeOneFlow_state_dist_le I M p package w z hwPackage hzPackage s hs).trans
      (mul_le_mul_of_nonneg_left (hgrowth s hs) (norm_nonneg _))
  have hpositionDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(package.flow w s).1 - (package.flow z s).1‖ ≤ ‖w - z‖ * growth := by
    calc
      ‖(package.flow w s).1 - (package.flow z s).1‖ =
          dist (package.flow w s).1 (package.flow z s).1 := by rw [dist_eq_norm]
      _ ≤ dist (package.flow w s) (package.flow z s) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ ≤ _ := hstateDiff s hs
  have hvelocityDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(package.flow w s).2 - (package.flow z s).2‖ ≤ ‖w - z‖ * growth := by
    calc
      ‖(package.flow w s).2 - (package.flow z s).2‖ =
          dist (package.flow w s).2 (package.flow z s).2 := by rw [dist_eq_norm]
      _ ≤ dist (package.flow w s) (package.flow z s) := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      _ ≤ _ := hstateDiff s hs
  have hvelocityNorm (initial : E) (hinitial : ‖initial‖ < package.radius)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(package.flow initial s).2‖ ≤ ‖initial‖ * growth :=
    (timeOneFlow_velocity_norm_le I M p package initial hinitial s hs).trans
      (mul_le_mul_of_nonneg_left (hgrowth s hs) (norm_nonneg _))
  let acceleration (initial : E) (s : ℝ) : E :=
    (GeodesicODE.coordinateField I M p (package.flow initial s)).2
  have haccelerationDiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖acceleration w s - acceleration z s‖ ≤
        C * (‖w‖ + ‖z‖) * ‖w - z‖ := by
    let Γw := GeodesicODE.christoffel I M p (package.flow w s).1
    let Γz := GeodesicODE.christoffel I M p (package.flow z s).1
    let vw := (package.flow w s).2
    let vz := (package.flow z s).2
    have hΓdiff : ‖Γw - Γz‖ ≤
        christoffelLipschitz * (‖w - z‖ * growth) := by
      refine (hchristoffelLipschitz.norm_sub_le
        (hpositionMem w hwPackage s hs) (hpositionMem z hzPackage s hs)).trans ?_
      gcongr
      exact hpositionDiff s hs
    have hΓz : ‖Γz‖ ≤ christoffelBound :=
      hchristoffelBound _ (hpositionMem z hzPackage s hs)
    have hvw : ‖vw‖ ≤ ‖w‖ * growth := hvelocityNorm w hwPackage s hs
    have hvz : ‖vz‖ ≤ ‖z‖ * growth := hvelocityNorm z hzPackage s hs
    have hvdiff : ‖vw - vz‖ ≤ ‖w - z‖ * growth := hvelocityDiff s hs
    have hdiag := bilinear_diagonal_sub_norm_le Γw Γz vw vz
    have htermOne : ‖Γw - Γz‖ * ‖vw‖ * ‖vw‖ ≤
        (christoffelLipschitz : ℝ) * growth ^ 3 *
          (‖w‖ + ‖z‖) * ‖w - z‖ := by
      calc
        _ ≤ ((christoffelLipschitz : ℝ) * (‖w - z‖ * growth)) *
              (‖w‖ * growth) * (‖w‖ * growth) := by gcongr
        _ = (christoffelLipschitz : ℝ) * growth ^ 3 * ‖w‖ ^ 2 * ‖w - z‖ := by ring
        _ ≤ (christoffelLipschitz : ℝ) * growth ^ 3 *
              (‖w‖ + ‖z‖) * ‖w - z‖ := by
          gcongr
          calc
            ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
            _ ≤ ‖w‖ + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have htermTwo : ‖Γz‖ * ‖vw - vz‖ * ‖vw‖ ≤
        christoffelBound * growth ^ 2 * (‖w‖ + ‖z‖) * ‖w - z‖ := by
      calc
        _ ≤ christoffelBound * (‖w - z‖ * growth) * (‖w‖ * growth) := by gcongr
        _ = christoffelBound * growth ^ 2 * ‖w‖ * ‖w - z‖ := by ring
        _ ≤ christoffelBound * growth ^ 2 * (‖w‖ + ‖z‖) * ‖w - z‖ := by
          gcongr
          exact le_add_of_nonneg_right (norm_nonneg z)
    have htermThree : ‖Γz‖ * ‖vz‖ * ‖vw - vz‖ ≤
        christoffelBound * growth ^ 2 * (‖w‖ + ‖z‖) * ‖w - z‖ := by
      calc
        _ ≤ christoffelBound * (‖z‖ * growth) * (‖w - z‖ * growth) := by gcongr
        _ = christoffelBound * growth ^ 2 * ‖z‖ * ‖w - z‖ := by ring
        _ ≤ christoffelBound * growth ^ 2 * (‖w‖ + ‖z‖) * ‖w - z‖ := by
          gcongr
          exact le_add_of_nonneg_left (norm_nonneg w)
    have hsum := hdiag.trans (add_le_add (add_le_add htermOne htermTwo) htermThree)
    have hraw : ‖Γw vw vw - Γz vz vz‖ ≤
        C * (‖w‖ + ‖z‖) * ‖w - z‖ := hsum.trans (by
      let Q : ℝ := (‖w‖ + ‖z‖) * ‖w - z‖
      calc
        (christoffelLipschitz : ℝ) * growth ^ 3 * (‖w‖ + ‖z‖) * ‖w - z‖ +
              christoffelBound * growth ^ 2 * (‖w‖ + ‖z‖) * ‖w - z‖ +
              christoffelBound * growth ^ 2 * (‖w‖ + ‖z‖) * ‖w - z‖ =
            ((christoffelLipschitz : ℝ) * growth ^ 3 +
              2 * christoffelBound * growth ^ 2) * Q := by
                dsimp [Q]
                ring
        _ ≤ ((christoffelLipschitz : ℝ) * growth ^ 3 +
              2 * christoffelBound * growth ^ 2 + 1) * Q := by
                apply mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_right zero_le_one)
                dsimp [Q]
                positivity
        _ = C * (‖w‖ + ‖z‖) * ‖w - z‖ := by
              dsimp [C, Q]
              ring)
    calc
      ‖acceleration w s - acceleration z s‖ = ‖Γw vw vw - Γz vz vz‖ := by
        have heq : acceleration w s - acceleration z s =
            -(Γw vw vw - Γz vz vz) := by
          simp [acceleration, Γw, Γz, vw, vz, GeodesicODE.coordinateField]
          abel
        rw [heq, norm_neg]
      _ ≤ _ := hraw
  have hvelocityDeriv (initial : E) (hinitial : ‖initial‖ < package.radius)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => (package.flow initial t).2) (acceleration initial s)
        (Icc (0 : ℝ) 1) s := by
    have hstateDeriv :=
      (package.hasDerivWithinAt initial hinitial s (hIccSubset hs)).mono hIccSubset
    have hprojected := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
      |>.comp_hasDerivWithinAt s hstateDeriv
    convert hprojected using 1 <;> rfl
  let velocityRemainder : ℝ → E := fun s =>
    ((package.flow w s).2 - (package.flow z s).2) - (w - z)
  have hvelocityRemainderDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt velocityRemainder (acceleration w s - acceleration z s)
        (Icc (0 : ℝ) 1) s := by
    exact ((hvelocityDeriv w hwPackage s hs).sub
      (hvelocityDeriv z hzPackage s hs)).sub_const (w - z)
  have hvelocityRemainderZero : velocityRemainder 0 = 0 := by
    simp only [velocityRemainder, package.initial w hwPackage,
      package.initial z hzPackage]
    abel
  have hvelocityRemainderBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖velocityRemainder s‖ ≤ C * (‖w‖ + ‖z‖) * ‖w - z‖ := by
    have hmean := norm_image_sub_le_of_norm_deriv_le_segment'
      hvelocityRemainderDeriv
      (fun t ht => haccelerationDiff t (Ico_subset_Icc_self ht)) s hs
    rw [hvelocityRemainderZero, sub_zero] at hmean
    exact hmean.trans (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hC.le (add_nonneg (norm_nonneg w) (norm_nonneg z)))
        (norm_nonneg (w - z))) (by simpa only [sub_zero] using hs.2))
  let positionRemainder : ℝ → E := fun s =>
    ((package.flow w s).1 - (package.flow z s).1) - s • (w - z)
  have hpositionDeriv (initial : E) (hinitial : ‖initial‖ < package.radius)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => (package.flow initial t).1)
        (package.flow initial s).2 (Icc (0 : ℝ) 1) s := by
    have hstateDeriv :=
      (package.hasDerivWithinAt initial hinitial s (hIccSubset hs)).mono hIccSubset
    have hprojected := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
      |>.comp_hasDerivWithinAt s hstateDeriv
    convert hprojected using 1 <;> rfl
  have hpositionRemainderDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt positionRemainder (velocityRemainder s)
        (Icc (0 : ℝ) 1) s := by
    have hlinear : HasDerivWithinAt (fun t : ℝ => t • (w - z)) (w - z)
        (Icc (0 : ℝ) 1) s := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id s).smul_const (w - z)).hasDerivWithinAt
    exact ((hpositionDeriv w hwPackage s hs).sub
      (hpositionDeriv z hzPackage s hs)).sub hlinear
  have hpositionRemainderZero : positionRemainder 0 = 0 := by
    simp only [positionRemainder, package.initial w hwPackage,
      package.initial z hzPackage, zero_smul]
    abel
  have hpositionMean := norm_image_sub_le_of_norm_deriv_le_segment_01'
    hpositionRemainderDeriv
    (fun s hs => hvelocityRemainderBound s (Ico_subset_Icc_self hs))
  rw [hpositionRemainderZero, sub_zero] at hpositionMean
  have heq :
      (package.endpoint I M p w - package.endpoint I M p z) - (w - z) =
        positionRemainder 1 := by
    simp only [TimeOneFlowPackage.endpoint, positionRemainder, one_smul]
    abel
  rw [heq]
  exact hpositionMean

structure TimeOneFlowEstimatePackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) where
  flowPackage : TimeOneFlowPackage I M p
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ flowPackage.radius
  C : ℝ
  C_pos : 0 < C
  velocity_estimate : ∀ w, ‖w‖ < radius → ∀ time ∈ Icc (0 : ℝ) 1,
    ‖(flowPackage.flow w time).2 - w‖ ≤ C * ‖w‖ ^ 2
  endpoint_estimate : ∀ w z, ‖w‖ < radius → ‖z‖ < radius →
    ‖(flowPackage.endpoint I M p w - flowPackage.endpoint I M p z) - (w - z)‖ ≤
      C * (‖w‖ + ‖z‖) * ‖w - z‖

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in

/-- A single chosen time-one flow, radius, and positive constant satisfying
both the quadratic velocity and strict endpoint estimates. -/
theorem timeOneFlowNearZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (TimeOneFlowEstimatePackage I M p) := by
  obtain ⟨flowPackage⟩ := exists_timeOneFlowCore I M p
  obtain ⟨velocityC, hvelocityC, hvelocity⟩ :=
    exists_velocity_quadratic_estimate I M p flowPackage
  obtain ⟨endpointRadius, endpointC, hendpointRadius, hendpointC,
      hendpointRadiusLe, hendpoint⟩ :=
    exists_endpoint_strict_remainder I M p flowPackage
  let C : ℝ := max velocityC endpointC
  have hC : 0 < C := hvelocityC.trans_le (le_max_left _ _)
  refine ⟨{
    flowPackage := flowPackage
    radius := endpointRadius
    radius_pos := hendpointRadius
    radius_le := hendpointRadiusLe
    C := C
    C_pos := hC
    velocity_estimate := ?_
    endpoint_estimate := ?_
  }⟩
  · intro w hw time htime
    refine (hvelocity w (hw.trans_le hendpointRadiusLe) time htime).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left velocityC endpointC) (sq_nonneg ‖w‖)
  · intro w z hw hz
    refine (hendpoint w z hw hz).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right velocityC endpointC)
        (add_nonneg (norm_nonneg w) (norm_nonneg z))) (norm_nonneg (w - z))

/-- The quadratic velocity estimate for the same constants and flow exported
by `timeOneFlowNearZero`. -/
theorem velocity_quadratic_estimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowEstimatePackage I M p) :
    ∀ w, ‖w‖ < package.radius → ∀ time ∈ Icc (0 : ℝ) 1,
      ‖(package.flowPackage.flow w time).2 - w‖ ≤ package.C * ‖w‖ ^ 2 :=
  package.velocity_estimate

/-- The strict endpoint remainder estimate for those same witnesses. -/
theorem endpoint_strict_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowEstimatePackage I M p) :
    ∀ w z, ‖w‖ < package.radius → ‖z‖ < package.radius →
      ‖(package.flowPackage.endpoint I M p w -
          package.flowPackage.endpoint I M p z) - (w - z)‖ ≤
        package.C * (‖w‖ + ‖z‖) * ‖w - z‖ :=
  package.endpoint_estimate

end Submission.GeodesicFlow
