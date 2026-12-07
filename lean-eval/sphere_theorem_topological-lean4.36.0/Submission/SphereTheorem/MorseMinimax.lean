import Submission.SphereTheorem.PolygonHomotopy
import Submission.SphereTheorem.MountainPass
import Submission.SphereTheorem.EnergyMinimax

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

namespace MorseMinimax

open AlternatingBasedBrokenLoop
open AbstractMountainPass
open Submission.SphereTheorem.FillingSampling
open PolygonHomotopy.FillingSampling

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem vertexDataEnergy_nonnegative {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) :
    0 ≤ GlobalEnergyReplacement.vertexDataEnergy vertices := by
  unfold GlobalEnergyReplacement.vertexDataEnergy
    GlobalEnergyReplacement.vertexDataSquaredLength
  positivity

noncomputable def radialEnergyFamily
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period)
    (radius edgeBound : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound) :
    OneParameterFamily
      (GlobalReplacement.fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound)
      (GlobalReplacement.replacementCycleVertices
        (I := I) radius hradius hglobal :
          VertexData (M := M) (pairCount + 1) →
            VertexData (M := M) (pairCount + 1))
      (GlobalEnergyReplacement.vertexDataEnergy (M := M) :
        VertexData (M := M) (pairCount + 1) → ℝ) := by
  let compactSet :=
    GlobalReplacement.fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  let replacement :
      VertexData (M := M) (pairCount + 1) →
        VertexData (M := M) (pairCount + 1) :=
    GlobalReplacement.replacementCycleVertices
      (I := I) radius hradius hglobal
  let energy : VertexData (M := M) (pairCount + 1) → ℝ :=
    GlobalEnergyReplacement.vertexDataEnergy (M := M)
  let initial :=
    geodesicVertexData pairCount p velocity period
  have hmaps : MapsTo replacement compactSet compactSet :=
    GlobalReplacement.replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousReplacement : ContinuousOn replacement compactSet :=
    GlobalReplacement.continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousEnergy : ContinuousOn energy compactSet :=
    (GlobalEnergyReplacement.continuous_vertexDataEnergy
      (M := M) (pairCount + 1)).continuousOn
  have hedgeRadius : edgeBound ≤ radius := by linarith
  have hfix : replacement initial = initial := by
    exact replacementCycleVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod.le
        hradius hglobal (hsegment.trans hedgeRadius)
  exact EndpointSweep.oneParameterFamily
    hcontinuousReplacement hcontinuousEnergy hmaps hfix
      (fun vertices _ => vertexDataEnergy_nonnegative vertices)
      (fun vertices hvertices =>
        GlobalEnergyReplacement.replacementCycleVertices_energy_le_of_fine
          (I := I) radius edgeBound hradius hglobal htwo
            vertices hvertices.2)

omit [CompleteSpace E] [Nonempty M] in
theorem exists_energyCritical_replacement_localization
    {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    {level : ℝ} {neighborhood : Set (VertexData (M := M) (pairCount + 1))}
    (hneighborhood : IsOpen neighborhood)
    (hcriticalNeighborhood :
      ∀ vertices ∈
          GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) base edgeBound,
        GlobalEnergyReplacement.IsEnergyCycleCritical
            (I := I) radius hradius hglobal vertices →
        GlobalEnergyReplacement.vertexDataEnergy vertices = level →
        vertices ∈ neighborhood) :
    ∃ epsilon > 0,
      ∀ vertices ∈
          GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) base edgeBound,
        GlobalEnergyReplacement.vertexDataEnergy vertices <
            level + epsilon →
        level ≤
          GlobalEnergyReplacement.vertexDataEnergy
            (GlobalReplacement.replacementCycleVertices
              (I := I) radius hradius hglobal vertices) →
        GlobalReplacement.replacementCycleVertices
            (I := I) radius hradius hglobal vertices ∈ neighborhood := by
  apply OneParameterFamily.exists_replacement_localization
    (GlobalReplacement.isCompact_fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound)
    (GlobalReplacement.continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo)
    ((GlobalEnergyReplacement.continuous_vertexDataEnergy
      (M := M) (pairCount + 1)).continuousOn)
    (GlobalReplacement.replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo)
  · intro vertices hvertices
    exact
      GlobalEnergyReplacement.replacementCycleVertices_energy_le_of_fine
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hvertices.2
  · intro vertices hvertices
    exact
      GlobalEnergyReplacement.isEnergyCycleCritical_iff_replacement_energy_eq
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hvertices.2
  · intro vertices hvertices hcritical
    exact hcritical.replacementCycleVertices_eq
      (I := I) radius edgeBound hradius hglobal htwo hvertices.2
  · exact hneighborhood
  · exact hcriticalNeighborhood

structure RadialEnergySweepData
    (base p : M) (velocity : TangentSpace I p)
    (period : ℝ) (hperiod : 0 < period)
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius) where
  pairCount : ℕ
  segment :
    period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound
  sweep :
    (radialEnergyFamily
      (I := I) base p velocity period hperiod radius edgeBound
        hradius hglobal htwo segment).Sweep

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem radialEnergyFamily_width_lower
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (radius edgeBound : ℝ)
    (hradius : 0 < radius) (hedgeBound : 0 < edgeBound)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound)
    (sweep :
      (radialEnergyFamily
        (I := I) base p velocity period hperiod radius edgeBound
          hradius hglobal htwo hsegment).Sweep) :
    Real.pi ^ 2 / 2 ≤
      (radialEnergyFamily
        (I := I) base p velocity period hperiod radius edgeBound
          hradius hglobal htwo hsegment).width sweep := by
  let family :=
    radialEnergyFamily
      (I := I) base p velocity period hperiod radius edgeBound
        hradius hglobal htwo hsegment
  let vertices := sweep.toFun
  have hverticesContinuous : Continuous vertices :=
    sweep.continuous_toFun
  have hverticesMem : ∀ parameter,
      vertices parameter ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound :=
    sweep.mem_compactSet
  let chainFamily :=
    basedAlternatingContinuousFamilyData
      (M := M) pairCount base edgeBound vertices
        hverticesContinuous
        (fun parameter => (hverticesMem parameter).1)
        (fun parameter => (hverticesMem parameter).2)
  have hverticesInitial :
      vertices 0 = geodesicVertexData pairCount p velocity period :=
    sweep.source_eq
  have hedgeRadius : edgeBound ≤ radius := by linarith
  have hedgeRadiusStrict : edgeBound < radius := by linarith
  have hedgeGlobal :
      edgeBound < globalInjectivityRadius (I := I) (M := M) :=
    hedgeRadiusStrict.trans hglobal
  let radial :=
    chainFamily.geodesicInitialRadialData
      (I := I) p velocity period hperiod.le hbase hclosed
        hedgeBound hedgeGlobal hedgeBound hsegment hverticesInitial
  have hterminalEnergy :
      GlobalEnergyReplacement.vertexDataEnergy (vertices 1) = 0 :=
    sweep.target_energy_eq_zero
  have hterminalLengthNonnegative :
      0 ≤ vertexDataLength (vertices 1) := by
    unfold vertexDataLength
    exact Finset.sum_nonneg fun _ _ =>
      add_nonneg dist_nonneg dist_nonneg
  have hterminalLength :
      vertexDataLength (vertices 1) = 0 := by
    have hbound :=
      GlobalEnergyReplacement.half_length_sq_le_energy (vertices 1)
    rw [hterminalEnergy] at hbound
    nlinarith
  have hchainTerminal : (chainFamily.family.chain 1).length = 0 := by
    rw [chainFamily.chain_length]
    exact hterminalLength
  obtain ⟨parameter, hlength⟩ :=
    exists_pi_le_length_of_radial_polygon_sweep
      (I := I) (M := M) cov htor hmet hpinch
        base p velocity period hperiod hvelocity hbase hclosed
        edgeBound edgeBound hedgeBound hedgeGlobal hedgeBound
        vertices chainFamily radial hchainTerminal
  have hlengthNonnegative :
      0 ≤ vertexDataLength (vertices parameter) := by
    unfold vertexDataLength
    exact Finset.sum_nonneg fun _ _ =>
      add_nonneg dist_nonneg dist_nonneg
  calc
    Real.pi ^ 2 / 2 ≤
        vertexDataLength (vertices parameter) ^ 2 / 2 := by
      nlinarith [Real.pi_pos]
    _ ≤ GlobalEnergyReplacement.vertexDataEnergy (vertices parameter) :=
      GlobalEnergyReplacement.half_length_sq_le_energy _
    _ ≤ family.width sweep := by
      exact family.isMaximum sweep parameter

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem radialEnergyFamily_criticalLevelLowerLinkSplicing
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period)
    (radius edgeBound : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound)
    (initialSweep :
      (radialEnergyFamily
        (I := I) base p velocity period hperiod radius edgeBound
          hradius hglobal htwo hsegment).Sweep)
    (hinitialLower :
      geodesicVertexData pairCount p velocity period ∈
        OneParameterFamily.strictLowerSet
          (GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) base edgeBound)
          (GlobalEnergyReplacement.vertexDataEnergy (M := M))
          (sInf
            (Set.range
              (radialEnergyFamily
                (I := I) base p velocity period hperiod radius edgeBound
                  hradius hglobal htwo hsegment).width)))
    (hlevelPositive :
      0 <
        sInf
          (Set.range
            (radialEnergyFamily
              (I := I) base p velocity period hperiod radius edgeBound
                hradius hglobal htwo hsegment).width)) :
    let family :=
      radialEnergyFamily
        (I := I) base p velocity period hperiod radius edgeBound
          hradius hglobal htwo hsegment
    OneParameterFamily.CriticalLevelLowerLinkSplicing
      family
      (GlobalEnergyReplacement.IsEnergyCycleCritical
        (I := I) radius hradius hglobal)
      (sInf (Set.range family.width)) := by
  let compactSet :=
    GlobalReplacement.fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  let replacement :
      VertexData (M := M) (pairCount + 1) →
        VertexData (M := M) (pairCount + 1) :=
    GlobalReplacement.replacementCycleVertices
      (I := I) radius hradius hglobal
  let energy : VertexData (M := M) (pairCount + 1) → ℝ :=
    GlobalEnergyReplacement.vertexDataEnergy
  let family :=
    radialEnergyFamily
      (I := I) base p velocity period hperiod radius edgeBound
        hradius hglobal htwo hsegment
  letI : Nonempty family.Sweep := ⟨initialSweep⟩
  letI : Nonempty
      (EndpointSweep compactSet energy
        (geodesicVertexData pairCount p velocity period)) :=
    ⟨initialSweep⟩
  have hcompact : IsCompact compactSet :=
    GlobalReplacement.isCompact_fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  have hmaps : MapsTo replacement compactSet compactSet :=
    GlobalReplacement.replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousReplacement : ContinuousOn replacement compactSet :=
    GlobalReplacement.continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousEnergy : ContinuousOn energy compactSet :=
    (GlobalEnergyReplacement.continuous_vertexDataEnergy
      (M := M) (pairCount + 1)).continuousOn
  have hfixInitial :
      replacement (geodesicVertexData pairCount p velocity period) =
        geodesicVertexData pairCount p velocity period :=
    have hedgeNonnegative : 0 ≤ edgeBound := by
      have hleft :
          0 ≤ period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
        positivity
      exact hleft.trans hsegment
    have hedgeRadius : edgeBound ≤ radius := by
      linarith
    replacementCycleVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod.le
        hradius hglobal (hsegment.trans hedgeRadius)
  have hnonnegative : ∀ vertices ∈ compactSet, 0 ≤ energy vertices :=
    fun vertices _ => vertexDataEnergy_nonnegative vertices
  have hnonincreasing : ∀ vertices ∈ compactSet,
      energy (replacement vertices) ≤ energy vertices := by
    intro vertices hvertices
    exact
      GlobalEnergyReplacement.replacementCycleVertices_energy_le_of_fine
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hvertices.2
  have hcritical : ∀ vertices ∈ compactSet,
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ↔
        energy (replacement vertices) = energy vertices := by
    intro vertices hvertices
    exact
      GlobalEnergyReplacement.isEnergyCycleCritical_iff_replacement_energy_eq
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hvertices.2
  have hfixCritical : ∀ vertices ∈ compactSet,
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices →
        replacement vertices = vertices := by
    intro vertices hvertices hverticesCritical
    exact hverticesCritical.replacementCycleVertices_eq
      (I := I) radius edgeBound hradius hglobal htwo hvertices.2
  exact EndpointSweep.oneParameterFamily_criticalLevelLowerLinkSplicing
    hcompact hcontinuousReplacement hcontinuousEnergy hmaps
      hfixInitial hnonnegative hnonincreasing
      (GlobalEnergyReplacement.IsEnergyCycleCritical
        (I := I) radius hradius hglobal)
      hcritical hfixCritical hlevelPositive hinitialLower

structure ClosedLoopRadialEnergySweepData
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) where
  p : M
  velocity : TangentSpace I p
  curve_eq : curve = geodesic (I := I) (M := M) p velocity
  velocity_ne : velocity ≠ 0
  base_eq : p = curve 0
  closed :
    geodesic (I := I) (M := M) p velocity period = curve 0
  sampled :
    RadialEnergySweepData
      (I := I) (curve 0) p velocity period hloop.2.1
        radius (radius / 4) hradius hglobal (by linarith)

noncomputable def ClosedLoopRadialEnergySweepData.family
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) :=
  radialEnergyFamily
    (I := I) (curve 0) data.p data.velocity period hloop.2.1
      radius (radius / 4) hradius hglobal (by linarith)
      data.sampled.segment

noncomputable def ClosedLoopRadialEnergySweepData.bufferedFamily
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) :=
  radialEnergyFamily
    (I := I) (curve 0) data.p data.velocity period hloop.2.1
      radius (radius / 2) hradius hglobal (by linarith)
      (data.sampled.segment.trans (by linarith))

omit [CompleteSpace E] [Nonempty M] in
noncomputable def ClosedLoopRadialEnergySweepData.bufferedSweep
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) :
    data.bufferedFamily.Sweep := by
  let source := data.sampled.sweep
  change EndpointSweep
    (GlobalReplacement.fineBasedVertexData
      (M := M) (data.sampled.pairCount + 1) (curve 0) (radius / 2))
    (GlobalEnergyReplacement.vertexDataEnergy (M := M))
    (geodesicVertexData data.sampled.pairCount
      data.p data.velocity period)
  exact {
    toFun := source.toFun
    continuous_toFun := source.continuous_toFun
    mem_compactSet := fun parameter => by
      have hsource := source.mem_compactSet parameter
      refine ⟨hsource.1, fun index => ⟨?_, ?_⟩⟩
      · exact (hsource.2 index).1.trans (by linarith)
      · exact (hsource.2 index).2.trans (by linarith)
    source_eq := source.source_eq
    target_energy_eq_zero := source.target_energy_eq_zero }

omit [CompleteSpace E] [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.bufferedSweep_fine_quarter
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (parameter : unitInterval) :
    GlobalReplacement.IsFineVertexData (radius / 4)
      (data.bufferedFamily.eval data.bufferedSweep parameter) := by
  exact (data.sampled.sweep.mem_compactSet parameter).2

omit [CompleteSpace E] [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.initial_mem_strictLower
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (hlength : length < Real.pi)
    (hlevelLower :
      Real.pi ^ 2 / 2 ≤
        sInf (Set.range data.family.width)) :
    geodesicVertexData data.sampled.pairCount
        data.p data.velocity period ∈
      OneParameterFamily.strictLowerSet
        (GlobalReplacement.fineBasedVertexData
          (M := M) (data.sampled.pairCount + 1)
            (curve 0) (radius / 4))
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        (sInf (Set.range data.family.width)) := by
  have hinitialMem :=
    data.sampled.sweep.mem_compactSet 0
  rw [data.sampled.sweep.source_eq] at hinitialMem
  refine ⟨hinitialMem, ?_⟩
  have henergy :=
    GlobalEnergyReplacement.geodesicVertexData_energy_eq
      (I := I) data.sampled.pairCount data.p data.velocity
        period radius (radius / 4) hloop.2.1.le hradius hglobal
        (by linarith) data.sampled.segment hinitialMem.2
  have hperiodSpeed :
      period * ‖data.velocity‖ = length :=
    closedGeodesicLoop_period_mul_norm_eq_length
      (I := I) hloop data.p data.velocity data.curve_eq
  have hsum : 0 < Real.pi + length :=
    add_pos Real.pi_pos hloop.2.2.1
  have hproduct :
      0 < (Real.pi - length) * (Real.pi + length) :=
    mul_pos (sub_pos.mpr hlength) hsum
  change
    GlobalEnergyReplacement.vertexDataEnergy
        (geodesicVertexData data.sampled.pairCount
          data.p data.velocity period) <
      sInf (Set.range data.family.width)
  rw [henergy, hperiodSpeed]
  nlinarith

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.width_lower
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (sweep : data.family.Sweep) :
    Real.pi ^ 2 / 2 ≤ data.family.width sweep := by
  exact radialEnergyFamily_width_lower
    (I := I) cov htor hmet hpinch
      (curve 0) data.p data.velocity period
      hloop.2.1 data.velocity_ne data.base_eq data.closed
      radius (radius / 4) hradius (by positivity)
      hglobal (by linarith) data.sampled.segment sweep

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.level_lower
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Real.pi ^ 2 / 2 ≤
      sInf (Set.range data.family.width) := by
  have hwidthsNonempty :
      (Set.range data.family.width).Nonempty :=
    ⟨data.family.width data.sampled.sweep,
      ⟨data.sampled.sweep, rfl⟩⟩
  exact le_csInf hwidthsNonempty fun value hvalue => by
    obtain ⟨sweep, rfl⟩ := hvalue
    exact data.width_lower cov htor hmet hpinch sweep

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.criticalLevelLowerLinkSplicing
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hlength : length < Real.pi) :
    OneParameterFamily.CriticalLevelLowerLinkSplicing
      data.family
      (GlobalEnergyReplacement.IsEnergyCycleCritical
        (I := I) radius hradius hglobal)
      (sInf (Set.range data.family.width)) := by
  have hlevelLower := data.level_lower cov htor hmet hpinch
  have hlevelPositive :
      0 < sInf (Set.range data.family.width) := by
    nlinarith [Real.pi_pos]
  exact radialEnergyFamily_criticalLevelLowerLinkSplicing
    (I := I) (curve 0) data.p data.velocity period hloop.2.1
      radius (radius / 4) hradius hglobal (by linarith)
      data.sampled.segment data.sampled.sweep
      (data.initial_mem_strictLower hlength hlevelLower)
      hlevelPositive

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.exists_disconnected_critical
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hlength : length < Real.pi) :
    ∃ vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (data.sampled.pairCount + 1)
            (curve 0) (radius / 4),
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        GlobalEnergyReplacement.vertexDataEnergy vertices =
          sInf (Set.range data.family.width) ∧
        ¬OneParameterFamily.StrictLowerLinkConnectedAt
          (GlobalReplacement.fineBasedVertexData
            (M := M) (data.sampled.pairCount + 1)
              (curve 0) (radius / 4))
          (GlobalEnergyReplacement.vertexDataEnergy (M := M))
          (sInf (Set.range data.family.width)) vertices := by
  letI : Nonempty data.family.Sweep := ⟨data.sampled.sweep⟩
  exact data.family.exists_disconnected_strictLowerLink_at_sInf
    (GlobalEnergyReplacement.IsEnergyCycleCritical
      (I := I) radius hradius hglobal)
    (Real.pi ^ 2 / 2)
    (fun sweep => data.width_lower cov htor hmet hpinch sweep)
    (data.criticalLevelLowerLinkSplicing
      cov htor hmet hpinch hlength)

omit [CompleteSpace E] [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.bufferedSweep_width_le_quarter
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) :
    data.bufferedFamily.width data.bufferedSweep ≤
      2 * ((data.sampled.pairCount + 1 : ℕ) : ℝ) ^ 2 *
        (radius / 4) ^ 2 := by
  unfold OneParameterFamily.width
  exact GlobalEnergyReplacement.vertexDataEnergy_le_of_fine
    (by positivity) (data.bufferedSweep_fine_quarter
      (data.bufferedFamily.maximum data.bufferedSweep))

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.buffered_width_lower
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (sweep : data.bufferedFamily.Sweep) :
    Real.pi ^ 2 / 2 ≤ data.bufferedFamily.width sweep := by
  exact radialEnergyFamily_width_lower
    (I := I) cov htor hmet hpinch
      (curve 0) data.p data.velocity period
      hloop.2.1 data.velocity_ne data.base_eq data.closed
      radius (radius / 2) hradius (by positivity)
      hglobal (by linarith)
      (data.sampled.segment.trans (by linarith)) sweep

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.buffered_level_lower
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Real.pi ^ 2 / 2 ≤
      sInf (Set.range data.bufferedFamily.width) := by
  have hnonempty :
      (Set.range data.bufferedFamily.width).Nonempty :=
    ⟨data.bufferedFamily.width data.bufferedSweep,
      ⟨data.bufferedSweep, rfl⟩⟩
  exact le_csInf hnonempty fun value hvalue => by
    obtain ⟨sweep, rfl⟩ := hvalue
    exact data.buffered_width_lower cov htor hmet hpinch sweep

omit [CompleteSpace E] [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.buffered_initial_mem_strictLower
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (hlength : length < Real.pi)
    (hlevelLower :
      Real.pi ^ 2 / 2 ≤
        sInf (Set.range data.bufferedFamily.width)) :
    geodesicVertexData data.sampled.pairCount
        data.p data.velocity period ∈
      OneParameterFamily.strictLowerSet
        (GlobalReplacement.fineBasedVertexData
          (M := M) (data.sampled.pairCount + 1)
            (curve 0) (radius / 2))
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        (sInf (Set.range data.bufferedFamily.width)) := by
  have hinitialMem :=
    data.bufferedSweep.mem_compactSet 0
  rw [data.bufferedSweep.source_eq] at hinitialMem
  refine ⟨hinitialMem, ?_⟩
  have henergy :=
    GlobalEnergyReplacement.geodesicVertexData_energy_eq
      (I := I) data.sampled.pairCount data.p data.velocity
        period radius (radius / 2) hloop.2.1.le hradius hglobal
        (by linarith)
        (data.sampled.segment.trans (by linarith)) hinitialMem.2
  have hperiodSpeed :
      period * ‖data.velocity‖ = length :=
    closedGeodesicLoop_period_mul_norm_eq_length
      (I := I) hloop data.p data.velocity data.curve_eq
  have hsum : 0 < Real.pi + length :=
    add_pos Real.pi_pos hloop.2.2.1
  have hproduct :
      0 < (Real.pi - length) * (Real.pi + length) :=
    mul_pos (sub_pos.mpr hlength) hsum
  change
    GlobalEnergyReplacement.vertexDataEnergy
        (geodesicVertexData data.sampled.pairCount
          data.p data.velocity period) <
      sInf (Set.range data.bufferedFamily.width)
  rw [henergy, hperiodSpeed]
  nlinarith

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.buffered_criticalLevelLowerLinkSplicing
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hlength : length < Real.pi) :
    OneParameterFamily.CriticalLevelLowerLinkSplicing
      data.bufferedFamily
      (GlobalEnergyReplacement.IsEnergyCycleCritical
        (I := I) radius hradius hglobal)
      (sInf (Set.range data.bufferedFamily.width)) := by
  have hlevelLower :=
    data.buffered_level_lower cov htor hmet hpinch
  have hlevelPositive :
      0 < sInf (Set.range data.bufferedFamily.width) := by
    nlinarith [Real.pi_pos]
  exact radialEnergyFamily_criticalLevelLowerLinkSplicing
    (I := I) (curve 0) data.p data.velocity period hloop.2.1
      radius (radius / 2) hradius hglobal (by linarith)
      (data.sampled.segment.trans (by linarith)) data.bufferedSweep
      (data.buffered_initial_mem_strictLower hlength hlevelLower)
      hlevelPositive

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.exists_buffered_disconnected_critical
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hlength : length < Real.pi) :
    ∃ vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (data.sampled.pairCount + 1)
            (curve 0) (radius / 2),
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        GlobalEnergyReplacement.vertexDataEnergy vertices =
          sInf (Set.range data.bufferedFamily.width) ∧
        ¬OneParameterFamily.StrictLowerLinkConnectedAt
          (GlobalReplacement.fineBasedVertexData
            (M := M) (data.sampled.pairCount + 1)
              (curve 0) (radius / 2))
          (GlobalEnergyReplacement.vertexDataEnergy (M := M))
          (sInf (Set.range data.bufferedFamily.width)) vertices := by
  letI : Nonempty data.bufferedFamily.Sweep := ⟨data.bufferedSweep⟩
  exact data.bufferedFamily.exists_disconnected_strictLowerLink_at_sInf
    (GlobalEnergyReplacement.IsEnergyCycleCritical
      (I := I) radius hradius hglobal)
    (Real.pi ^ 2 / 2)
    (fun sweep => data.buffered_width_lower cov htor hmet hpinch sweep)
    (data.buffered_criticalLevelLowerLinkSplicing
      cov htor hmet hpinch hlength)

omit [CompleteSpace E] [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.buffered_level_le_quarter_bound
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) :
    sInf (Set.range data.bufferedFamily.width) ≤
      2 * ((data.sampled.pairCount + 1 : ℕ) : ℝ) ^ 2 *
        (radius / 4) ^ 2 := by
  have hbounded :
      BddBelow (Set.range data.bufferedFamily.width) := by
    refine ⟨0, ?_⟩
    rintro value ⟨sweep, rfl⟩
    exact vertexDataEnergy_nonnegative
      (data.bufferedFamily.eval sweep
        (data.bufferedFamily.maximum sweep))
  have hmem :
      data.bufferedFamily.width data.bufferedSweep ∈
        Set.range data.bufferedFamily.width :=
    ⟨data.bufferedSweep, rfl⟩
  exact (csInf_le hbounded hmem).trans
    data.bufferedSweep_width_le_quarter

structure MountainPassOrbitData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) where
  orbit :
    PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
      (I := I) (curve 0) source.sampled.pairCount
        radius (radius / 4) hradius hglobal
  energy_eq_level :
    GlobalEnergyReplacement.vertexDataEnergy orbit.vertices =
      sInf (Set.range source.family.width)
  level_lower :
    Real.pi ^ 2 / 2 ≤ sInf (Set.range source.family.width)
  nonremovable :
    ¬OneParameterFamily.LocallySweepRemovableAt
      source.family (sInf (Set.range source.family.width)) orbit.vertices

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem nonempty_closedLoopRadialEnergySweepData
    [SimplyConnectedSpace M]
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Nonempty
      (ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) := by
  obtain ⟨p, velocity, hcurve⟩ := hloop.1
  have hperiodSpeed :
      period * ‖velocity‖ = length :=
    closedGeodesicLoop_period_mul_norm_eq_length
      (I := I) hloop p velocity hcurve
  have hvelocity : velocity ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero, mul_zero] at hperiodSpeed
    linarith [hloop.2.2.1]
  have hbase : p = curve 0 := by
    rw [hcurve, geodesic_initial]
  have hclosed :
      geodesic (I := I) (M := M) p velocity period = curve 0 := by
    rw [← hcurve]
    exact hloop.2.2.2.1.symm
  have hlengthPos : 0 < length := hloop.2.2.1
  have hedgeBoundPos : 0 < radius / 4 := by positivity
  have hratioPos : 0 < (radius / 4) / length :=
    div_pos hedgeBoundPos hlengthPos
  obtain ⟨minimumCount, hminimumCount⟩ :=
    exists_nat_one_div_lt hratioPos
  have hminimumStep :
      length / ((minimumCount : ℝ) + 1) < radius / 4 := by
    calc
      length / ((minimumCount : ℝ) + 1) =
          length * (1 / ((minimumCount : ℝ) + 1)) := by ring
      _ < length * ((radius / 4) / length) :=
        mul_lt_mul_of_pos_left hminimumCount hlengthPos
      _ = radius / 4 := by
        field_simp
  obtain ⟨filling, hfilling, hsource, htarget, hzero, hone⟩ :=
    exists_closedGeodesicLoop_fillingSweep (I := I) hloop
  obtain ⟨pairCount, hminimum, hverticesContinuous, hverticesFine⟩ :=
    exists_fine_vertexSweep
      (M := M) (curve 0) (radius / 4) hedgeBoundPos
        minimumCount filling hfilling hsource htarget
  have hcountPositive : 0 < (minimumCount : ℝ) + 1 := by
    positivity
  have hcountOrder :
      (minimumCount : ℝ) + 1 ≤ (pairCount : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hminimum 1
  have hreciprocal :
      1 / ((pairCount : ℝ) + 1) ≤
        1 / ((minimumCount : ℝ) + 1) :=
    one_div_le_one_div_of_le hcountPositive hcountOrder
  have hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius / 4 := by
    rw [hperiodSpeed]
    have hstrict : length / ((pairCount : ℝ) + 1) < radius / 4 := by
      calc
        length / ((pairCount : ℝ) + 1) =
            length * (1 / ((pairCount : ℝ) + 1)) := by ring
        _ ≤ length * (1 / ((minimumCount : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hreciprocal hlengthPos.le
        _ = length / ((minimumCount : ℝ) + 1) := by ring
        _ < radius / 4 := hminimumStep
    exact hstrict.le
  let vertices :=
    vertexSweep pairCount filling
  have hinitial :
      vertices 0 = geodesicVertexData pairCount p velocity period := by
    apply Prod.ext
    · funext index
      change filling (0, evenTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (evenTime pairCount index : ℝ))
      rw [hzero, hcurve]
    · funext index
      change filling (0, oddTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (oddTime pairCount index : ℝ))
      rw [hzero, hcurve]
  have hterminalVertices :
      vertices 1 =
        ((fun _ => curve 0), (fun _ => curve 0)) := by
    apply Prod.ext
    · funext index
      exact hone (evenTime pairCount index)
    · funext index
      exact hone (oddTime pairCount index)
  have hterminalEnergy :
      GlobalEnergyReplacement.vertexDataEnergy (vertices 1) = 0 := by
    rw [hterminalVertices]
    unfold GlobalEnergyReplacement.vertexDataEnergy
      GlobalEnergyReplacement.vertexDataSquaredLength
    simp
  let endpointSweep :
      EndpointSweep
        (GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) (curve 0) (radius / 4))
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        (geodesicVertexData pairCount p velocity period) := {
    toFun := vertices
    continuous_toFun := hverticesContinuous
    mem_compactSet := hverticesFine
    source_eq := hinitial
    target_energy_eq_zero := hterminalEnergy }
  have hsweep :
      (radialEnergyFamily
        (I := I) (curve 0) p velocity period hloop.2.1
          radius (radius / 4) hradius hglobal (by linarith) hsegment).Sweep := by
    change
      EndpointSweep
        (GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) (curve 0) (radius / 4))
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        (geodesicVertexData pairCount p velocity period)
    exact endpointSweep
  exact ⟨{
    p := p
    velocity := velocity
    curve_eq := hcurve
    velocity_ne := hvelocity
    base_eq := hbase
    closed := hclosed
    sampled := {
      pairCount := pairCount
      segment := hsegment
      sweep := hsweep } }⟩

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem exists_nonremovable_energyCritical_at_sInf
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (radius edgeBound : ℝ)
    (hradius : 0 < radius) (hedgeBound : 0 < edgeBound)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound)
    (initialSweep :
      (radialEnergyFamily
        (I := I) base p velocity period hperiod radius edgeBound
          hradius hglobal htwo hsegment).Sweep) :
    let family :=
      radialEnergyFamily
        (I := I) base p velocity period hperiod radius edgeBound
          hradius hglobal htwo hsegment
    ∃ vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound,
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        GlobalEnergyReplacement.vertexDataEnergy vertices =
          sInf (Set.range family.width) ∧
        Real.pi ^ 2 / 2 ≤ sInf (Set.range family.width) ∧
        ¬AbstractMountainPass.OneParameterFamily.LocallySweepRemovableAt
          family (sInf (Set.range family.width)) vertices := by
  let compactSet :=
    GlobalReplacement.fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  let replacement :
      VertexData (M := M) (pairCount + 1) →
        VertexData (M := M) (pairCount + 1) :=
    GlobalReplacement.replacementCycleVertices
      (I := I) radius hradius hglobal
  let energy : VertexData (M := M) (pairCount + 1) → ℝ :=
    GlobalEnergyReplacement.vertexDataEnergy
  let family :=
    radialEnergyFamily
      (I := I) base p velocity period hperiod radius edgeBound
        hradius hglobal htwo hsegment
  letI : Nonempty family.Sweep := ⟨initialSweep⟩
  have hcompact : IsCompact compactSet :=
    GlobalReplacement.isCompact_fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  have hmaps : MapsTo replacement compactSet compactSet :=
    GlobalReplacement.replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousReplacement : ContinuousOn replacement compactSet :=
    GlobalReplacement.continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousEnergy : ContinuousOn energy compactSet :=
    (GlobalEnergyReplacement.continuous_vertexDataEnergy
      (M := M) (pairCount + 1)).continuousOn
  have hnonincreasing : ∀ vertices ∈ compactSet,
      energy (replacement vertices) ≤ energy vertices := by
    intro vertices hvertices
    exact
      GlobalEnergyReplacement.replacementCycleVertices_energy_le_of_fine
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hvertices.2
  have hstrict : ∀ vertices ∈ compactSet,
      ¬GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices →
        energy (replacement vertices) < energy vertices := by
    intro vertices hvertices hcritical
    exact
      GlobalEnergyReplacement.replacementCycleVertices_energy_lt_of_fine_not_critical
        (I := I) radius edgeBound hradius hglobal htwo
          vertices hvertices.2 hcritical
  have hlower : ∀ sweep : family.Sweep,
      Real.pi ^ 2 / 2 ≤ family.width sweep :=
    radialEnergyFamily_width_lower
      (I := I) cov htor hmet hpinch base p velocity period
        hperiod hvelocity hbase hclosed radius edgeBound
        hradius hedgeBound hglobal htwo hsegment
  obtain ⟨vertices, hvertices, hcritical, henergy, hnotRemovable⟩ :=
    family.exists_nonremovable_critical_at_sInf
      hcompact hcontinuousReplacement hcontinuousEnergy hmaps
        hnonincreasing
        (GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal)
        hstrict (Real.pi ^ 2 / 2) hlower
  have hwidthsNonempty :
      (Set.range family.width).Nonempty :=
    ⟨family.width initialSweep, ⟨initialSweep, rfl⟩⟩
  have hlevelLower :
      Real.pi ^ 2 / 2 ≤ sInf (Set.range family.width) :=
    le_csInf hwidthsNonempty fun value hvalue => by
      obtain ⟨sweep, rfl⟩ := hvalue
      exact hlower sweep
  exact ⟨vertices, hvertices, hcritical, henergy,
    hlevelLower, hnotRemovable⟩

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.exists_nonremovable_critical
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    let family :=
      radialEnergyFamily
        (I := I) (curve 0) data.p data.velocity period hloop.2.1
          radius (radius / 4) hradius hglobal (by linarith)
          data.sampled.segment
    ∃ vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (data.sampled.pairCount + 1)
            (curve 0) (radius / 4),
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        GlobalEnergyReplacement.vertexDataEnergy vertices =
          sInf (Set.range family.width) ∧
        Real.pi ^ 2 / 2 ≤ sInf (Set.range family.width) ∧
        ¬OneParameterFamily.LocallySweepRemovableAt
          family (sInf (Set.range family.width)) vertices := by
  exact exists_nonremovable_energyCritical_at_sInf
    (I := I) cov htor hmet hpinch
      (curve 0) data.p data.velocity period hloop.2.1
      data.velocity_ne data.base_eq data.closed radius (radius / 4)
      hradius (by positivity) hglobal (by linarith)
      data.sampled.segment data.sampled.sweep

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem ClosedLoopRadialEnergySweepData.nonempty_mountainPassOrbitData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Nonempty (MountainPassOrbitData (I := I) source) := by
  obtain ⟨vertices, hvertices, hcritical, henergy,
      hlevel, hnotRemovable⟩ :=
    source.exists_nonremovable_critical cov htor hmet hpinch
  have henergyPos :
      0 < GlobalEnergyReplacement.vertexDataEnergy vertices := by
    rw [henergy]
    nlinarith [Real.pi_pos]
  let orbit :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) (curve 0) source.sampled.pairCount
          radius (radius / 4) hradius hglobal := {
    vertices := vertices
    based := hvertices.1
    fine := hvertices.2
    two_edgeBound_le := by linarith
    critical := hcritical
    energy_pos := henergyPos }
  exact ⟨{
    orbit := orbit
    energy_eq_level := henergy
    level_lower := hlevel
    nonremovable := hnotRemovable }⟩

namespace MountainPassOrbitData

noncomputable def initialState
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source) :
    TangentBundle I M :=
  (data.orbit.oddTriple 0).initial

noncomputable def speed
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source) : ℝ :=
  ‖data.initialState.2‖

noncomputable def unitVelocity
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source) :
    TangentSpace I data.initialState.1 :=
  data.speed⁻¹ • data.initialState.2

omit [CompleteSpace E] [Nonempty M] in
theorem pi_le_loopLength
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source) :
    Real.pi ≤ data.orbit.loopLength := by
  apply data.orbit.pi_le_loopLength_of_energy
  rw [data.energy_eq_level]
  exact data.level_lower

omit [CompleteSpace E] [Nonempty M] in
theorem speed_pos
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source) :
    0 < data.speed := by
  unfold speed initialState
  rw [(data.orbit.oddTriple 0).norm_eq]
  exact mul_pos (by norm_num) data.orbit.edgeLength_pos

omit [CompleteSpace E] [Nonempty M] in
theorem unitVelocity_norm
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source) :
    ‖data.unitVelocity‖ = 1 := by
  unfold unitVelocity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr data.speed_pos)]
  exact inv_mul_cancel₀ data.speed_pos.ne'

omit [Nonempty M] in
theorem hasBasedMorseIndexAtMostOne_of_local_detour
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hdetour :
      ¬KlingenbergIndex.HasBasedMorseIndexAtMostOne
          (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M)
            data.initialState.1 data.unitVelocity)
          0 data.orbit.loopLength →
        OneParameterFamily.LocallySweepRemovableAt
          source.family (sInf (Set.range source.family.width))
            data.orbit.vertices) :
    KlingenbergIndex.HasBasedMorseIndexAtMostOne
      (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M)
        data.initialState.1 data.unitVelocity)
      0 data.orbit.loopLength := by
  by_contra hindex
  exact data.nonremovable (hdetour hindex)

theorem false_of_local_detour
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : MountainPassOrbitData (I := I) source)
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hdetour :
      ¬KlingenbergIndex.HasBasedMorseIndexAtMostOne
          (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M)
            data.initialState.1 data.unitVelocity)
          0 data.orbit.loopLength →
        OneParameterFamily.LocallySweepRemovableAt
          source.family (sInf (Set.range source.family.width))
            data.orbit.vertices) :
    False := by
  have hindex :=
    data.hasBasedMorseIndexAtMostOne_of_local_detour cov htor hdetour
  exact
    (KlingenbergIndex.not_hasBasedMorseIndexAtMostOne_of_pi_le
      (I := I) (M := M) hdim cov htor hmet hpinch
        data.initialState.1 data.unitVelocity data.unitVelocity_norm
        (Real.pi_pos.trans_le data.pi_le_loopLength)
        data.pi_le_loopLength) hindex

end MountainPassOrbitData

end MorseMinimax

end Submission.SphereTheorem
