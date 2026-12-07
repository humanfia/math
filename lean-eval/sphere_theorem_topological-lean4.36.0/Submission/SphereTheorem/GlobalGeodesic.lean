import Submission.SphereTheorem.Connection
import Submission.SphereTheorem.MetricSetup
import Submission.HopfRinowExt.NormalNeighborhood

open scoped Bundle ContDiff Manifold Topology
open Bundle Set

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

noncomputable def tangentEnergy (state : TangentBundle I M) : ℝ :=
  inner ℝ state.2 state.2

noncomputable def boundedSpeedStates (radius : ℝ) : Set (TangentBundle I M) :=
  {state | ‖state.2‖ ≤ radius}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem tangentEnergy_continuous :
    Continuous (tangentEnergy (I := I) (M := M)) := by
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    isContinuousRiemannianBundle_of_contMDiff
  unfold tangentEnergy
  exact (continuous_id : Continuous (fun state : TangentBundle I M => state)).inner_bundle
    (continuous_id : Continuous (fun state : TangentBundle I M => state))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem tangentNorm_continuous :
    Continuous (fun state : TangentBundle I M => ‖state.2‖) := by
  simpa only [tangentEnergy, norm_eq_sqrt_real_inner] using
    (tangentEnergy_continuous (I := I) (M := M)).sqrt

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem boundedSpeedStates_isClosed (radius : ℝ) :
    IsClosed (boundedSpeedStates (I := I) (M := M) radius) := by
  exact isClosed_le (tangentNorm_continuous (I := I) (M := M)) continuous_const

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem exists_boundedSpeed_chart [T2Space M] [CompactSpace M] (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : Set M,
      p ∈ U ∧ IsOpen U ∧
        ∀ y ∈ closure U,
          y ∈ (trivializationAt E (TangentSpace I) p).baseSet ∧
            ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y‖ < C := by
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    isContinuousRiemannianBundle_of_contMDiff
  obtain ⟨C, hC, hbound⟩ :=
    eventually_norm_trivializationAt_lt E (fun x : M => TangentSpace I x) p
  let e := trivializationAt E (TangentSpace I) p
  have hbase : e.baseSet ∈ 𝓝 p := e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) p)
  have hboth : {y : M | ‖e.continuousLinearMapAt ℝ y‖ < C ∧ y ∈ e.baseSet} ∈ 𝓝 p :=
    hbound.and hbase
  obtain ⟨U, ⟨hpU, hUopen⟩, hclosure⟩ :=
    (hasBasis_opens_closure p).mem_iff.mp hboth
  refine ⟨C, hC, U, hpU, hUopen, ?_⟩
  intro y hy
  exact (hclosure hy).symm

omit [CompleteSpace E] [I.Boundaryless] in
theorem local_boundedSpeedStates_isCompact [T2Space M] [CompactSpace M]
    (radius C : ℝ) (hC : 0 < C) (p : M) (U : Set M)
    (hchart : ∀ y ∈ closure U,
      y ∈ (trivializationAt E (TangentSpace I) p).baseSet ∧
        ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y‖ < C) :
    IsCompact (boundedSpeedStates (I := I) (M := M) radius ∩
      {state : TangentBundle I M | state.1 ∈ closure U}) := by
  let e := trivializationAt E (TangentSpace I) p
  let coordinateBound := C * radius
  let coordinateCompact : Set (M × E) :=
    closure U ×ˢ Metric.closedBall 0 coordinateBound
  let inverse : M × E → TangentBundle I M := fun coordinate =>
    ⟨coordinate.1, e.symm coordinate.1 coordinate.2⟩
  have hcoordinateCompact : IsCompact coordinateCompact :=
    isClosed_closure.isCompact.prod (ProperSpace.isCompact_closedBall 0 coordinateBound)
  have hcoordinateTarget : coordinateCompact ⊆ e.target := by
    intro coordinate hcoordinate
    exact (Bundle.Trivialization.mem_target e).2 (hchart coordinate.1 hcoordinate.1).1
  have himageCompact : IsCompact (inverse '' coordinateCompact) :=
    hcoordinateCompact.image_of_continuousOn
      (e.continuousOn_symm.mono hcoordinateTarget)
  apply himageCompact.of_isClosed_subset
  · exact (boundedSpeedStates_isClosed (I := I) (M := M) radius).inter
      (isClosed_closure.preimage (FiberBundle.continuous_proj E (TangentSpace I)))
  · intro state hstate
    have hbase : state.1 ∈ e.baseSet := (hchart state.1 hstate.2).1
    have hsource : state ∈ e.source := (Bundle.Trivialization.mem_source e).2 hbase
    refine ⟨e state, ?_, ?_⟩
    refine ⟨hstate.2, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hbase]
    calc
      ‖e.continuousLinearMapAt ℝ state.1 state.2‖ ≤
          ‖e.continuousLinearMapAt ℝ state.1‖ * ‖state.2‖ :=
        e.continuousLinearMapAt ℝ state.1 |>.le_opNorm state.2
      _ ≤ C * radius := by
        exact mul_le_mul (hchart state.1 hstate.2).2.le hstate.1
          (norm_nonneg _) hC.le
    change (⟨state.1, e.symm state.1 (e state).2⟩ : TangentBundle I M) = state
    rw [Bundle.Trivialization.mk_symm e hbase]
    exact e.symm_apply_apply hsource

omit [CompleteSpace E] [I.Boundaryless] in
theorem boundedSpeedStates_isCompact [T2Space M] [CompactSpace M] (radius : ℝ) :
    IsCompact (boundedSpeedStates (I := I) (M := M) radius) := by
  classical
  by_cases hradius : 0 ≤ radius
  · choose C hC U hpU hUopen hchart using
      fun p : M => exists_boundedSpeed_chart (I := I) (M := M) p
    have hcover : (Set.univ : Set M) ⊆ ⋃ p : M, U p := by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨p, hpU p⟩
    obtain ⟨points, hpoints⟩ :=
      isCompact_univ.elim_finite_subcover U hUopen hcover
    let localSet : M → Set (TangentBundle I M) := fun p =>
      boundedSpeedStates (I := I) (M := M) radius ∩
        {state : TangentBundle I M | state.1 ∈ closure (U p)}
    have hlocalCompact (p : M) : IsCompact (localSet p) :=
      local_boundedSpeedStates_isCompact (I := I) (M := M)
        radius (C p) (hC p) p (U p) (hchart p)
    have hunionCompact : IsCompact (⋃ p ∈ points, localSet p) :=
      points.isCompact_biUnion fun p _ => hlocalCompact p
    convert hunionCompact using 1
    ext state
    constructor
    · intro hstate
      have hbase : state.1 ∈ ⋃ p ∈ points, U p := hpoints (Set.mem_univ state.1)
      simp only [Set.mem_iUnion] at hbase ⊢
      obtain ⟨p, hp, hpU⟩ := hbase
      exact ⟨p, hp, hstate, subset_closure hpU⟩
    · simp only [Set.mem_iUnion]
      rintro ⟨p, hp, hstate, _⟩
      exact hstate
  · have hempty : boundedSpeedStates (I := I) (M := M) radius = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨state, hspeed⟩
      exact hradius (le_trans (norm_nonneg state.2) hspeed)
    rw [hempty]
    exact isCompact_empty

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem coordinateEnergy_extChartAt_tangent
    (center state : TangentBundle I M)
    (hsource : state ∈ (extChartAt I.tangent center).source) :
    Submission.NormalNeighborhood.coordinateEnergy I M center.1
        (extChartAt I.tangent center state) =
      tangentEnergy (I := I) (M := M) state := by
  have hchart : state ∈ (chartAt (ModelProd H E) center).source := by
    simpa only [extChartAt_source] using hsource
  have hbaseChart := (TangentBundle.mem_chart_source_iff state center).mp hchart
  have hbase : state.1 ∈ (extChartAt I center.1).source := by
    simpa only [extChartAt_source] using hbaseChart
  rw [Submission.NormalNeighborhood.coordinateEnergy, tangentEnergy,
    Submission.GeodesicODE.extChartAt_tangent_apply]
  rw [← Submission.GeodesicODE.coordMetric_tangentCoordChange I M
    state.1 center.1 state.1 (mem_extChartAt_source state.1) hbase]
  rw [Submission.GeodesicODE.coordMetric_apply I M state.1
    (mem_extChartAt_target state.1)]
  rw [(extChartAt I state.1).left_inv (mem_extChartAt_source state.1)]
  rw [← Submission.GeodesicODE.inner_eq_metricCoefficients]
  change inner ℝ
      ((trivializationAt E (TangentSpace I) state.1).symm state.1 state.2)
      ((trivializationAt E (TangentSpace I) state.1).symm state.1 state.2) =
    inner ℝ state.2 state.2
  have hbaseSelf : state.1 ∈
      (trivializationAt E (TangentSpace I) state.1).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) state.1
  have hinverse := Bundle.Trivialization.symm_apply_apply_mk
    (trivializationAt E (TangentSpace I) state.1) hbaseSelf state.2
  have hcoordinate :
      ((trivializationAt E (TangentSpace I) state.1) ⟨state.1, state.2⟩).2 = state.2 := by
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt E (TangentSpace I) state.1) hbaseSelf]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hbaseSelf]
    rw [mfderiv_extChartAt_self]
    exact ContinuousLinearMap.id_apply state.2
  rw [hcoordinate] at hinverse
  exact congrArg (fun vector => inner ℝ vector vector) hinverse

omit [CompleteSpace E] in
theorem tangentEnergy_conservation_in_chart
    {a b t₀ : ℝ} (orbit : ℝ → TangentBundle I M) (center : TangentBundle I M)
    (ht₀ : t₀ ∈ Ioo a b) (hinitial : orbit t₀ = center)
    (horbit : IsMIntegralCurveOn orbit
      (Submission.GeodesicODE.geodesicSpray I M) (Ioo a b))
    (hsource : ∀ t ∈ Ioo a b,
      orbit t ∈ (extChartAt I.tangent center).source) :
    ∀ t ∈ Ioo a b,
      tangentEnergy (I := I) (M := M) (orbit t) =
        tangentEnergy (I := I) (M := M) (orbit t₀) := by
  let coordinateOrbit : ℝ → E × E := extChartAt I.tangent center ∘ orbit
  have hcoordinateMem : ∀ t ∈ Ioo a b,
      (coordinateOrbit t).1 ∈ (extChartAt I center.1).target := by
    intro t ht
    have hchart : orbit t ∈ (chartAt (ModelProd H E) center).source := by
      simpa only [extChartAt_source] using hsource t ht
    have hbaseChart := (TangentBundle.mem_chart_source_iff (orbit t) center).mp hchart
    have hbase : (orbit t).1 ∈ (extChartAt I center.1).source := by
      simpa only [extChartAt_source] using hbaseChart
    simpa only [coordinateOrbit, Function.comp_apply,
      Submission.GeodesicODE.extChartAt_tangent_apply, Prod.fst] using
        (extChartAt I center.1).map_source hbase
  have hcoordinate : ∀ t ∈ Ioo a b,
      HasDerivAt coordinateOrbit
        (Submission.GeodesicODE.coordinateField I M center.1 (coordinateOrbit t)) t := by
    intro t ht
    have hchart : orbit t ∈ (chartAt (ModelProd H E) center).source := by
      simpa only [extChartAt_source] using hsource t ht
    have hbaseChart := (TangentBundle.mem_chart_source_iff (orbit t) center).mp hchart
    have hbase : (orbit t).1 ∈ (extChartAt I center.1).source := by
      simpa only [extChartAt_source] using hbaseChart
    exact (IsMIntegralCurveOn.geodesicSpray_hasDerivWithinAt_coordinates
      center horbit hinitial ht hbase).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have henergy := Submission.NormalNeighborhood.energy_conservation_eq
    I M center.1 coordinateOrbit ht₀ hcoordinateMem hcoordinate
  intro t ht
  rw [← coordinateEnergy_extChartAt_tangent (I := I) (M := M)
      center (orbit t) (hsource t ht),
    ← coordinateEnergy_extChartAt_tangent (I := I) (M := M)
      center (orbit t₀) (hsource t₀ ht₀)]
  exact henergy t ht

omit [CompleteSpace E] in
theorem tangentEnergy_conservation
    {a b : ℝ} (orbit : ℝ → TangentBundle I M)
    (horbit : IsMIntegralCurveOn orbit
      (Submission.GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      tangentEnergy (I := I) (M := M) (orbit s) =
        tangentEnergy (I := I) (M := M) (orbit t) := by
  let energy : Ioo a b → ℝ := fun time =>
    tangentEnergy (I := I) (M := M) (orbit time)
  have hlocallyConstant : IsLocallyConstant energy := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro time
    let center := orbit time.1
    have horbitContinuous : ContinuousAt orbit time.1 :=
      (horbit.continuousWithinAt time.2).continuousAt
        (isOpen_Ioo.mem_nhds time.2)
    have hsourceNhd : orbit ⁻¹' (extChartAt I.tangent center).source ∈ 𝓝 time.1 :=
      horbitContinuous.preimage_mem_nhds
        ((isOpen_extChartAt_source center).mem_nhds (mem_extChartAt_source center))
    have hcombined : orbit ⁻¹' (extChartAt I.tangent center).source ∩ Ioo a b ∈
        𝓝 time.1 := Filter.inter_mem hsourceNhd (isOpen_Ioo.mem_nhds time.2)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hcombined
    have hlocalCenter : time.1 ∈ Ioo (time.1 - ε) (time.1 + ε) := by
      constructor <;> linarith
    have hlocalSubset : Ioo (time.1 - ε) (time.1 + ε) ⊆ Ioo a b := by
      intro u hu
      exact (hball u (by simpa only [Real.ball_eq_Ioo] using hu)).2
    have hlocalSource : ∀ u ∈ Ioo (time.1 - ε) (time.1 + ε),
        orbit u ∈ (extChartAt I.tangent center).source := by
      intro u hu
      exact (hball u (by simpa only [Real.ball_eq_Ioo] using hu)).1
    have hlocalOrbit : IsMIntegralCurveOn orbit
        (Submission.GeodesicODE.geodesicSpray I M)
        (Ioo (time.1 - ε) (time.1 + ε)) :=
      horbit.mono hlocalSubset
    have hlocalEnergy := tangentEnergy_conservation_in_chart
      (I := I) (M := M) orbit center hlocalCenter rfl hlocalOrbit hlocalSource
    have hsubtypeNhd : {other : Ioo a b |
        other.1 ∈ Ioo (time.1 - ε) (time.1 + ε)} ∈ 𝓝 time :=
      continuousAt_subtype_val.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hlocalCenter)
    filter_upwards [hsubtypeNhd] with other hother
    exact hlocalEnergy other.1 hother
  intro s hs t ht
  letI : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact hlocallyConstant.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

omit [CompleteSpace E] in
theorem tangentEnergy_hasDerivAt_zero
    {a b t : ℝ} (orbit : ℝ → TangentBundle I M)
    (horbit : IsMIntegralCurveOn orbit
      (Submission.GeodesicODE.geodesicSpray I M) (Ioo a b))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun time => tangentEnergy (I := I) (M := M) (orbit time)) 0 t := by
  apply (hasDerivAt_const t
    (tangentEnergy (I := I) (M := M) (orbit t))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with time htime
  exact tangentEnergy_conservation (I := I) (M := M) orbit horbit time htime t ht

omit [CompleteSpace E] in
theorem tangentNorm_conservation
    {a b : ℝ} (orbit : ℝ → TangentBundle I M)
    (horbit : IsMIntegralCurveOn orbit
      (Submission.GeodesicODE.geodesicSpray I M) (Ioo a b)) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖(orbit s).2‖ = ‖(orbit t).2‖ := by
  intro s hs t ht
  have henergy := tangentEnergy_conservation (I := I) (M := M)
    orbit horbit s hs t ht
  simp only [tangentEnergy, real_inner_self_eq_norm_sq] at henergy
  nlinarith [norm_nonneg (orbit s).2, norm_nonneg (orbit t).2]

omit [CompleteSpace E] in
theorem boundedSpeedStates_exists_uniform_time [T2Space M] [CompactSpace M]
    (radius : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ state ∈ boundedSpeedStates (I := I) (M := M) radius,
      ∃ center : boundedSpeedStates (I := I) (M := M) radius,
        ∃ package : Submission.GeodesicFlow.IntrinsicLocalFlowPackage I M center 0,
          state ∈ package.stateDomain ∧
            ε ≤ package.coordinatePackage.variation.ε :=
  Submission.GeodesicFlow.compact_exists_uniform_time I M
    (boundedSpeedStates (I := I) (M := M) radius)
    (boundedSpeedStates_isCompact (I := I) (M := M) radius)

omit [CompleteSpace E] in
theorem shiftedIntrinsicFlow_isMIntegralCurveOn
    {state₀ : TangentBundle I M} (package :
      Submission.GeodesicFlow.IntrinsicLocalFlowPackage I M state₀ 0)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain)
    (shift : ℝ) :
    IsMIntegralCurveOn (package.flow initial ∘ fun t => t - shift)
      (Submission.GeodesicODE.geodesicSpray I M)
      (Ioo (shift - package.coordinatePackage.variation.ε)
        (shift + package.coordinatePackage.variation.ε)) := by
  have hshift := (package.flow_isMIntegralCurveOn hinitial).comp_add (-shift)
  rw [show Ioo (shift - package.coordinatePackage.variation.ε)
      (shift + package.coordinatePackage.variation.ε) =
      {t | t + -shift ∈ Ioo (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε)} by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, sub_eq_add_neg]
    constructor <;> rintro ⟨hleft, hright⟩ <;> constructor <;> linarith]
  simpa only [sub_eq_add_neg] using hshift

omit [CompleteSpace E] in
theorem shiftedIntrinsicFlow_initial
    {state₀ : TangentBundle I M} (package :
      Submission.GeodesicFlow.IntrinsicLocalFlowPackage I M state₀ 0)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain)
    (shift : ℝ) :
    package.flow initial (shift - shift) = initial := by
  rw [sub_self]
  exact package.flow_initial hinitial

structure BoundedGeodesicSegment (radius : ℝ) (initial : TangentBundle I M)
    (duration : ℝ) where
  orbit : ℝ → TangentBundle I M
  initial_eq : orbit 0 = initial
  isIntegral : IsMIntegralCurveOn orbit
    (Submission.GeodesicODE.geodesicSpray I M) (Ioo (-duration) duration)
  mem_bounded : ∀ t ∈ Ioo (-duration) duration,
    orbit t ∈ boundedSpeedStates (I := I) (M := M) radius

omit [CompleteSpace E] in
noncomputable def BoundedGeodesicSegment.extend [T2Space M]
    {radius δ duration : ℝ} {initial : TangentBundle I M}
    (segment : BoundedGeodesicSegment (I := I) (M := M) radius initial duration)
    (hδ : 0 < δ) (hduration : δ ≤ duration)
    (hlocal : ∀ state ∈ boundedSpeedStates (I := I) (M := M) radius,
      ∃ center : boundedSpeedStates (I := I) (M := M) radius,
        ∃ package : Submission.GeodesicFlow.IntrinsicLocalFlowPackage I M center 0,
          state ∈ package.stateDomain ∧
            4 * δ ≤ package.coordinatePackage.variation.ε) :
    BoundedGeodesicSegment (I := I) (M := M) radius initial (duration + δ) := by
  classical
  have hhalfDelta : δ / 2 < δ := half_lt_self hδ
  let rightPivot := duration - δ / 2
  let leftPivot := -duration + δ / 2
  have hdurationPos : 0 < duration := lt_of_lt_of_le hδ hduration
  have hrightPivot : rightPivot ∈ Ioo (-duration) duration := by
    constructor <;> dsimp only [rightPivot] <;> linarith
  have hleftPivot : leftPivot ∈ Ioo (-duration) duration := by
    constructor <;> dsimp only [leftPivot] <;> linarith
  let rightState := segment.orbit rightPivot
  let leftState := segment.orbit leftPivot
  have hrightState : rightState ∈ boundedSpeedStates (I := I) (M := M) radius :=
    segment.mem_bounded rightPivot hrightPivot
  have hleftState : leftState ∈ boundedSpeedStates (I := I) (M := M) radius :=
    segment.mem_bounded leftPivot hleftPivot
  let rightExistence := hlocal rightState hrightState
  let rightCenter := Classical.choose rightExistence
  let rightPackage := Classical.choose (Classical.choose_spec rightExistence)
  have hrightSpecs := Classical.choose_spec (Classical.choose_spec rightExistence)
  have hrightDomain := hrightSpecs.1
  have hrightTime := hrightSpecs.2
  let leftExistence := hlocal leftState hleftState
  let leftCenter := Classical.choose leftExistence
  let leftPackage := Classical.choose (Classical.choose_spec leftExistence)
  have hleftSpecs := Classical.choose_spec (Classical.choose_spec leftExistence)
  have hleftDomain := hleftSpecs.1
  have hleftTime := hleftSpecs.2
  let rightOrbit : ℝ → TangentBundle I M :=
    rightPackage.flow rightState ∘ fun t => t - rightPivot
  let leftOrbit : ℝ → TangentBundle I M :=
    leftPackage.flow leftState ∘ fun t => t - leftPivot
  have hrightIntegral : IsMIntegralCurveOn rightOrbit
      (Submission.GeodesicODE.geodesicSpray I M)
      (Ioo (rightPivot - rightPackage.coordinatePackage.variation.ε)
        (rightPivot + rightPackage.coordinatePackage.variation.ε)) :=
    shiftedIntrinsicFlow_isMIntegralCurveOn (I := I) (M := M)
      rightPackage hrightDomain rightPivot
  have hleftIntegral : IsMIntegralCurveOn leftOrbit
      (Submission.GeodesicODE.geodesicSpray I M)
      (Ioo (leftPivot - leftPackage.coordinatePackage.variation.ε)
        (leftPivot + leftPackage.coordinatePackage.variation.ε)) :=
    shiftedIntrinsicFlow_isMIntegralCurveOn (I := I) (M := M)
      leftPackage hleftDomain leftPivot
  have hrightInitial : rightOrbit rightPivot = rightState := by
    exact shiftedIntrinsicFlow_initial (I := I) (M := M)
      rightPackage hrightDomain rightPivot
  have hleftInitial : leftOrbit leftPivot = leftState := by
    exact shiftedIntrinsicFlow_initial (I := I) (M := M)
      leftPackage hleftDomain leftPivot
  let rightOverlap := Ioo (duration - δ) duration
  let leftOverlap := Ioo (-duration) (-duration + δ)
  have hrightOld : IsMIntegralCurveOn segment.orbit
      (Submission.GeodesicODE.geodesicSpray I M) rightOverlap := by
    apply segment.isIntegral.mono
    intro t ht
    dsimp only [rightOverlap] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hrightNew : IsMIntegralCurveOn rightOrbit
      (Submission.GeodesicODE.geodesicSpray I M) rightOverlap := by
    apply hrightIntegral.mono
    intro t ht
    dsimp only [rightOverlap, rightPivot] at ht ⊢
    constructor <;> linarith [ht.1, ht.2, hrightTime]
  have hrightPivotOverlap : rightPivot ∈ rightOverlap := by
    dsimp only [rightOverlap, rightPivot]
    constructor <;> linarith [hδ]
  have hrightEq : Set.EqOn segment.orbit rightOrbit rightOverlap :=
    Submission.GeodesicFlow.localOrbit_unique I M hrightPivotOverlap
      hrightOld hrightNew (by exact hrightInitial.symm)
  have hleftOld : IsMIntegralCurveOn segment.orbit
      (Submission.GeodesicODE.geodesicSpray I M) leftOverlap := by
    apply segment.isIntegral.mono
    intro t ht
    dsimp only [leftOverlap] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hleftNew : IsMIntegralCurveOn leftOrbit
      (Submission.GeodesicODE.geodesicSpray I M) leftOverlap := by
    apply hleftIntegral.mono
    intro t ht
    dsimp only [leftOverlap, leftPivot] at ht ⊢
    constructor <;> linarith [ht.1, ht.2, hleftTime]
  have hleftPivotOverlap : leftPivot ∈ leftOverlap := by
    dsimp only [leftOverlap, leftPivot]
    constructor <;> linarith [hδ]
  have hleftEq : Set.EqOn segment.orbit leftOrbit leftOverlap :=
    Submission.GeodesicFlow.localOrbit_unique I M hleftPivotOverlap
      hleftOld hleftNew (by exact hleftInitial.symm)
  let extendedOrbit : ℝ → TangentBundle I M := fun t =>
    if t ≤ -duration then leftOrbit t
    else if t < duration then segment.orbit t else rightOrbit t
  have hextendedLeft : extendedOrbit =ᶠ[𝓝 (-duration)] leftOrbit := by
    filter_upwards [(isOpen_Iio.mem_nhds (show -duration < leftPivot by
      dsimp only [leftPivot]; linarith))] with t ht
    dsimp only [extendedOrbit]
    by_cases htle : t ≤ -duration
    · simp only [htle, if_pos]
    · have hlower : -duration < t := lt_of_not_ge htle
      try dsimp only [leftPivot] at ht
      change t < -duration + δ / 2 at ht
      have hoverlap : t ∈ leftOverlap := by
        dsimp only [leftOverlap]
        constructor <;> linarith [hhalfDelta]
      have heq := hleftEq hoverlap
      have htDuration : t < duration := by linarith [hhalfDelta]
      simp only [htle, if_false, htDuration, if_true, heq]
  have hextendedRight : extendedOrbit =ᶠ[𝓝 duration] rightOrbit := by
    filter_upwards [(isOpen_Ioi.mem_nhds (show rightPivot < duration by
      dsimp only [rightPivot]; linarith))] with t ht
    try dsimp only [rightPivot] at ht
    change duration - δ / 2 < t at ht
    dsimp only [extendedOrbit]
    have hnotLeft : ¬ t ≤ -duration := by
      linarith [hhalfDelta]
    by_cases htDuration : t < duration
    · have hoverlap : t ∈ rightOverlap := by
        dsimp only [rightOverlap]
        constructor <;> linarith [hhalfDelta]
      have heq := hrightEq hoverlap
      simp only [hnotLeft, if_false, htDuration, if_true, heq]
    · simp only [hnotLeft, if_false, htDuration]
  refine ⟨extendedOrbit, ?_, ?_, ?_⟩
  · dsimp only [extendedOrbit]
    simp only [show ¬(0 : ℝ) ≤ -duration by linarith, if_false,
      hdurationPos, if_true, segment.initial_eq]
  · intro t ht
    by_cases hleft : t < -duration
    · have htLeftDomain : t ∈ Ioo
          (leftPivot - leftPackage.coordinatePackage.variation.ε)
          (leftPivot + leftPackage.coordinatePackage.variation.ε) := by
        dsimp only [leftPivot]
        constructor <;> linarith [ht.1, ht.2, hleftTime]
      have hderiv := (hleftIntegral t htLeftDomain).hasMFDerivAt
        (isOpen_Ioo.mem_nhds htLeftDomain)
      have hevent : extendedOrbit =ᶠ[𝓝 t] leftOrbit := by
        filter_upwards [(isOpen_Iio.mem_nhds hleft)] with s hs
        dsimp only [extendedOrbit]
        rw [if_pos (le_of_lt hs)]
      have hnew := hderiv.congr_of_eventuallyEq hevent
      rw [hevent.eq_of_nhds]
      exact hnew.hasMFDerivWithinAt
    · by_cases hleftEqPoint : t = -duration
      · subst t
        have htLeftDomain : -duration ∈ Ioo
            (leftPivot - leftPackage.coordinatePackage.variation.ε)
            (leftPivot + leftPackage.coordinatePackage.variation.ε) := by
          dsimp only [leftPivot]
          constructor <;> linarith [hleftTime]
        have hderiv := (hleftIntegral (-duration) htLeftDomain).hasMFDerivAt
          (isOpen_Ioo.mem_nhds htLeftDomain)
        have hnew := hderiv.congr_of_eventuallyEq hextendedLeft
        rw [hextendedLeft.eq_of_nhds]
        exact hnew.hasMFDerivWithinAt
      · have hmiddleLower : -duration < t := lt_of_le_of_ne
          (le_of_not_gt hleft) (Ne.symm hleftEqPoint)
        by_cases hright : t < duration
        · have htOld : t ∈ Ioo (-duration) duration := ⟨hmiddleLower, hright⟩
          have hderiv := (segment.isIntegral t htOld).hasMFDerivAt
            (isOpen_Ioo.mem_nhds htOld)
          have hevent : extendedOrbit =ᶠ[𝓝 t] segment.orbit := by
            filter_upwards [(isOpen_Ioo.mem_nhds htOld)] with s hs
            dsimp only [extendedOrbit]
            simp only [not_le.mpr hs.1, if_false, hs.2, if_true]
          have hnew := hderiv.congr_of_eventuallyEq hevent
          rw [hevent.eq_of_nhds]
          exact hnew.hasMFDerivWithinAt
        · by_cases hrightEqPoint : t = duration
          · subst t
            have htRightDomain : duration ∈ Ioo
                (rightPivot - rightPackage.coordinatePackage.variation.ε)
                (rightPivot + rightPackage.coordinatePackage.variation.ε) := by
              dsimp only [rightPivot]
              constructor <;> linarith [hrightTime]
            have hderiv := (hrightIntegral duration htRightDomain).hasMFDerivAt
              (isOpen_Ioo.mem_nhds htRightDomain)
            have hnew := hderiv.congr_of_eventuallyEq hextendedRight
            rw [hextendedRight.eq_of_nhds]
            exact hnew.hasMFDerivWithinAt
          · have hrightStrict : duration < t := lt_of_le_of_ne
              (le_of_not_gt hright) (Ne.symm hrightEqPoint)
            have htRightDomain : t ∈ Ioo
                (rightPivot - rightPackage.coordinatePackage.variation.ε)
                (rightPivot + rightPackage.coordinatePackage.variation.ε) := by
              dsimp only [rightPivot]
              constructor <;> linarith [ht.1, ht.2, hrightTime]
            have hderiv := (hrightIntegral t htRightDomain).hasMFDerivAt
              (isOpen_Ioo.mem_nhds htRightDomain)
            have hevent : extendedOrbit =ᶠ[𝓝 t] rightOrbit := by
              filter_upwards [(isOpen_Ioi.mem_nhds hrightStrict)] with s hs
              change duration < s at hs
              dsimp only [extendedOrbit]
              rw [if_neg (show ¬s ≤ -duration by linarith),
                if_neg (show ¬s < duration by linarith)]
            have hnew := hderiv.congr_of_eventuallyEq hevent
            rw [hevent.eq_of_nhds]
            exact hnew.hasMFDerivWithinAt
  · intro t ht
    dsimp only [extendedOrbit]
    by_cases hleft : t ≤ -duration
    · simp only [hleft, if_pos]
      have htLeftDomain : t ∈ Ioo
          (leftPivot - leftPackage.coordinatePackage.variation.ε)
          (leftPivot + leftPackage.coordinatePackage.variation.ε) := by
        dsimp only [leftPivot]
        constructor <;> linarith [ht.1, ht.2, hleftTime]
      have hnorm := tangentNorm_conservation (I := I) (M := M)
        leftOrbit hleftIntegral t htLeftDomain leftPivot (by
          dsimp only [leftPivot]
          constructor <;> linarith [hleftTime])
      change ‖(leftOrbit t).2‖ ≤ radius
      rw [hnorm, hleftInitial]
      exact hleftState
    · simp only [hleft, if_false]
      by_cases hright : t < duration
      · simp only [hright, if_true]
        exact segment.mem_bounded t ⟨lt_of_not_ge hleft, hright⟩
      · simp only [hright, if_false]
        have htRightDomain : t ∈ Ioo
            (rightPivot - rightPackage.coordinatePackage.variation.ε)
            (rightPivot + rightPackage.coordinatePackage.variation.ε) := by
          dsimp only [rightPivot]
          constructor <;> linarith [ht.1, ht.2, hrightTime]
        have hnorm := tangentNorm_conservation (I := I) (M := M)
          rightOrbit hrightIntegral t htRightDomain rightPivot (by
            dsimp only [rightPivot]
            constructor <;> linarith [hrightTime])
        change ‖(rightOrbit t).2‖ ≤ radius
        rw [hnorm, hrightInitial]
        exact hrightState

noncomputable def segmentDuration (δ : ℝ) (n : ℕ) : ℝ := (n + 1) * δ

theorem segmentDuration_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 < segmentDuration δ n := by
  unfold segmentDuration
  positivity

theorem segmentDuration_succ (δ : ℝ) (n : ℕ) :
    segmentDuration δ (n + 1) = segmentDuration δ n + δ := by
  unfold segmentDuration
  push_cast
  ring

omit [CompleteSpace E] in
theorem exists_boundedGeodesicSegment_nat [T2Space M]
    (initial : TangentBundle I M) {δ : ℝ} (hδ : 0 < δ)
    (hlocal : ∀ state ∈ boundedSpeedStates (I := I) (M := M) ‖initial.2‖,
      ∃ center : boundedSpeedStates (I := I) (M := M) ‖initial.2‖,
        ∃ package : Submission.GeodesicFlow.IntrinsicLocalFlowPackage I M center 0,
          state ∈ package.stateDomain ∧
            4 * δ ≤ package.coordinatePackage.variation.ε) :
    ∀ n : ℕ, Nonempty (BoundedGeodesicSegment (I := I) (M := M)
      ‖initial.2‖ initial (segmentDuration δ n)) := by
  intro n
  induction n with
  | zero =>
      have hinitialBounded : initial ∈
          boundedSpeedStates (I := I) (M := M) ‖initial.2‖ := by
        change ‖initial.2‖ ≤ ‖initial.2‖
        exact le_rfl
      obtain ⟨center, package, hdomain, htime⟩ := hlocal initial hinitialBounded
      let orbit := package.flow initial
      have horbitFull := package.flow_isMIntegralCurveOn hdomain
      have hδtime : δ < package.coordinatePackage.variation.ε := by
        linarith
      have horbit : IsMIntegralCurveOn orbit
          (Submission.GeodesicODE.geodesicSpray I M) (Ioo (-δ) δ) := by
        apply horbitFull.mono
        intro t ht
        simpa only [zero_sub, zero_add] using
          (show t ∈ Ioo (-package.coordinatePackage.variation.ε)
            package.coordinatePackage.variation.ε by
              constructor <;> linarith [ht.1, ht.2])
      refine ⟨{
        orbit := orbit
        initial_eq := package.flow_initial hdomain
        isIntegral := by simpa [segmentDuration] using horbit
        mem_bounded := ?_ }⟩
      intro t ht
      have hzero : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
      have hnorm := tangentNorm_conservation (I := I) (M := M)
        orbit horbit t (by simpa [segmentDuration] using ht)
          0 hzero
      change ‖(orbit t).2‖ ≤ ‖initial.2‖
      rw [hnorm, show orbit 0 = initial from package.flow_initial hdomain]
  | succ n ih =>
      let segment := Classical.choice ih
      have hduration : δ ≤ segmentDuration δ n := by
        unfold segmentDuration
        have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        nlinarith
      let extended := segment.extend hδ hduration hlocal
      rw [segmentDuration_succ]
      exact ⟨extended⟩

omit [CompleteSpace E] in
theorem BoundedGeodesicSegment.eq_at [T2Space M]
    {radius firstDuration secondDuration : ℝ} {initial : TangentBundle I M}
    (first : BoundedGeodesicSegment (I := I) (M := M)
      radius initial firstDuration)
    (second : BoundedGeodesicSegment (I := I) (M := M)
      radius initial secondDuration)
    (hfirstDuration : 0 < firstDuration) (hsecondDuration : 0 < secondDuration)
    {t : ℝ} (hfirst : t ∈ Ioo (-firstDuration) firstDuration)
    (hsecond : t ∈ Ioo (-secondDuration) secondDuration) :
    first.orbit t = second.orbit t := by
  let commonDuration := min firstDuration secondDuration
  have hcommon : 0 < commonDuration := lt_min hfirstDuration hsecondDuration
  have hfirstIntegral : IsMIntegralCurveOn first.orbit
      (Submission.GeodesicODE.geodesicSpray I M)
      (Ioo (-commonDuration) commonDuration) := by
    apply first.isIntegral.mono
    intro s hs
    dsimp only [commonDuration] at hs
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
      lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hsecondIntegral : IsMIntegralCurveOn second.orbit
      (Submission.GeodesicODE.geodesicSpray I M)
      (Ioo (-commonDuration) commonDuration) := by
    apply second.isIntegral.mono
    intro s hs
    dsimp only [commonDuration] at hs
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
      lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  have hzero : (0 : ℝ) ∈ Ioo (-commonDuration) commonDuration := by
    constructor <;> linarith
  have heq := Submission.GeodesicFlow.localOrbit_unique I M hzero
    hfirstIntegral hsecondIntegral (first.initial_eq.trans second.initial_eq.symm)
  apply heq
  dsimp only [commonDuration]
  constructor
  · by_cases hduration : firstDuration ≤ secondDuration
    · rw [min_eq_left hduration]
      exact hfirst.1
    · rw [min_eq_right (le_of_not_ge hduration)]
      exact hsecond.1
  · exact lt_min hfirst.2 hsecond.2

omit [CompleteSpace E] in
theorem exists_boundedGeodesicSegments [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      Nonempty (BoundedGeodesicSegment (I := I) (M := M)
        ‖initial.2‖ initial (segmentDuration δ n)) := by
  obtain ⟨ε, hε, hlocal⟩ := boundedSpeedStates_exists_uniform_time
    (I := I) (M := M) ‖initial.2‖
  let δ := ε / 4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  refine ⟨δ, hδ, exists_boundedGeodesicSegment_nat
    (I := I) (M := M) initial hδ ?_⟩
  intro state hstate
  obtain ⟨center, package, hdomain, htime⟩ := hlocal state hstate
  exact ⟨center, package, hdomain, by dsimp only [δ]; linarith⟩

noncomputable def segmentIndex (δ : ℝ) (_hδ : 0 < δ) (t : ℝ) : ℕ :=
  Classical.choose (exists_nat_gt (|t| / δ))

theorem abs_lt_segmentDuration_segmentIndex (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    |t| < segmentDuration δ (segmentIndex δ hδ t) := by
  have hindex : |t| / δ < (segmentIndex δ hδ t : ℕ) :=
    Classical.choose_spec (exists_nat_gt (|t| / δ))
  have hscaled : |t| < (segmentIndex δ hδ t : ℕ) * δ :=
    (div_lt_iff₀ hδ).mp hindex
  unfold segmentDuration
  nlinarith

omit [CompleteSpace E] in
theorem exists_globalGeodesicOrbit [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) :
    ∃ orbit : ℝ → TangentBundle I M,
      orbit 0 = initial ∧
        IsMIntegralCurve orbit (Submission.GeodesicODE.geodesicSpray I M) := by
  classical
  obtain ⟨δ, hδ, hsegments⟩ := exists_boundedGeodesicSegments
    (I := I) (M := M) initial
  let segment (n : ℕ) : BoundedGeodesicSegment (I := I) (M := M)
      ‖initial.2‖ initial (segmentDuration δ n) := Classical.choice (hsegments n)
  let index (t : ℝ) := segmentIndex δ hδ t
  let orbit : ℝ → TangentBundle I M := fun t => (segment (index t)).orbit t
  refine ⟨orbit, ?_, ?_⟩
  · exact (segment (index 0)).initial_eq
  · intro t
    let fixedIndex := index t
    let fixedSegment := segment fixedIndex
    have htFixed : t ∈ Ioo (-segmentDuration δ fixedIndex)
        (segmentDuration δ fixedIndex) := by
      exact (abs_lt.mp (abs_lt_segmentDuration_segmentIndex δ hδ t))
    have hevent : orbit =ᶠ[𝓝 t] fixedSegment.orbit := by
      filter_upwards [(isOpen_Ioo.mem_nhds htFixed)] with s hs
      have hsVariable : s ∈ Ioo (-segmentDuration δ (index s))
          (segmentDuration δ (index s)) :=
        abs_lt.mp (abs_lt_segmentDuration_segmentIndex δ hδ s)
      dsimp only [orbit, fixedSegment]
      exact BoundedGeodesicSegment.eq_at
        (I := I) (M := M) (segment (index s)) (segment fixedIndex)
        (segmentDuration_pos hδ _) (segmentDuration_pos hδ _) hsVariable hs
    have hderiv := (fixedSegment.isIntegral t htFixed).hasMFDerivAt
      (isOpen_Ioo.mem_nhds htFixed)
    have hglobal := hderiv.congr_of_eventuallyEq hevent
    rw [hevent.eq_of_nhds]
    exact hglobal

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_unique [T2Space M]
    {first second : ℝ → TangentBundle I M} {t₀ : ℝ}
    (hfirst : IsMIntegralCurve first (Submission.GeodesicODE.geodesicSpray I M))
    (hsecond : IsMIntegralCurve second (Submission.GeodesicODE.geodesicSpray I M))
    (hinitial : first t₀ = second t₀) : first = second := by
  letI : T2Space (TangentBundle I M) :=
    Submission.GeodesicFlow.totalSpace_t2Space
      (fun x : M => TangentSpace I x)
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (Submission.GeodesicODE.geodesicSpray_contMDiff I M |>.of_le (by norm_num))
    hfirst hsecond hinitial

noncomputable def globalGeodesicOrbit [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) : ℝ → TangentBundle I M :=
  Classical.choose (exists_globalGeodesicOrbit (I := I) (M := M) initial)

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_initial [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) :
    globalGeodesicOrbit (I := I) (M := M) initial 0 = initial :=
  (Classical.choose_spec (exists_globalGeodesicOrbit
    (I := I) (M := M) initial)).1

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_isMIntegralCurve [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) :
    IsMIntegralCurve (globalGeodesicOrbit (I := I) (M := M) initial)
      (Submission.GeodesicODE.geodesicSpray I M) :=
  (Classical.choose_spec (exists_globalGeodesicOrbit
    (I := I) (M := M) initial)).2

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_add [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) (s t : ℝ) :
    globalGeodesicOrbit (I := I) (M := M)
        (globalGeodesicOrbit (I := I) (M := M) initial s) t =
      globalGeodesicOrbit (I := I) (M := M) initial (t + s) := by
  let shifted := globalGeodesicOrbit (I := I) (M := M) initial ∘ (· + s)
  have hshifted : IsMIntegralCurve shifted
      (Submission.GeodesicODE.geodesicSpray I M) :=
    (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial).comp_add s
  have hinitial : globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial s) 0 = shifted 0 := by
    rw [globalGeodesicOrbit_initial]
    simp only [shifted, Function.comp_apply, zero_add]
  have heq := globalGeodesicOrbit_unique (I := I) (M := M)
    (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial s)) hshifted hinitial
  exact congrFun heq t

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_scale [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) (r t : ℝ) :
    globalGeodesicOrbit (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I r initial) t =
      Submission.GeodesicFlow.fiberScale I r
        (globalGeodesicOrbit (I := I) (M := M) initial (t * r)) := by
  let scaledOrbit := Submission.GeodesicFlow.fiberScale I r ∘
    globalGeodesicOrbit (I := I) (M := M) initial ∘ (· * r)
  have hscaledOn := Submission.GeodesicFlow.orbit_timeRescale I M r
    ((globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial).isMIntegralCurveOn univ)
  have hscaled : IsMIntegralCurve scaledOrbit
      (Submission.GeodesicODE.geodesicSpray I M) := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    simpa only [Set.mem_univ, Set.setOf_true] using hscaledOn
  have hinitial : globalGeodesicOrbit (I := I) (M := M)
      (Submission.GeodesicFlow.fiberScale I r initial) 0 = scaledOrbit 0 := by
    rw [globalGeodesicOrbit_initial]
    simp only [scaledOrbit, Function.comp_apply, zero_mul,
      globalGeodesicOrbit_initial]
  have heq := globalGeodesicOrbit_unique (I := I) (M := M)
    (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M)
      (Submission.GeodesicFlow.fiberScale I r initial)) hscaled hinitial
  exact congrFun heq t

noncomputable def geodesic [T2Space M] [CompactSpace M]
    (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  (globalGeodesicOrbit (I := I) (M := M) ⟨p, v⟩ t).1

omit [CompleteSpace E] in
theorem geodesic_continuous [T2Space M] [CompactSpace M]
    (p : M) (velocity : TangentSpace I p) :
    Continuous (geodesic (I := I) (M := M) p velocity) := by
  exact (FiberBundle.continuous_proj E (TangentSpace I)).comp
    (globalGeodesicOrbit_isMIntegralCurve
      (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M)).continuous

noncomputable def expMap [T2Space M] [CompactSpace M]
    (p : M) (v : TangentSpace I p) : M :=
  geodesic (I := I) (M := M) p v 1

omit [CompleteSpace E] in
theorem geodesic_zero [T2Space M] [CompactSpace M] (p : M) (t : ℝ) :
    geodesic (I := I) (M := M) p 0 t = p := by
  have hscale := globalGeodesicOrbit_scale (I := I) (M := M)
    (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) 0 t
  have hbase := congrArg TotalSpace.proj hscale
  simpa [geodesic, Submission.GeodesicFlow.fiberScale,
    globalGeodesicOrbit_initial] using hbase

omit [CompleteSpace E] in
theorem expMap_zero [T2Space M] [CompactSpace M] (p : M) :
    expMap (I := I) (M := M) p 0 = p :=
  geodesic_zero (I := I) (M := M) p 1

omit [CompleteSpace E] in
theorem geodesic_scale [T2Space M] [CompactSpace M]
    (p : M) (v : TangentSpace I p) (r t : ℝ) :
    geodesic (I := I) (M := M) p (r • v) t =
      geodesic (I := I) (M := M) p v (t * r) := by
  have hscale := globalGeodesicOrbit_scale (I := I) (M := M)
    (⟨p, v⟩ : TangentBundle I M) r t
  simpa [geodesic, Submission.GeodesicFlow.fiberScale] using
    congrArg TotalSpace.proj hscale

omit [CompleteSpace E] in
theorem expMap_smul [T2Space M] [CompactSpace M]
    (p : M) (v : TangentSpace I p) (r : ℝ) :
    expMap (I := I) (M := M) p (r • v) =
      geodesic (I := I) (M := M) p v r := by
  simpa only [expMap, one_mul] using
    geodesic_scale (I := I) (M := M) p v r 1

structure IntrinsicLocalFlowC2Package
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (state₀ : TangentBundle I M) (t₀ : ℝ) where
  coordinatePackage : Submission.GeodesicFlow.ChartLocalFlowC2Package I M state₀.1
    (Submission.GeodesicODE.centeredStateCoordinates I state₀) t₀

namespace IntrinsicLocalFlowC2Package

noncomputable def toIntrinsicLocalFlowPackage
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀) :
    Submission.GeodesicFlow.IntrinsicLocalFlowPackage I M state₀ t₀ where
  coordinatePackage := package.coordinatePackage.toChartLocalFlowPackage

noncomputable def stateDomain
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀) :
    Set (TangentBundle I M) :=
  package.toIntrinsicLocalFlowPackage.stateDomain

noncomputable def flow
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀)
    (initial : TangentBundle I M) (time : ℝ) : TangentBundle I M :=
  package.toIntrinsicLocalFlowPackage.flow initial time

omit [CompleteSpace E] in
theorem stateDomain_open
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀) :
    IsOpen package.stateDomain :=
  package.toIntrinsicLocalFlowPackage.stateDomain_open

omit [CompleteSpace E] in
theorem state₀_mem
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀) :
    state₀ ∈ package.stateDomain :=
  package.toIntrinsicLocalFlowPackage.state₀_mem

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_eq_flow [T2Space M] [CompactSpace M]
    {state₀ : TangentBundle I M}
    (package : IntrinsicLocalFlowC2Package I M state₀ 0)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain) :
    EqOn (globalGeodesicOrbit (I := I) (M := M) initial) (package.flow initial)
      (Ioo (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε)) := by
  exact package.toIntrinsicLocalFlowPackage.flow_unique hinitial
    ((globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial).isMIntegralCurveOn _)
    (globalGeodesicOrbit_initial (I := I) (M := M) initial)

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_shift_eq_flow [T2Space M] [CompactSpace M]
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain) :
    EqOn (fun time => globalGeodesicOrbit
        (I := I) (M := M) initial (time - t₀))
      (package.flow initial)
      (Ioo (t₀ - package.coordinatePackage.variation.ε)
        (t₀ + package.coordinatePackage.variation.ε)) := by
  have hcandidate : (fun time => globalGeodesicOrbit
      (I := I) (M := M) initial (time - t₀)) =
      globalGeodesicOrbit (I := I) (M := M)
        (globalGeodesicOrbit (I := I) (M := M) initial (-t₀)) := by
    funext time
    rw [globalGeodesicOrbit_add]
    congr 1
  apply package.toIntrinsicLocalFlowPackage.flow_unique hinitial
  · rw [hcandidate]
    exact (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial (-t₀))).isMIntegralCurveOn _
  · simp only [sub_self, globalGeodesicOrbit_initial]

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_eq_anchored_flow [T2Space M] [CompactSpace M]
    {state₀ : TangentBundle I M} {anchor : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ anchor)
    {initial : TangentBundle I M}
    (hinitial : globalGeodesicOrbit (I := I) (M := M) initial anchor ∈
      package.stateDomain) {time : ℝ}
    (htime : time ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
      (anchor + package.coordinatePackage.variation.ε)) :
    globalGeodesicOrbit (I := I) (M := M) initial time =
      package.flow
        (globalGeodesicOrbit (I := I) (M := M) initial anchor) time := by
  have hshift := package.globalGeodesicOrbit_shift_eq_flow hinitial htime
  rw [← hshift]
  change globalGeodesicOrbit (I := I) (M := M) initial time =
    globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial anchor) (time - anchor)
  rw [globalGeodesicOrbit_add]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem coordinate_mem_tangentTarget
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

omit [CompleteSpace E] in
theorem extChartAt_flow
    {state₀ : TangentBundle I M} {t₀ time : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.stateDomain) :
    extChartAt I.tangent state₀ (package.flow initial time) =
      package.coordinatePackage.jointFlow
        (extChartAt I.tangent state₀ initial, time) := by
  have hcoordinate : package.coordinatePackage.jointFlow
      (extChartAt I.tangent state₀ initial, time) ∈
      (extChartAt I.tangent state₀).target := by
    apply coordinate_mem_tangentTarget state₀
    rw [package.coordinatePackage.jointFlow_eq_selected]
    exact package.coordinatePackage.selected_mem_chart
      (extChartAt I.tangent state₀ initial) hinitial.2 _
  unfold IntrinsicLocalFlowC2Package.flow
  unfold Submission.GeodesicFlow.IntrinsicLocalFlowPackage.flow
  exact (extChartAt I.tangent state₀).right_inv hcoordinate

omit [CompleteSpace E] in
theorem flow_fixedTime_contMDiffOn_two
    {state₀ : TangentBundle I M} {t₀ time : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀)
    (htime : time ∈ Ioo (t₀ - package.coordinatePackage.variation.ε)
      (t₀ + package.coordinatePackage.variation.ε)) :
    ContMDiffOn I.tangent I.tangent 2 (fun initial => package.flow initial time)
      package.stateDomain := by
  let lower := package.toIntrinsicLocalFlowPackage
  let selectedTime : Icc
      (t₀ - package.coordinatePackage.variation.ε)
      (t₀ + package.coordinatePackage.variation.ε) :=
    ⟨time, Ioo_subset_Icc_self htime⟩
  let coordinateFlow : TangentBundle I M → E × E := fun initial =>
    package.coordinatePackage.variation.selected
      (extChartAt I.tangent state₀ initial) selectedTime
  have hinput : ContMDiffOn I.tangent 𝓘(ℝ, E × E) 2
      (extChartAt I.tangent state₀) package.stateDomain := by
    exact (contMDiffOn_extChartAt (I := I.tangent)).mono fun initial hinitial =>
      hinitial.1
  have hselected : ContDiffOn ℝ 2
      (fun initial : E × E =>
        package.coordinatePackage.variation.selected initial selectedTime)
      package.coordinatePackage.stateDomain := by
    exact package.coordinatePackage.selected_contDiffOn_two.continuousLinearMap_comp
      (ContinuousMap.evalCLM ℝ selectedTime)
  have hcoordinate : ContMDiffOn I.tangent 𝓘(ℝ, E × E) 2 coordinateFlow
      package.stateDomain := by
    exact hselected.contMDiffOn.comp hinput fun initial hinitial => hinitial.2
  have hmaps : MapsTo coordinateFlow package.stateDomain
      (extChartAt I.tangent state₀).target := by
    intro initial hinitial
    exact coordinate_mem_tangentTarget state₀
      (package.coordinatePackage.selected_mem_chart
        (extChartAt I.tangent state₀ initial) hinitial.2 selectedTime)
  have hresult := (contMDiffOn_extChartAt_symm state₀).comp hcoordinate hmaps
  apply hresult.congr
  intro initial hinitial
  change lower.flow initial time =
    (extChartAt I.tangent state₀).symm (coordinateFlow initial)
  symm
  unfold Submission.GeodesicFlow.IntrinsicLocalFlowPackage.flow
  congr 1
  change package.coordinatePackage.variation.selected
      (extChartAt I.tangent state₀ initial) selectedTime =
    package.coordinatePackage.jointFlow
      (extChartAt I.tangent state₀ initial, time)
  symm
  rw [package.coordinatePackage.jointFlow_eq_selected]
  rw [Set.projIcc_of_mem (by linarith [package.coordinatePackage.variation.ε_pos])
    (Ioo_subset_Icc_self htime)]

omit [CompleteSpace E] in
/-- The intrinsic reconstruction from a chart-local `C²` package is jointly
`C²` in initial state and time on its common open state-time domain. -/
theorem flow_contMDiffOn_two
    {state₀ : TangentBundle I M} {t₀ : ℝ}
    (package : IntrinsicLocalFlowC2Package I M state₀ t₀) :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun stateTime => package.flow stateTime.1 stateTime.2)
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) := by
  let coordinateInput : TangentBundle I M × ℝ → (E × E) × ℝ :=
    fun stateTime => (extChartAt I.tangent state₀ stateTime.1, stateTime.2)
  let coordinateFlow : TangentBundle I M × ℝ → E × E :=
    fun stateTime => package.coordinatePackage.jointFlow (coordinateInput stateTime)
  have hinput : ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (E × E) × ℝ) 2
      coordinateInput
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) := by
    exact ((contMDiffOn_extChartAt (I := I.tangent)).comp
      contMDiffOn_fst
        (fun (stateTime : TangentBundle I M × ℝ)
          (hstateTime : stateTime ∈ package.stateDomain ×ˢ
            Ioo (t₀ - package.coordinatePackage.variation.ε)
              (t₀ + package.coordinatePackage.variation.ε)) => hstateTime.1.1)).prodMk_space
        contMDiffOn_snd
  have hcoordinate : ContMDiffOn
      (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × E) 2 coordinateFlow
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.coordinatePackage.variation.ε)
          (t₀ + package.coordinatePackage.variation.ε)) := by
    exact (package.coordinatePackage.jointFlow_contDiffOn_two I M state₀.1).contMDiffOn.comp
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
  simpa only [Function.comp_def, coordinateFlow, coordinateInput,
    IntrinsicLocalFlowC2Package.flow,
    IntrinsicLocalFlowC2Package.toIntrinsicLocalFlowPackage,
    Submission.GeodesicFlow.IntrinsicLocalFlowPackage.flow] using hresult

end IntrinsicLocalFlowC2Package

noncomputable def intrinsicLocalFlowC2PackageAt
    (state₀ : TangentBundle I M) (t₀ : ℝ) :
    IntrinsicLocalFlowC2Package I M state₀ t₀ := by
  refine ⟨Classical.choice (Submission.GeodesicFlow.exists_chartLocalFlowPackage_two
    I M state₀.1 (Submission.GeodesicODE.centeredStateCoordinates I state₀) ?_ t₀)⟩
  exact ⟨mem_extChartAt_target state₀.1, Set.mem_univ _⟩

omit [CompleteSpace E] in
theorem compact_exists_uniform_c2_time
    (K : Set (TangentBundle I M)) (hKcompact : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ state ∈ K,
      ∃ center : K, ∃ package : IntrinsicLocalFlowC2Package I M center 0,
        state ∈ package.stateDomain ∧ ε ≤ package.coordinatePackage.variation.ε := by
  classical
  by_cases hKnonempty : K.Nonempty
  · let packageAt (center : K) : IntrinsicLocalFlowC2Package I M center 0 :=
      intrinsicLocalFlowC2PackageAt (I := I) (M := M) center 0
    let flowDomain : K → Set (TangentBundle I M) := fun center =>
      (packageAt center).stateDomain
    have hdomainOpen (center : K) : IsOpen (flowDomain center) :=
      (packageAt center).stateDomain_open
    have hcover : K ⊆ ⋃ center, flowDomain center := by
      intro state hstate
      apply Set.mem_iUnion.mpr
      exact ⟨⟨state, hstate⟩, (packageAt ⟨state, hstate⟩).state₀_mem⟩
    obtain ⟨centers, hcentersCover⟩ :=
      hKcompact.elim_finite_subcover flowDomain hdomainOpen hcover
    obtain ⟨state, hstateK⟩ := hKnonempty
    have hstateCovered := hcentersCover hstateK
    simp only [Set.mem_iUnion] at hstateCovered
    obtain ⟨center, hcenterMem, _⟩ := hstateCovered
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

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_fixedTime_contMDiffAt_two_of_mem
    [T2Space M] [CompactSpace M]
    {K : Set (TangentBundle I M)} {ε : ℝ}
    (hlocal : ∀ state ∈ K,
      ∃ center : K, ∃ package : IntrinsicLocalFlowC2Package I M center 0,
        state ∈ package.stateDomain ∧ ε ≤ package.coordinatePackage.variation.ε)
    {state : TangentBundle I M} (hstate : state ∈ K)
    {time : ℝ} (htime : |time| < ε) :
    ContMDiffAt I.tangent I.tangent 2
      (fun initial => globalGeodesicOrbit (I := I) (M := M) initial time) state := by
  obtain ⟨center, package, hdomain, hε⟩ := hlocal state hstate
  have htimePackage : time ∈
      Ioo (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε) := by
    rw [abs_lt] at htime
    constructor <;> linarith
  have hsmooth := (package.flow_fixedTime_contMDiffOn_two htimePackage state hdomain).contMDiffAt
    (package.stateDomain_open.mem_nhds hdomain)
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [package.stateDomain_open.mem_nhds hdomain] with initial hinitial
  exact package.globalGeodesicOrbit_eq_flow hinitial htimePackage

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_mul_contMDiffAt_two
    [T2Space M] [CompactSpace M]
    {radius ε step : ℝ}
    (hlocal : ∀ state ∈ boundedSpeedStates (I := I) (M := M) radius,
      ∃ center : boundedSpeedStates (I := I) (M := M) radius,
        ∃ package : IntrinsicLocalFlowC2Package I M center 0,
          state ∈ package.stateDomain ∧ ε ≤ package.coordinatePackage.variation.ε)
    (hstep : |step| < ε) (initial : TangentBundle I M)
    (hinitial : initial ∈ boundedSpeedStates (I := I) (M := M) radius) :
    ∀ n : ℕ, ContMDiffAt I.tangent I.tangent 2
      (fun state => globalGeodesicOrbit (I := I) (M := M) state ((n : ℝ) * step)) initial := by
  intro n
  induction n with
  | zero =>
      apply (contMDiffAt_id (I := I.tangent)).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun state => by
        simpa only [Nat.cast_zero, zero_mul, id_eq] using
          globalGeodesicOrbit_initial (I := I) (M := M) state
  | succ n inductionHypothesis =>
      let current := globalGeodesicOrbit (I := I) (M := M) initial ((n : ℝ) * step)
      have hcurrent : current ∈ boundedSpeedStates (I := I) (M := M) radius := by
        let time := (n : ℝ) * step
        have hzero : 0 ∈ Ioo (-|time| - 1) (|time| + 1) := by
          constructor <;> linarith [abs_nonneg time]
        have htime : time ∈ Ioo (-|time| - 1) (|time| + 1) := by
          constructor <;> linarith [le_abs_self time, neg_abs_le time]
        have hnorm := tangentNorm_conservation (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) initial)
          ((globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial).isMIntegralCurveOn _)
          0 hzero time htime
        rw [globalGeodesicOrbit_initial] at hnorm
        change ‖initial.2‖ = ‖current.2‖ at hnorm
        change ‖current.2‖ ≤ radius
        change ‖initial.2‖ ≤ radius at hinitial
        rwa [← hnorm]
      have hshort := globalGeodesicOrbit_fixedTime_contMDiffAt_two_of_mem
        (I := I) (M := M) hlocal hcurrent hstep
      have hcomp := hshort.comp initial inductionHypothesis
      apply hcomp.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun state => by
        change globalGeodesicOrbit (I := I) (M := M) state ((n + 1 : ℕ) * step) =
          globalGeodesicOrbit (I := I) (M := M)
            (globalGeodesicOrbit (I := I) (M := M) state ((n : ℝ) * step)) step
        rw [globalGeodesicOrbit_add]
        congr 1
        push_cast
        ring

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_fixedTime_contMDiffAt_two
    [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) (time : ℝ) :
    ContMDiffAt I.tangent I.tangent 2
      (fun state => globalGeodesicOrbit (I := I) (M := M) state time) initial := by
  let radius := ‖initial.2‖ + 1
  obtain ⟨ε, hε, hlocal⟩ := compact_exists_uniform_c2_time (I := I) (M := M)
    (boundedSpeedStates (I := I) (M := M) radius)
    (boundedSpeedStates_isCompact (I := I) (M := M) radius)
  let δ := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let n : ℕ := segmentIndex δ hδ time + 1
  have hnpos : 0 < (n : ℝ) := by
    positivity
  let step := time / (n : ℝ)
  have habsTime : |time| < (n : ℝ) * δ := by
    have hbound := abs_lt_segmentDuration_segmentIndex δ hδ time
    simpa only [segmentDuration, n, Nat.cast_add, Nat.cast_one] using hbound
  have hstep : |step| < ε := by
    rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    dsimp only [δ] at habsTime
    nlinarith
  have hinitial : initial ∈ boundedSpeedStates (I := I) (M := M) radius := by
    dsimp only [boundedSpeedStates, radius]
    exact le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)
  have hsmooth := globalGeodesicOrbit_mul_contMDiffAt_two
    (I := I) (M := M) hlocal hstep initial hinitial n
  have htimeEq : (n : ℝ) * step = time := by
    dsimp only [step]
    field_simp
  simpa only [htimeEq] using hsmooth

noncomputable def globalGeodesicFlow [T2Space M] [CompactSpace M]
    (stateTime : TangentBundle I M × ℝ) : TangentBundle I M :=
  globalGeodesicOrbit (I := I) (M := M) stateTime.1 stateTime.2

omit [CompleteSpace E] in
theorem globalGeodesicFlow_contMDiffAt_one [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) (time : ℝ) :
    ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (globalGeodesicFlow (I := I) (M := M)) (initial, time) := by
  let current := globalGeodesicOrbit (I := I) (M := M) initial time
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current 0
  let lower := package.toIntrinsicLocalFlowPackage
  let input : TangentBundle I M × ℝ → TangentBundle I M × ℝ := fun stateTime =>
    (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time,
      stateTime.2 - time)
  have hfixed : ContMDiffAt I.tangent I.tangent 1
      (fun state => globalGeodesicOrbit (I := I) (M := M) state time) initial :=
    (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) initial time).of_le (by norm_num)
  have hfirst : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (fun stateTime : TangentBundle I M × ℝ =>
        globalGeodesicOrbit (I := I) (M := M) stateTime.1 time) (initial, time) :=
    hfixed.comp (initial, time) contMDiffAt_fst
  have hsecond : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (fun stateTime : TangentBundle I M × ℝ => stateTime.2 - time) (initial, time) :=
    contMDiffAt_snd.sub contMDiffAt_const
  have hinput : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ))
      (I.tangent.prod 𝓘(ℝ, ℝ)) 1 input (initial, time) :=
    hfirst.prodMk hsecond
  have hzero : (0 : ℝ) ∈ Ioo
      (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hcenter : (current, (0 : ℝ)) ∈
      package.stateDomain ×ˢ Ioo
        (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε) :=
    ⟨package.state₀_mem, hzero⟩
  have hflow : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (fun stateTime => lower.flow stateTime.1 stateTime.2) (current, 0) :=
    (lower.flow_contMDiffOn _ hcenter).contMDiffAt
      ((package.stateDomain_open.prod isOpen_Ioo).mem_nhds hcenter)
  have hflowAtInput : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (fun stateTime => lower.flow stateTime.1 stateTime.2) (input (initial, time)) := by
    simpa only [input, current, Prod.fst, Prod.snd, sub_self] using hflow
  have hcomp := hflowAtInput.comp (initial, time) hinput
  have hopen : IsOpen (package.stateDomain ×ˢ Ioo
      (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε)) :=
    package.stateDomain_open.prod isOpen_Ioo
  have hinputCenter : input (initial, time) = (current, 0) := by
    simp only [input, current, sub_self]
  have hevent : input ⁻¹' (package.stateDomain ×ˢ Ioo
      (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε)) ∈ 𝓝 (initial, time) :=
    hinput.continuousAt.preimage_mem_nhds
      (by simpa only [hinputCenter] using hopen.mem_nhds hcenter)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hevent] with stateTime hstateTime
  have heq := package.globalGeodesicOrbit_eq_flow hstateTime.1 hstateTime.2
  change globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time)
        (stateTime.2 - time) =
    lower.flow (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time)
      (stateTime.2 - time) at heq
  calc
    globalGeodesicOrbit (I := I) (M := M) stateTime.1 stateTime.2 =
        globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time)
            (stateTime.2 - time) := by
      rw [globalGeodesicOrbit_add]
      congr 1
      ring
    _ = lower.flow (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time)
        (stateTime.2 - time) := heq

omit [CompleteSpace E] in
theorem globalGeodesicFlow_contMDiffAt_two [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) (time : ℝ) :
    ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 2
      (globalGeodesicFlow (I := I) (M := M)) (initial, time) := by
  let current := globalGeodesicOrbit (I := I) (M := M) initial time
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current 0
  let input : TangentBundle I M × ℝ → TangentBundle I M × ℝ := fun stateTime =>
    (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time,
      stateTime.2 - time)
  have hfixed : ContMDiffAt I.tangent I.tangent 2
      (fun state => globalGeodesicOrbit (I := I) (M := M) state time) initial :=
    globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) initial time
  have hfirst : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun stateTime : TangentBundle I M × ℝ =>
        globalGeodesicOrbit (I := I) (M := M) stateTime.1 time) (initial, time) :=
    hfixed.comp (initial, time) contMDiffAt_fst
  have hsecond : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
      (fun stateTime : TangentBundle I M × ℝ => stateTime.2 - time) (initial, time) :=
    contMDiffAt_snd.sub contMDiffAt_const
  have hinput : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ))
      (I.tangent.prod 𝓘(ℝ, ℝ)) 2 input (initial, time) :=
    hfirst.prodMk hsecond
  have hzero : (0 : ℝ) ∈ Ioo
      (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hcenter : (current, (0 : ℝ)) ∈
      package.stateDomain ×ˢ Ioo
        (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε) :=
    ⟨package.state₀_mem, hzero⟩
  have hflow : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun stateTime => package.flow stateTime.1 stateTime.2) (current, 0) :=
    (package.flow_contMDiffOn_two (current, 0) hcenter).contMDiffAt
      ((package.stateDomain_open.prod isOpen_Ioo).mem_nhds hcenter)
  have hflowAtInput : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun stateTime => package.flow stateTime.1 stateTime.2)
      (input (initial, time)) := by
    simpa only [input, current, Prod.fst, Prod.snd, sub_self] using hflow
  have hcomp := hflowAtInput.comp (initial, time) hinput
  have hopen : IsOpen (package.stateDomain ×ˢ Ioo
      (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε)) :=
    package.stateDomain_open.prod isOpen_Ioo
  have hinputCenter : input (initial, time) = (current, 0) := by
    simp only [input, current, sub_self]
  have hevent : input ⁻¹' (package.stateDomain ×ˢ Ioo
      (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε)) ∈ 𝓝 (initial, time) :=
    hinput.continuousAt.preimage_mem_nhds
      (by simpa only [hinputCenter] using hopen.mem_nhds hcenter)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hevent] with stateTime hstateTime
  have heq := package.globalGeodesicOrbit_eq_flow hstateTime.1 hstateTime.2
  calc
    globalGeodesicOrbit (I := I) (M := M) stateTime.1 stateTime.2 =
        globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time)
            (stateTime.2 - time) := by
      rw [globalGeodesicOrbit_add]
      congr 1
      ring
    _ = package.flow (globalGeodesicOrbit (I := I) (M := M) stateTime.1 time)
        (stateTime.2 - time) := heq

omit [CompleteSpace E] in
theorem globalGeodesicFlow_contMDiff_one [T2Space M] [CompactSpace M] :
    ContMDiff (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (globalGeodesicFlow (I := I) (M := M)) := by
  rintro ⟨initial, time⟩
  exact globalGeodesicFlow_contMDiffAt_one (I := I) (M := M) initial time

omit [CompleteSpace E] in
theorem globalGeodesicFlow_contMDiff_two [T2Space M] [CompactSpace M] :
    ContMDiff (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 2
      (globalGeodesicFlow (I := I) (M := M)) := by
  rintro ⟨initial, time⟩
  exact globalGeodesicFlow_contMDiffAt_two (I := I) (M := M) initial time

noncomputable def totalExpMap [T2Space M] [CompactSpace M]
    (initial : TangentBundle I M) : M :=
  (globalGeodesicOrbit (I := I) (M := M) initial 1).1

omit [CompleteSpace E] in
theorem totalExpMap_contMDiff_two [T2Space M] [CompactSpace M] :
    ContMDiff I.tangent I 2 (totalExpMap (I := I) (M := M)) := by
  intro initial
  exact (Bundle.contMDiffAt_proj (n := 2) (TangentSpace I)).comp initial
    (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) initial 1)

omit [CompleteSpace E] in
theorem totalExpMap_apply [T2Space M] [CompactSpace M]
    (p : M) (v : TangentSpace I p) :
    totalExpMap (I := I) (M := M) ⟨p, v⟩ = expMap (I := I) (M := M) p v :=
  rfl

omit [CompleteSpace E] in
noncomputable def normalExtChartOpenPartialHomeomorph
    (p : M) : OpenPartialHomeomorph M E where
  toPartialHomeomorph := {
    toPartialEquiv := extChartAt I p
    continuousOn_toFun := continuousOn_extChartAt p
    continuousOn_invFun := continuousOn_extChartAt_symm p
  }
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p

omit [CompleteSpace E] in
theorem coordinate_mem_zeroTangentState_target
    {p : M} {coordinate : E × E}
    (hcoordinate : coordinate.1 ∈ (extChartAt I p).target) :
    coordinate ∈ (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I p)).target := by
  rw [extChartAt_target] at hcoordinate ⊢
  rcases hcoordinate with ⟨hchart, base, hbase⟩
  constructor
  · apply (TangentBundle.mem_chart_target_iff
      (I.tangent.symm coordinate)
      (Submission.NormalNeighborhood.zeroTangentState I p)).2
    change I.symm coordinate.1 ∈ (chartAt H p).target
    exact hchart
  · refine ⟨(base, coordinate.2), ?_⟩
    change (I base, coordinate.2) = coordinate
    exact Prod.ext hbase rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem modelToTangent_tangentCoordChange_self
    (p x : M) (hx : x ∈ (extChartAt I p).source)
    (value : TangentSpace I x) :
    Submission.GeodesicODE.modelToTangent I p x
      (tangentCoordChange I x p x value) = value := by
  let trivialization := trivializationAt E (TangentSpace I) p
  have hbase : x ∈ trivialization.baseSet := by
    simpa [trivialization, extChartAt_source] using hx
  change (trivialization.linearEquivAt ℝ x hbase).symm
      (trivialization.linearEquivAt ℝ x hbase value) = value
  exact (trivialization.linearEquivAt ℝ x hbase).symm_apply_apply value

omit [CompleteSpace E] in
noncomputable def localExpC2InitialState
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    (velocity : E) : TangentBundle I M :=
  (extChartAt I.tangent (Submission.NormalNeighborhood.zeroTangentState I p)).symm
    (package.normalPackage.coordinatePackage.center, velocity)

omit [CompleteSpace E] in
theorem localExpC2InitialState_fst
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    (velocity : E) :
    (localExpC2InitialState (I := I) (M := M) package velocity).1 = p := by
  let coordinatePackage :=
    package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  let state := localExpC2InitialState (I := I) (M := M) package velocity
  have hcoordinateTarget : (coordinatePackage.center, velocity) ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p)).target :=
    coordinate_mem_zeroTangentState_target
      (by
        rw [coordinatePackage.center_eq]
        exact mem_extChartAt_target p)
  have hstateSource : state ∈ (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I p)).source :=
    (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I p)).map_target hcoordinateTarget
  have hstateBaseSource : state.1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff state
      (Submission.NormalNeighborhood.zeroTangentState I p)).mp (by
        simpa only [extChartAt_source] using hstateSource)
  have hright := (extChartAt I.tangent
    (Submission.NormalNeighborhood.zeroTangentState I p)).right_inv hcoordinateTarget
  have hfirst := congrArg Prod.fst hright
  rw [Submission.GeodesicODE.extChartAt_tangent_apply] at hfirst
  change extChartAt I p state.1 = coordinatePackage.center at hfirst
  apply (extChartAt I p).injOn hstateBaseSource (mem_extChartAt_source p)
  rw [hfirst, coordinatePackage.center_eq]

omit [CompleteSpace E] in
theorem localExpC2InitialState_snd
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    (velocity : E) :
    (localExpC2InitialState (I := I) (M := M) package velocity).2 =
      Submission.GeodesicODE.modelToTangent I p p velocity := by
  let coordinatePackage :=
    package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  let state := localExpC2InitialState (I := I) (M := M) package velocity
  have hcoordinateTarget : (coordinatePackage.center, velocity) ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p)).target :=
    coordinate_mem_zeroTangentState_target
      (by
        rw [coordinatePackage.center_eq]
        exact mem_extChartAt_target p)
  have hright := (extChartAt I.tangent
    (Submission.NormalNeighborhood.zeroTangentState I p)).right_inv hcoordinateTarget
  have hsecond := congrArg Prod.snd hright
  rw [Submission.GeodesicODE.extChartAt_tangent_apply] at hsecond
  change tangentCoordChange I state.1 p state.1 state.2 = velocity at hsecond
  have hfst := localExpC2InitialState_fst (I := I) (M := M) package velocity
  change state.2 = Submission.GeodesicODE.modelToTangent I p p velocity
  rw [show state.1 = p by exact hfst] at hsecond
  rw [← hsecond]
  exact (modelToTangent_tangentCoordChange_self
    (I := I) p p (mem_extChartAt_source p) state.2).symm

omit [CompleteSpace E] in
theorem localExpC2InitialState_mem_endpointSource
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E} (hvelocity : velocity ∈ package.sliceEquiv.source) :
    localExpC2InitialState (I := I) (M := M) package velocity ∈
      package.normalPackage.endpointEquiv.source := by
  let coordinatePackage :=
    package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  let tangentChart := normalExtChartOpenPartialHomeomorph (I := I.tangent)
    (Submission.NormalNeighborhood.zeroTangentState I p)
  let baseChart := normalExtChartOpenPartialHomeomorph (I := I) p
  have hslice := hvelocity
  rw [package.sliceEquiv_eq] at hslice
  change (coordinatePackage.center, velocity) ∈
      coordinatePackage.endpointEquiv.source ∧
    (coordinatePackage.endpointEquiv
      (coordinatePackage.center, velocity)).2 ∈ (extChartAt I p).target at hslice
  have hcoordinateSource := hslice.1
  have hcoordinateTarget : (coordinatePackage.center, velocity) ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p)).target :=
    coordinate_mem_zeroTangentState_target
      (by
        rw [coordinatePackage.center_eq]
        exact mem_extChartAt_target p)
  have hstateSource : localExpC2InitialState (I := I) (M := M) package velocity ∈
      tangentChart.source := by
    exact tangentChart.map_target hcoordinateTarget
  have hstateCoordinates :
      tangentChart (localExpC2InitialState (I := I) (M := M) package velocity) =
        (coordinatePackage.center, velocity) := by
    exact tangentChart.right_inv hcoordinateTarget
  rw [package.normalPackage.endpointEquiv_eq]
  change localExpC2InitialState (I := I) (M := M) package velocity ∈
    ((tangentChart.trans coordinatePackage.endpointEquiv).trans
      (baseChart.prod baseChart).symm).source
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    constructor
    · exact hstateSource
    · change tangentChart
          (localExpC2InitialState (I := I) (M := M) package velocity) ∈
        coordinatePackage.endpointEquiv.source
      rw [hstateCoordinates]
      exact hcoordinateSource
  · change coordinatePackage.endpointEquiv
        (tangentChart (localExpC2InitialState (I := I) (M := M) package velocity)) ∈
      (baseChart.prod baseChart).symm.source
    rw [hstateCoordinates, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.prod_target]
    constructor
    · have hfirst : (coordinatePackage.endpointEquiv
          (coordinatePackage.center, velocity)).1 = coordinatePackage.center := by
        rw [coordinatePackage.endpointEquiv_apply]
        rfl
      rw [hfirst, coordinatePackage.center_eq]
      exact (extChartAt I p).map_source (mem_extChartAt_source p)
    · exact hslice.2

omit [CompleteSpace E] in
theorem localExpC2InitialState_eq_initialState
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E} (hvelocity : velocity ∈ package.sliceEquiv.source)
    (hendpoint : package.sliceEquiv velocity ∈ package.normalPackage.neighborhood) :
    localExpC2InitialState (I := I) (M := M) package velocity =
      package.normalPackage.initialState p (package.sliceEquiv velocity) := by
  have hp : p ∈ package.normalPackage.neighborhood := by
    exact Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
      package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  apply package.normalPackage.initialState_unique hp hendpoint
  · exact localExpC2InitialState_mem_endpointSource
      (I := I) (M := M) package hvelocity
  · exact package.sliceEquiv_fixedCenter velocity

omit [CompleteSpace E] in
noncomputable def localExpC2Source
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    Set E :=
  package.sliceEquiv.source ∩
    package.sliceEquiv ⁻¹' package.normalPackage.neighborhood

omit [CompleteSpace E] in
theorem localExpC2Source_isOpen
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    IsOpen (localExpC2Source (I := I) (M := M) package) := by
  exact package.sliceEquiv.continuousOn.isOpen_inter_preimage
    package.sliceEquiv.open_source
    (Submission.NormalNeighborhood.totallyNormalNeighborhood_open
      package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)

omit [CompleteSpace E] in
theorem zero_mem_localExpC2Source
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    (0 : E) ∈ localExpC2Source (I := I) (M := M) package := by
  refine ⟨package.zero_mem_source, ?_⟩
  change package.sliceEquiv 0 ∈ package.normalPackage.neighborhood
  rw [package.map_zero]
  exact Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
    package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage

omit [CompleteSpace E] in
noncomputable def localExpC2Slice
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    OpenPartialHomeomorph E M :=
  package.sliceEquiv.restrOpen
    (localExpC2Source (I := I) (M := M) package)
    (localExpC2Source_isOpen (I := I) (M := M) package)

omit [CompleteSpace E] in
noncomputable def localExpC2TangentEquiv
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    E ≃L[ℝ] TangentSpace I p := by
  let time := package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage.time
  let scale : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 time
      (ne_of_gt package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage.time_pos))
  let trivialization := trivializationAt E (TangentSpace I) p
  have hbase : p ∈ trivialization.baseSet := by
    change p ∈ (chartAt H p).source
    exact mem_chart_source H p
  exact scale.trans (trivialization.continuousLinearEquivAt ℝ p hbase).symm

omit [CompleteSpace E] in
theorem localExpC2TangentEquiv_apply
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    (velocity : E) :
    localExpC2TangentEquiv (I := I) (M := M) package velocity =
      package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage.time •
        Submission.GeodesicODE.modelToTangent I p p velocity := by
  simp only [localExpC2TangentEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def]
  rw [map_smul]
  rfl

omit [CompleteSpace E] in
noncomputable def localExpMap
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    OpenPartialHomeomorph (TangentSpace I p) M :=
  (localExpC2TangentEquiv (I := I) (M := M) package).symm.toHomeomorph
    |>.toOpenPartialHomeomorph
    |>.trans (localExpC2Slice (I := I) (M := M) package)

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_eq_radialOrbit [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    EqOn (globalGeodesicOrbit (I := I) (M := M) (package.initialState x y))
      (package.radialOrbit x y)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) := by
  apply package.radialOrbit_unique hx hy
  · exact (globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M)
      (package.initialState x y)).isMIntegralCurveOn _
  · exact globalGeodesicOrbit_initial (I := I) (M := M) _

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_normal_endpoint [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    (globalGeodesicOrbit (I := I) (M := M) (package.initialState x y)
      package.coordinatePackage.toTotallyNormalCoordinatePackage.time).1 = y := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  have htime : coordinatePackage.time ∈
      Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    change coordinatePackage.time ∈
      Ioo (0 - coordinatePackage.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + coordinatePackage.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [coordinatePackage.intrinsicFlowPackage_epsilon]
    exact coordinatePackage.time_mem
  rw [globalGeodesicOrbit_eq_radialOrbit (I := I) (M := M) package hx hy
    htime]
  exact package.radialOrbit_end hx hy

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_localExpC2_endpoint [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E} (hvelocity : velocity ∈ package.sliceEquiv.source)
    (hendpoint : package.sliceEquiv velocity ∈ package.normalPackage.neighborhood) :
    (globalGeodesicOrbit (I := I) (M := M)
      (localExpC2InitialState (I := I) (M := M) package velocity)
      package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage.time).1 =
        package.sliceEquiv velocity := by
  rw [localExpC2InitialState_eq_initialState
    (I := I) (M := M) package hvelocity hendpoint]
  exact globalGeodesicOrbit_normal_endpoint
    (I := I) (M := M) package.normalPackage
      (Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
        package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)
      hendpoint

omit [CompleteSpace E] in
theorem expMap_localExpC2TangentEquiv [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E}
    (hvelocity : velocity ∈ localExpC2Source (I := I) (M := M) package) :
    expMap (I := I) (M := M) p
        (localExpC2TangentEquiv (I := I) (M := M) package velocity) =
      package.sliceEquiv velocity := by
  have hstate :
      (⟨p, Submission.GeodesicODE.modelToTangent I p p velocity⟩ :
        TangentBundle I M) =
        localExpC2InitialState (I := I) (M := M) package velocity := by
    apply Bundle.TotalSpace.ext
    · exact (localExpC2InitialState_fst
        (I := I) (M := M) package velocity).symm
    · exact heq_of_eq (localExpC2InitialState_snd
        (I := I) (M := M) package velocity).symm
  rw [localExpC2TangentEquiv_apply, expMap_smul]
  unfold geodesic
  rw [hstate]
  exact globalGeodesicOrbit_localExpC2_endpoint
    (I := I) (M := M) package hvelocity.1 hvelocity.2

omit [CompleteSpace E] in
theorem localExpMap_apply_tangentEquiv [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E}
    (hvelocity : velocity ∈ localExpC2Source (I := I) (M := M) package) :
    localExpMap (I := I) (M := M) package
        (localExpC2TangentEquiv (I := I) (M := M) package velocity) =
      expMap (I := I) (M := M) p
        (localExpC2TangentEquiv (I := I) (M := M) package velocity) := by
  simp only [localExpMap, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply,
    ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.symm_apply_apply, localExpC2Slice]
  exact (expMap_localExpC2TangentEquiv
    (I := I) (M := M) package hvelocity).symm

omit [CompleteSpace E] in
theorem localExpC2TangentEquiv_mem_localExpMap_source
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E}
    (hvelocity : velocity ∈ localExpC2Source (I := I) (M := M) package) :
    localExpC2TangentEquiv (I := I) (M := M) package velocity ∈
      (localExpMap (I := I) (M := M) package).source := by
  unfold localExpMap
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · exact Set.mem_univ _
  · change (localExpC2TangentEquiv (I := I) (M := M) package).symm
        (localExpC2TangentEquiv (I := I) (M := M) package velocity) ∈
      (localExpC2Slice (I := I) (M := M) package).source
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change velocity ∈ package.sliceEquiv.source ∩
      localExpC2Source (I := I) (M := M) package
    exact ⟨hvelocity.1, hvelocity⟩

omit [CompleteSpace E] in
theorem zero_mem_localExpMap_source
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    (0 : TangentSpace I p) ∈ (localExpMap (I := I) (M := M) package).source := by
  have hmem := localExpC2TangentEquiv_mem_localExpMap_source
    (I := I) (M := M) package
      (zero_mem_localExpC2Source (I := I) (M := M) package)
  simpa using hmem

omit [CompleteSpace E] in
theorem localExpMap_source_contains_ball
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (0 : TangentSpace I p) radius ⊆
        (localExpMap (I := I) (M := M) package).source := by
  exact Metric.mem_nhds_iff.mp
    ((localExpMap (I := I) (M := M) package).open_source.mem_nhds
      (zero_mem_localExpMap_source (I := I) (M := M) package))

omit [CompleteSpace E] in
theorem localExpMap_eq_expMap [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : TangentSpace I p}
    (hvelocity : velocity ∈ (localExpMap (I := I) (M := M) package).source) :
    localExpMap (I := I) (M := M) package velocity =
      expMap (I := I) (M := M) p velocity := by
  let coordinateVelocity :=
    (localExpC2TangentEquiv (I := I) (M := M) package).symm velocity
  have hsource := hvelocity
  unfold localExpMap at hsource
  rw [OpenPartialHomeomorph.trans_source] at hsource
  have hcoordinateSource := hsource.2
  change coordinateVelocity ∈
    (localExpC2Slice (I := I) (M := M) package).source at hcoordinateSource
  change coordinateVelocity ∈ package.sliceEquiv.source ∩
    localExpC2Source (I := I) (M := M) package at hcoordinateSource
  have happly := localExpMap_apply_tangentEquiv
    (I := I) (M := M) package hcoordinateSource.2
  change localExpMap (I := I) (M := M) package
      (localExpC2TangentEquiv (I := I) (M := M) package coordinateVelocity) =
    expMap (I := I) (M := M) p
      (localExpC2TangentEquiv (I := I) (M := M) package coordinateVelocity) at happly
  rw [show localExpC2TangentEquiv (I := I) (M := M) package coordinateVelocity =
      velocity from (localExpC2TangentEquiv (I := I) (M := M) package).apply_symm_apply
        velocity] at happly
  exact happly

omit [CompleteSpace E] in
theorem expMap_injectiveOn_localExpMap_source [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    Set.InjOn (expMap (I := I) (M := M) p)
      (localExpMap (I := I) (M := M) package).source := by
  intro first hfirst second hsecond heq
  apply (localExpMap (I := I) (M := M) package).injOn hfirst hsecond
  rw [localExpMap_eq_expMap (I := I) (M := M) package hfirst,
    localExpMap_eq_expMap (I := I) (M := M) package hsecond]
  exact heq

omit [CompleteSpace E] in
theorem base_mem_localExpMap_target [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    p ∈ (localExpMap (I := I) (M := M) package).target := by
  have hmap := (localExpMap (I := I) (M := M) package).map_source
    (zero_mem_localExpMap_source (I := I) (M := M) package)
  rw [localExpMap_eq_expMap (I := I) (M := M) package
    (zero_mem_localExpMap_source (I := I) (M := M) package), expMap_zero] at hmap
  exact hmap

omit [CompleteSpace E] in
theorem localExpMap_target_eq_neighborhood
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    (localExpMap (I := I) (M := M) package).target =
      package.normalPackage.neighborhood := by
  apply Set.Subset.antisymm
  · intro endpoint hendpoint
    let tangentVelocity :=
      (localExpMap (I := I) (M := M) package).symm endpoint
    let coordinateVelocity :=
      (localExpC2TangentEquiv (I := I) (M := M) package).symm tangentVelocity
    have htangentSource :=
      (localExpMap (I := I) (M := M) package).map_target hendpoint
    unfold localExpMap at htangentSource
    rw [OpenPartialHomeomorph.trans_source] at htangentSource
    have hcoordinateSource := htangentSource.2
    change coordinateVelocity ∈
      (localExpC2Slice (I := I) (M := M) package).source at hcoordinateSource
    change coordinateVelocity ∈ package.sliceEquiv.source ∩
      localExpC2Source (I := I) (M := M) package at hcoordinateSource
    have hnormal : package.sliceEquiv coordinateVelocity ∈
        package.normalPackage.neighborhood := hcoordinateSource.2.2
    have hright := (localExpMap (I := I) (M := M) package).right_inv hendpoint
    change package.sliceEquiv coordinateVelocity = endpoint at hright
    rwa [hright] at hnormal
  · intro endpoint hendpoint
    have hsliceTarget : endpoint ∈ package.sliceEquiv.target :=
      package.neighborhood_subset_target hendpoint
    let coordinateVelocity := package.sliceEquiv.symm endpoint
    have hcoordinateSource : coordinateVelocity ∈ package.sliceEquiv.source :=
      package.sliceEquiv.map_target hsliceTarget
    have hsliceRight : package.sliceEquiv coordinateVelocity = endpoint :=
      package.sliceEquiv.right_inv hsliceTarget
    have hlocalSource : coordinateVelocity ∈
        localExpC2Source (I := I) (M := M) package :=
      ⟨hcoordinateSource, by
        change package.sliceEquiv coordinateVelocity ∈ package.normalPackage.neighborhood
        rwa [hsliceRight]⟩
    have htarget := (localExpMap (I := I) (M := M) package).map_source
      (localExpC2TangentEquiv_mem_localExpMap_source
        (I := I) (M := M) package hlocalSource)
    have happly : localExpMap (I := I) (M := M) package
        (localExpC2TangentEquiv (I := I) (M := M) package coordinateVelocity) =
          package.sliceEquiv coordinateVelocity := by
      simp only [localExpMap, OpenPartialHomeomorph.trans_apply,
        Homeomorph.toOpenPartialHomeomorph_apply,
        ContinuousLinearEquiv.coe_toHomeomorph,
        ContinuousLinearEquiv.symm_apply_apply, localExpC2Slice]
      rfl
    rw [happly, hsliceRight] at htarget
    exact htarget

omit [CompleteSpace E] in
noncomputable def normalInitialVelocity [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    TangentSpace I x :=
  cast (congrArg (TangentSpace I) (package.initialState_fst hx hy))
    (package.initialState x y).2

omit [CompleteSpace E] in
theorem expMap_normal_endpoint [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    expMap (I := I) (M := M) x
        (package.coordinatePackage.toTotallyNormalCoordinatePackage.time •
          normalInitialVelocity (I := I) (M := M) package hx hy) = y := by
  have hstate :
      (⟨x, normalInitialVelocity (I := I) (M := M) package hx hy⟩ :
        TangentBundle I M) = package.initialState x y := by
    unfold normalInitialVelocity
    exact TotalSpace.mk_cast (F := E) (package.initialState_fst hx hy)
      (package.initialState x y).2
  rw [expMap_smul]
  unfold geodesic
  rw [hstate]
  exact globalGeodesicOrbit_normal_endpoint (I := I) (M := M) package hx hy

omit [CompleteSpace E] in
noncomputable def normalExpInput [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x : M} (hx : x ∈ package.neighborhood) (y : package.neighborhood) :
    TangentSpace I x :=
  package.coordinatePackage.toTotallyNormalCoordinatePackage.time •
    normalInitialVelocity (I := I) (M := M) package hx y.property

omit [CompleteSpace E] in
theorem localExpC2TangentEquiv_eq_normalExpInput [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.LocalExpC2Package I M p)
    {velocity : E}
    (hvelocity : velocity ∈ localExpC2Source (I := I) (M := M) package) :
    localExpC2TangentEquiv (I := I) (M := M) package velocity =
      normalExpInput (I := I) (M := M) package.normalPackage
        (Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
          package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)
        ⟨package.sliceEquiv velocity, hvelocity.2⟩ := by
  change velocity ∈ package.sliceEquiv.source ∩
    package.sliceEquiv ⁻¹' package.normalPackage.neighborhood at hvelocity
  let modelVelocity := Submission.GeodesicODE.modelToTangent I p p velocity
  have hlocalState :
      localExpC2InitialState (I := I) (M := M) package velocity =
        (⟨p, modelVelocity⟩ : TangentBundle I M) := by
    apply Bundle.TotalSpace.ext
    · exact localExpC2InitialState_fst (I := I) (M := M) package velocity
    · exact heq_of_eq (localExpC2InitialState_snd
        (I := I) (M := M) package velocity)
  have hinitialState := localExpC2InitialState_eq_initialState
    (I := I) (M := M) package hvelocity.1 hvelocity.2
  have hp : p ∈ package.normalPackage.neighborhood :=
    Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
      package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  have hnormalState :
      (⟨p, normalInitialVelocity (I := I) (M := M) package.normalPackage hp
        hvelocity.2⟩ : TangentBundle I M) =
          package.normalPackage.initialState p (package.sliceEquiv velocity) := by
    unfold normalInitialVelocity
    exact TotalSpace.mk_cast (F := E)
      (package.normalPackage.initialState_fst hp hvelocity.2)
      (package.normalPackage.initialState p (package.sliceEquiv velocity)).2
  have hstates :
      (⟨p, modelVelocity⟩ : TangentBundle I M) =
        ⟨p, normalInitialVelocity (I := I) (M := M) package.normalPackage hp
          hvelocity.2⟩ :=
    hlocalState.symm.trans (hinitialState.trans hnormalState.symm)
  have hvelocities : modelVelocity =
      normalInitialVelocity (I := I) (M := M) package.normalPackage hp
        hvelocity.2 := by
    injection hstates
  rw [localExpC2TangentEquiv_apply]
  unfold normalExpInput
  change package.normalPackage.coordinatePackage.time • modelVelocity =
    package.normalPackage.coordinatePackage.time •
      normalInitialVelocity (I := I) (M := M) package.normalPackage hp hvelocity.2
  exact congrArg (fun value => package.normalPackage.coordinatePackage.time • value)
    hvelocities

omit [CompleteSpace E] in
theorem normalExpInput_norm_eq_coordinateDistance [T2Space M] [CompactSpace M]
    {p : M}
    (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    ‖normalExpInput (I := I) (M := M) package hx ⟨y, hy⟩‖ =
      package.coordinatePackage.toTotallyNormalCoordinatePackage.time *
        Real.sqrt (Submission.NormalNeighborhood.coordinateEnergy I M p
          (package.coordinatePackage.toTotallyNormalCoordinatePackage.initialState
            (extChartAt I p x) (extChartAt I p y))) := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let baseInitial := package.initialState x y
  let normalVelocity := normalInitialVelocity
    (I := I) (M := M) package hx hy
  have hbaseSource : baseInitial ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p)).source := by
    have hcoordinatePosition :
        (lower.initialState (extChartAt I p x) (extChartAt I p y)).1 ∈
          (extChartAt I p).target :=
      lower.flowPackage.stateDomain_fst_mem_chartTarget
        (lower.initialState_mem_flowDomain
          hx.2 hy.2)
    have hcoordinateTangent :=
      Submission.NormalNeighborhood.coordinateState_mem_zeroTangentChartTarget
        hcoordinatePosition
    change (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I p)).symm
        (lower.initialState (extChartAt I p x) (extChartAt I p y)) ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p)).source
    exact (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I p)).map_target
        hcoordinateTangent
  have hbaseEnergy := coordinateEnergy_extChartAt_tangent
    (I := I) (M := M)
    (Submission.NormalNeighborhood.zeroTangentState I p)
    baseInitial hbaseSource
  rw [package.initialState_coordinates hx hy] at hbaseEnergy
  have hbaseEnergy' :
      Submission.NormalNeighborhood.coordinateEnergy I M p
          (lower.initialState (extChartAt I p x) (extChartAt I p y)) =
        tangentEnergy (I := I) (M := M) baseInitial := by
    simpa only [Submission.NormalNeighborhood.zeroTangentState, lower] using hbaseEnergy
  have hnormalState :
      (⟨x, normalVelocity⟩ : TangentBundle I M) = baseInitial := by
    dsimp only [normalVelocity]
    unfold normalInitialVelocity
    exact TotalSpace.mk_cast (F := E) (package.initialState_fst hx hy)
      (package.initialState x y).2
  have hnormalEnergy := congrArg (tangentEnergy (I := I) (M := M)) hnormalState
  have hnormalNorm : ‖normalVelocity‖ = Real.sqrt
      (Submission.NormalNeighborhood.coordinateEnergy I M p
        (lower.initialState (extChartAt I p x) (extChartAt I p y))) := by
    rw [hbaseEnergy', ← hnormalEnergy]
    simp only [tangentEnergy, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  unfold normalExpInput
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos lower.time_pos]
  exact congrArg (fun value => lower.time * value) hnormalNorm

omit [CompleteSpace E] in
theorem expMap_normalExpInput [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x : M} (hx : x ∈ package.neighborhood) (y : package.neighborhood) :
    expMap (I := I) (M := M) x (normalExpInput (I := I) (M := M) package hx y) = y := by
  exact expMap_normal_endpoint (I := I) (M := M) package hx y.property

omit [CompleteSpace E] in
theorem normalExpInput_injective [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x : M} (hx : x ∈ package.neighborhood) :
    Function.Injective (normalExpInput (I := I) (M := M) package hx) := by
  intro first second heq
  apply Subtype.ext
  have hendpoint := congrArg (expMap (I := I) (M := M) x) heq
  simpa only [expMap_normalExpInput] using hendpoint

omit [CompleteSpace E] in
noncomputable def normalExpImage [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x : M} (hx : x ∈ package.neighborhood) : Set (TangentSpace I x) :=
  Set.range (normalExpInput (I := I) (M := M) package hx)

omit [CompleteSpace E] in
theorem expMap_injectiveOn_normalExpImage [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x : M} (hx : x ∈ package.neighborhood) :
    Set.InjOn (expMap (I := I) (M := M) x)
      (normalExpImage (I := I) (M := M) package hx) := by
  rintro _ ⟨first, rfl⟩ _ ⟨second, rfl⟩ heq
  have hsubtype : first = second := by
    apply Subtype.ext
    simpa only [expMap_normalExpInput] using heq
  exact congrArg (normalExpInput (I := I) (M := M) package hx) hsubtype

omit [CompleteSpace E] in
theorem expMap_normalExpImage_eq_neighborhood [T2Space M] [CompactSpace M]
    {p : M} (package : Submission.NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {x : M} (hx : x ∈ package.neighborhood) :
    expMap (I := I) (M := M) x ''
        normalExpImage (I := I) (M := M) package hx = package.neighborhood := by
  ext y
  constructor
  · rintro ⟨_, ⟨endpoint, rfl⟩, rfl⟩
    simpa only [expMap_normalExpInput] using endpoint.property
  · intro hy
    let endpoint : package.neighborhood := ⟨y, hy⟩
    exact ⟨normalExpInput (I := I) (M := M) package hx endpoint,
      ⟨endpoint, rfl⟩, by simp only [endpoint, expMap_normalExpInput]⟩

end Submission.SphereTheorem
