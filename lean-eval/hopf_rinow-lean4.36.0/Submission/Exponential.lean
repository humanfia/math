import Submission.GeodesicExtension

open Bundle Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Submission.Exponential

structure RadialExtensionData
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (p : M) (v : TangentSpace I p) where
  scale : ℝ
  scale_pos : 0 < scale
  localLift : ℝ → TangentBundle I M
  localRadius : ℝ
  localRadius_pos : 0 < localRadius
  localIntegral : IsMIntegralCurveOn localLift (GeodesicODE.geodesicSpray I M)
    (Ioo (-localRadius) localRadius)
  localInitial : localLift 0 =
    GeodesicFlow.fiberScale I scale (⟨p, v⟩ : TangentBundle I M)
  time : ℝ
  time_pos : 0 < time
  time_lt_localRadius : time < localRadius
  extension : ℝ → M
  extensionSpeed : NNReal
  extensionSpeed_pos : 0 < (extensionSpeed : ℝ)
  extensionLocal : ∀ t₀ : ℝ, ∃ δ > (0 : ℝ),
    ∀ s t : ℝ, |s - t₀| < δ → |t - t₀| < δ →
      edist (extension s) (extension t) =
        (extensionSpeed : ENNReal) * ENNReal.ofReal |t - s|
  extension_eq : EqOn extension (fun t => (localLift t).1) (Ioo 0 time)

abbrev HasGlobalSprayOrbits
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :=
  ∀ state : TangentBundle I M,
    ∃ orbit : ℝ → TangentBundle I M,
      orbit 0 = state ∧
      IsMIntegralCurve orbit (GeodesicODE.geodesicSpray I M)

set_option maxHeartbeats 8000000 in
theorem exists_radialExtension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) :
    Nonempty (RadialExtensionData I M p v) := by
  let package := (NormalNeighborhood.totallyNormal_manifold_local_equiv_two I M p).some
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨innerRadius, hinnerRadius, hinner, hsegments⟩ :=
    NormalNeighborhood.stronglyConvex_ball package.coordinatePackage
  let innerNeighborhood : Set M :=
    (chartAt H p).source ∩ extChartAt I p ⁻¹' ball lower.center innerRadius
  have hinnerNeighborhoodOpen : IsOpen innerNeighborhood :=
    isOpen_extChartAt_preimage p isOpen_ball
  have hpInner : p ∈ innerNeighborhood := by
    constructor
    · exact mem_chart_source H p
    · change extChartAt I p p ∈ ball lower.center innerRadius
      rw [lower.center_eq]
      exact mem_ball_self hinnerRadius
  let scaled : ℝ → TangentBundle I M := fun scale =>
    GeodesicFlow.fiberScale I scale (⟨p, v⟩ : TangentBundle I M)
  have hscaledContinuous : Continuous scaled := by
    change Continuous ((fun data : ℝ × TangentBundle I M =>
      GeodesicFlow.fiberScale I data.1 data.2) ∘
        fun scale : ℝ => (scale, (⟨p, v⟩ : TangentBundle I M)))
    exact (GeodesicFlow.fiberScale_joint_continuous I).comp
      (continuous_id.prodMk continuous_const)
  have hscaledZero : scaled 0 = NormalNeighborhood.zeroTangentState I p := by
    change (⟨p, (0 : ℝ) • v⟩ : TangentBundle I M) = ⟨p, 0⟩
    exact TotalSpace.ext rfl (by simp)
  have hzeroSource : NormalNeighborhood.zeroTangentState I p ∈
      package.endpointEquiv.source :=
    GeodesicExtension.zeroTangentState_mem_endpointSource package
  have hsourceNhd : scaled ⁻¹' package.endpointEquiv.source ∈ 𝓝 0 := by
    apply hscaledContinuous.continuousAt.preimage_mem_nhds
    rw [hscaledZero]
    exact package.endpointEquiv.open_source.mem_nhds hzeroSource
  have hendpointContinuous : ContinuousAt (fun scale =>
      package.endpointEquiv (scaled scale)) 0 := by
    have hcontinuousAt : ContinuousAt package.endpointEquiv
        (NormalNeighborhood.zeroTangentState I p) :=
      (package.endpointEquiv.continuousOn _ hzeroSource).continuousAt
        (package.endpointEquiv.open_source.mem_nhds hzeroSource)
    exact hcontinuousAt.comp_of_eq hscaledContinuous.continuousAt hscaledZero
  have hendpointZero : package.endpointEquiv (scaled 0) = (p, p) := by
    rw [hscaledZero]
    exact package.endpointEquiv_zeroTangentState
  have hendpointNhd : (fun scale => package.endpointEquiv (scaled scale)) ⁻¹'
      (innerNeighborhood ×ˢ innerNeighborhood) ∈ 𝓝 0 := by
    apply hendpointContinuous.preimage_mem_nhds
    rw [hendpointZero]
    exact (hinnerNeighborhoodOpen.prod hinnerNeighborhoodOpen).mem_nhds
      ⟨hpInner, hpInner⟩
  have hgoodNhd : {scale | scaled scale ∈ package.endpointEquiv.source ∧
      package.endpointEquiv (scaled scale) ∈
        innerNeighborhood ×ˢ innerNeighborhood} ∈ 𝓝 0 := by
    change ({scale | scaled scale ∈ package.endpointEquiv.source} ∩
      {scale | package.endpointEquiv (scaled scale) ∈
        innerNeighborhood ×ˢ innerNeighborhood}) ∈ 𝓝 0
    exact Filter.inter_mem hsourceNhd hendpointNhd
  obtain ⟨radius, hradius, hgoodBall⟩ := Metric.mem_nhds_iff.mp hgoodNhd
  let scale := radius / 2
  have hscalePos : 0 < scale := div_pos hradius (by norm_num)
  have hscaleBall : scale ∈ ball (0 : ℝ) radius := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hscalePos]
    dsimp only [scale]
    linarith
  have hgood := hgoodBall hscaleBall
  let initial := scaled scale
  let endpoints := package.endpointEquiv initial
  have hinitialSource : initial ∈ package.endpointEquiv.source := hgood.1
  have hXInner : endpoints.1 ∈ innerNeighborhood := hgood.2.1
  have hYInner : endpoints.2 ∈ innerNeighborhood := hgood.2.2
  have hX : endpoints.1 ∈ package.neighborhood := by
    exact ⟨hXInner.1, hinner hXInner.2⟩
  have hY : endpoints.2 ∈ package.neighborhood := by
    exact ⟨hYInner.1, hinner hYInner.2⟩
  have hinitial : initial = package.initialState endpoints.1 endpoints.2 :=
    package.initialState_unique hX hY hinitialSource rfl
  obtain ⟨hsmooth, hstart, hend, hcontained, hlength, hdist⟩ :=
    hsegments (extChartAt I p endpoints.1) hXInner.2
      (extChartAt I p endpoints.2) hYInner.2
  have hXChart : endpoints.1 ∈ (extChartAt I p).source := by
    simpa only [extChartAt_source] using hXInner.1
  have hYChart : endpoints.2 ∈ (extChartAt I p).source := by
    simpa only [extChartAt_source] using hYInner.1
  have hglobal : Manifold.pathELength I
      (lower.radialPathBetween (extChartAt I p endpoints.1)
        (extChartAt I p endpoints.2)) 0 lower.time =
      Manifold.riemannianEDist I
        (lower.radialPathBetween (extChartAt I p endpoints.1)
          (extChartAt I p endpoints.2) 0)
        (lower.radialPathBetween (extChartAt I p endpoints.1)
          (extChartAt I p endpoints.2) lower.time) := by
    rw [hstart, hend, (extChartAt I p).left_inv hXChart,
      (extChartAt I p).left_inv hYChart]
    simpa only [(extChartAt I p).left_inv hXChart,
      (extChartAt I p).left_inv hYChart] using hlength
  obtain ⟨speed, hlocal⟩ := NormalNeighborhood.projectedOrbit_isGeodesic
    lower (hinner hXInner.2) (hinner hYInner.2) hglobal
  obtain ⟨extension, hextensionGeodesic, hextensionEq⟩ :=
    hcomplete 0 lower.time
      (lower.radialPathBetween (extChartAt I p endpoints.1)
        (extChartAt I p endpoints.2)) lower.time_pos ⟨speed, hlocal⟩
  obtain ⟨extensionSpeed, hextensionLocal⟩ := hextensionGeodesic
  have hinitialBase : initial.1 = p := by
    rfl
  have hinitialChart : initial.1 ∈ (extChartAt I p).source := by
    rw [hinitialBase]
    exact mem_extChartAt_source p
  have henergy : NormalNeighborhood.coordinateEnergy I M p
      (lower.initialState (extChartAt I p endpoints.1)
        (extChartAt I p endpoints.2)) = ‖initial.2‖ ^ 2 := by
    rw [← package.initialState_coordinates hX hY, ← hinitial]
    exact GeodesicExtension.coordinateEnergy_eq_norm_sq p initial hinitialChart
  have hinitialVelocity : initial.2 = scale • v := by
    rfl
  have hinitialVelocityNe : initial.2 ≠ 0 := by
    rw [hinitialVelocity]
    exact smul_ne_zero hscalePos.ne' hv
  have henergyPos : 0 < NormalNeighborhood.coordinateEnergy I M p
      (lower.initialState (extChartAt I p endpoints.1)
        (extChartAt I p endpoints.2)) := by
    rw [henergy]
    positivity
  have hextensionSpeedPos : 0 < (extensionSpeed : ℝ) := by
    by_contra hnot
    have hspeedZero : extensionSpeed = 0 := by
      apply NNReal.coe_eq_zero.mp
      exact le_antisymm (le_of_not_gt hnot) extensionSpeed.2
    let midpoint := lower.time / 2
    obtain ⟨δ, hδ, hdistance⟩ := hextensionLocal midpoint
    let step := min (δ / 2) (lower.time / 4)
    have hstep : 0 < step := lt_min (div_pos hδ (by norm_num))
      (div_pos lower.time_pos (by norm_num))
    have hstepδ : step < δ :=
      (min_le_left _ _).trans_lt (by linarith [hδ])
    have hstepTime : step < lower.time / 2 :=
      (min_le_right _ _).trans_lt (by linarith [lower.time_pos])
    have hmidpoint : midpoint ∈ Ioo 0 lower.time := by
      dsimp only [midpoint]
      constructor <;> linarith [lower.time_pos]
    have hnext : midpoint + step ∈ Ioo 0 lower.time := by
      constructor
      · linarith [hmidpoint.1, hstep]
      · dsimp only [midpoint] at hstepTime ⊢
        linarith
    have hpositive : 0 < edist (extension midpoint) (extension (midpoint + step)) := by
      rw [hextensionEq midpoint hmidpoint, hextensionEq (midpoint + step) hnext,
        IsRiemannianManifold.out (I := I),
        hdist midpoint ⟨hmidpoint.1.le, hmidpoint.2.le⟩
          (midpoint + step) ⟨hnext.1.le, hnext.2.le⟩]
      rw [ENNReal.ofReal_pos]
      apply mul_pos
      · rw [abs_pos, sub_ne_zero]
        exact ne_of_gt (lt_add_of_pos_right midpoint hstep)
      · exact Real.sqrt_pos.2 henergyPos
    have hzeroDistance := hdistance midpoint (midpoint + step)
      (by simpa using hδ)
      (by simpa only [add_sub_cancel_left, abs_of_pos hstep] using hstepδ)
    rw [hspeedZero, ENNReal.coe_zero, zero_mul] at hzeroDistance
    rw [hzeroDistance] at hpositive
    exact (lt_irrefl 0 hpositive)
  let localLift := package.radialOrbit endpoints.1 endpoints.2
  have htimeRadius : lower.time <
      package.intrinsicFlowPackage.coordinatePackage.variation.ε := by
    change lower.time <
      lower.intrinsicFlowPackage.coordinatePackage.variation.ε
    rw [lower.intrinsicFlowPackage_epsilon]
    simpa only [zero_add] using lower.time_mem.2
  refine ⟨{
    scale := scale
    scale_pos := hscalePos
    localLift := localLift
    localRadius := package.intrinsicFlowPackage.coordinatePackage.variation.ε
    localRadius_pos := package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos
    localIntegral := by
      simpa only [localLift, zero_sub, zero_add] using
        package.radialOrbit_isMIntegralCurveOn hX hY
    localInitial := by
      change package.radialOrbit endpoints.1 endpoints.2 0 = initial
      rw [NormalNeighborhood.radialOrbit_zero package hX hY, ← hinitial]
    time := lower.time
    time_pos := lower.time_pos
    time_lt_localRadius := htimeRadius
    extension := extension
    extensionSpeed := extensionSpeed
    extensionSpeed_pos := hextensionSpeedPos
    extensionLocal := hextensionLocal
    extension_eq := by
      intro t ht
      have htime : t ∈ Icc
          (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
          (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
        constructor
        · linarith [ht.1,
            package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos]
        · simpa only [zero_add] using ht.2.le.trans htimeRadius.le
      exact (hextensionEq t ht).trans
        (NormalNeighborhood.radialOrbit_fst_eq_radialPathBetween package hX hY htime).symm
  }⟩

set_option maxHeartbeats 8000000 in
theorem RadialExtensionData.hasGlobalLift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p : M} {v : TangentSpace I p} (data : RadialExtensionData I M p v) :
    ∃ orbit : ℝ → TangentBundle I M,
      orbit 0 = GeodesicFlow.fiberScale I data.scale
        (⟨p, v⟩ : TangentBundle I M) ∧
      IsMIntegralCurve orbit (GeodesicODE.geodesicSpray I M) := by
  let scaledState := GeodesicFlow.fiberScale I data.scale
    (⟨p, v⟩ : TangentBundle I M)
  letI : T2Space (TangentBundle I M) :=
    GeodesicFlow.totalSpace_t2Space (fun x : M => TangentSpace I x)
  apply (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo
    (GeodesicODE.geodesicSpray_contMDiff I M) scaledState).2
  intro requested
  let radius := max (|requested| + 1) (data.localRadius + 1)
  have hradiusLocal : data.localRadius < radius := by
    exact lt_of_lt_of_le (lt_add_one data.localRadius) (le_max_right _ _)
  have hrequestedRadius : requested < radius := by
    exact (le_abs_self requested).trans_lt
      ((lt_add_one |requested|).trans_le (le_max_left _ _))
  have hradiusPos : 0 < radius :=
    data.localRadius_pos.trans hradiusLocal
  have hextensionRestricted : ∀ t₀ ∈ Ioo (-radius) radius,
      ∃ δ > (0 : ℝ), ∀ s t : ℝ,
        s ∈ Ioo (max (-radius) (t₀ - δ)) (min radius (t₀ + δ)) →
        t ∈ Ioo (max (-radius) (t₀ - δ)) (min radius (t₀ + δ)) →
        edist (data.extension s) (data.extension t) =
          (data.extensionSpeed : ENNReal) * ENNReal.ofReal |t - s| := by
    intro t₀ _
    obtain ⟨δ, hδ, hlocal⟩ := data.extensionLocal t₀
    refine ⟨δ, hδ, ?_⟩
    intro s t hs ht
    apply hlocal s t
    · rw [abs_lt]
      have hlower : t₀ - δ < s := (le_max_right _ _).trans_lt hs.1
      have hupper : s < t₀ + δ := hs.2.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    · rw [abs_lt]
      have hlower : t₀ - δ < t := (le_max_right _ _).trans_lt ht.1
      have hupper : t < t₀ + δ := ht.2.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨⟨lift, hlift, hprojection, _, _⟩⟩ :=
    NormalNeighborhood.restrictedGeodesic_hasLift
      (I := I) (M := M) hextensionRestricted data.extensionSpeed_pos
  let middle := data.time / 2
  have hmiddleTime : middle ∈ Ioo 0 data.time := by
    dsimp only [middle]
    constructor <;> linarith [data.time_pos]
  have hmiddleLocal : middle ∈ Ioo (-data.localRadius) data.localRadius := by
    constructor
    · linarith [hmiddleTime.1, data.localRadius_pos]
    · exact hmiddleTime.2.trans data.time_lt_localRadius
  have hmiddleRadius : middle ∈ Ioo (-radius) radius := by
    constructor
    · linarith [hmiddleLocal.1, hradiusLocal]
    · exact hmiddleLocal.2.trans hradiusLocal
  have hlocalOnTime : IsMIntegralCurveOn data.localLift
      (GeodesicODE.geodesicSpray I M) (Ioo 0 data.time) :=
    data.localIntegral.mono fun t ht => by
      constructor
      · linarith [ht.1, data.localRadius_pos]
      · exact ht.2.trans data.time_lt_localRadius
  have hsameMiddle : lift middle = data.localLift middle := by
    apply GeodesicExtension.sprayLifts_eq_at
      isOpen_Ioo isOpen_Ioo hmiddleRadius hmiddleTime hlift hlocalOnTime
      hprojection
    intro t ht
    exact (data.extension_eq ht).symm
  have hliftLocal : IsMIntegralCurveOn lift
      (GeodesicODE.geodesicSpray I M)
      (Ioo (-data.localRadius) data.localRadius) :=
    hlift.mono (Ioo_subset_Ioo (neg_le_neg hradiusLocal.le) hradiusLocal.le)
  have hagree := GeodesicFlow.localOrbit_unique I M hmiddleLocal
    hliftLocal data.localIntegral hsameMiddle
  have hzeroLocal : (0 : ℝ) ∈ Ioo (-data.localRadius) data.localRadius := by
    constructor <;> linarith [data.localRadius_pos]
  refine ⟨lift, (hagree hzeroLocal).trans data.localInitial, ?_⟩
  exact hlift.mono (Ioo_subset_Ioo
    (by linarith [hrequestedRadius]) hrequestedRadius.le)

set_option maxHeartbeats 8000000 in
theorem localOrbit_global_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M) :
    HasGlobalSprayOrbits I M := by
  rintro state
  rcases state with ⟨p, v⟩
  by_cases hv : v = 0
  · subst v
    obtain ⟨localOrbitCurve, hlocalZero, hlocalAt⟩ :=
      GeodesicFlow.localOrbit I M
        (NormalNeighborhood.zeroTangentState I p) 0
    obtain ⟨ε, hε, hlocalOn⟩ := isMIntegralCurveAt_iff'.mp hlocalAt
    let orbit : ℝ → TangentBundle I M :=
      GeodesicFlow.fiberScale I 0 ∘ localOrbitCurve ∘ (· * 0)
    have horbitOn := GeodesicFlow.orbit_timeRescale I M 0 hlocalOn
    have horbit : IsMIntegralCurve orbit (GeodesicODE.geodesicSpray I M) := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      change IsMIntegralCurveOn
        (GeodesicFlow.fiberScale I 0 ∘ localOrbitCurve ∘ (· * 0))
        (GeodesicODE.geodesicSpray I M) univ
      apply horbitOn.mono
      intro t _
      change t * 0 ∈ ball 0 ε
      simpa only [mul_zero] using mem_ball_self hε
    refine ⟨orbit, ?_, horbit⟩
    change GeodesicFlow.fiberScale I 0 (localOrbitCurve (0 * 0)) =
      NormalNeighborhood.zeroTangentState I p
    rw [zero_mul, hlocalZero]
    change (⟨p, (0 : ℝ) • (0 : TangentSpace I p)⟩ : TangentBundle I M) = ⟨p, 0⟩
    congr 1
    exact zero_smul ℝ (0 : TangentSpace I p)
  · let data := (exists_radialExtension hcomplete p v hv).some
    obtain ⟨scaledOrbit, hscaledZero, hscaledOrbit⟩ := data.hasGlobalLift
    let inverseScale := data.scale⁻¹
    let orbit : ℝ → TangentBundle I M :=
      GeodesicFlow.fiberScale I inverseScale ∘ scaledOrbit ∘ (· * inverseScale)
    have horbitOn := GeodesicFlow.orbit_timeRescale I M inverseScale
      (hscaledOrbit.isMIntegralCurveOn univ)
    have horbit : IsMIntegralCurve orbit (GeodesicODE.geodesicSpray I M) := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      change IsMIntegralCurveOn
        (GeodesicFlow.fiberScale I inverseScale ∘ scaledOrbit ∘ (· * inverseScale))
        (GeodesicODE.geodesicSpray I M) univ
      apply horbitOn.mono
      intro t _
      exact mem_univ (t * inverseScale)
    refine ⟨orbit, ?_, horbit⟩
    change GeodesicFlow.fiberScale I inverseScale
      (scaledOrbit (0 * inverseScale)) = (⟨p, v⟩ : TangentBundle I M)
    rw [zero_mul, hscaledZero]
    change (⟨p, inverseScale • data.scale • v⟩ : TangentBundle I M) = ⟨p, v⟩
    exact TotalSpace.ext rfl (by
      rw [heq_iff_eq]
      change inverseScale • data.scale • v = v
      rw [← mul_smul]
      simp only [inverseScale, inv_mul_cancel₀ data.scale_pos.ne', one_smul])

noncomputable def localFlowPackageAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (state : TangentBundle I M) :
    GeodesicFlow.IntrinsicLocalFlowPackage I M state 0 := by
  refine ⟨Classical.choice (GeodesicFlow.exists_chartLocalFlowPackage I M state.1
    (GeodesicODE.centeredStateCoordinates I state) ?_ 0)⟩
  exact ⟨mem_extChartAt_target state.1, mem_univ _⟩

theorem globalOrbit_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {state : TangentBundle I M} {first second : ℝ → TangentBundle I M}
    (hfirstZero : first 0 = state) (hsecondZero : second 0 = state)
    (hfirst : IsMIntegralCurve first (GeodesicODE.geodesicSpray I M))
    (hsecond : IsMIntegralCurve second (GeodesicODE.geodesicSpray I M)) :
    first = second := by
  funext t
  let radius := |t| + 1
  have hzero : (0 : ℝ) ∈ Ioo (-radius) radius := by
    dsimp only [radius]
    constructor <;> linarith [abs_nonneg t]
  have ht : t ∈ Ioo (-radius) radius := by
    dsimp only [radius]
    exact abs_lt.mp (lt_add_one |t|)
  exact GeodesicFlow.localOrbit_unique I M hzero
    (hfirst.isMIntegralCurveOn _) (hsecond.isMIntegralCurveOn _)
    (hfirstZero.trans hsecondZero.symm) ht

theorem integralCurve_unique_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {first second : ℝ → TangentBundle I M} {t₀ : ℝ}
    (hfirst : IsMIntegralCurve first (GeodesicODE.geodesicSpray I M))
    (hsecond : IsMIntegralCurve second (GeodesicODE.geodesicSpray I M))
    (heq : first t₀ = second t₀) : first = second := by
  let firstShift : ℝ → TangentBundle I M := first ∘ (· + t₀)
  let secondShift : ℝ → TangentBundle I M := second ∘ (· + t₀)
  have hfirstShift : IsMIntegralCurve firstShift (GeodesicODE.geodesicSpray I M) :=
    hfirst.comp_add t₀
  have hsecondShift : IsMIntegralCurve secondShift (GeodesicODE.geodesicSpray I M) :=
    hsecond.comp_add t₀
  have hshiftEq : firstShift = secondShift := globalOrbit_unique
    (state := first t₀) (by simp [firstShift]) (by simpa [secondShift] using heq.symm)
    hfirstShift hsecondShift
  funext t
  have hvalue := congrFun hshiftEq (t - t₀)
  simpa only [firstShift, secondShift, Function.comp_apply, sub_add_cancel] using hvalue

noncomputable def globalOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (state : TangentBundle I M) :
    ℝ → TangentBundle I M :=
  Classical.choose (hglobal state)

theorem globalOrbit_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (state : TangentBundle I M) :
    globalOrbit I M hglobal state 0 = state :=
  (Classical.choose_spec (hglobal state)).1

theorem globalOrbit_isMIntegralCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (state : TangentBundle I M) :
    IsMIntegralCurve (globalOrbit I M hglobal state)
      (GeodesicODE.geodesicSpray I M) :=
  (Classical.choose_spec (hglobal state)).2

theorem globalOrbit_choice_independent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (state : TangentBundle I M)
    {orbit : ℝ → TangentBundle I M} (horbitZero : orbit 0 = state)
    (horbit : IsMIntegralCurve orbit (GeodesicODE.geodesicSpray I M)) :
    globalOrbit I M hglobal state = orbit :=
  globalOrbit_unique (globalOrbit_zero hglobal state) horbitZero
    (globalOrbit_isMIntegralCurve hglobal state) horbit

theorem globalOrbit_eq_localFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M)
    {center initial : TangentBundle I M}
    (package : GeodesicFlow.IntrinsicLocalFlowPackage I M center 0)
    (hinitial : initial ∈ package.stateDomain) {t : ℝ}
    (ht : t ∈ Ioo (-package.coordinatePackage.variation.ε)
      package.coordinatePackage.variation.ε) :
    globalOrbit I M hglobal initial t = package.flow initial t := by
  have horbit := (globalOrbit_isMIntegralCurve hglobal initial).isMIntegralCurveOn
    (Ioo (0 - package.coordinatePackage.variation.ε)
      (0 + package.coordinatePackage.variation.ε))
  have hagree := package.flow_unique hinitial horbit (globalOrbit_zero hglobal initial)
  exact hagree (by simpa only [zero_sub, zero_add] using ht)

theorem globalOrbit_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (state : TangentBundle I M) (s t : ℝ) :
    globalOrbit I M hglobal (globalOrbit I M hglobal state s) t =
      globalOrbit I M hglobal state (t + s) := by
  let shifted := globalOrbit I M hglobal state ∘ (· + s)
  have hshifted : IsMIntegralCurve shifted (GeodesicODE.geodesicSpray I M) :=
    (globalOrbit_isMIntegralCurve hglobal state).comp_add s
  have hshiftedZero : shifted 0 = globalOrbit I M hglobal state s := by
    simp only [shifted, Function.comp_apply, zero_add]
  have heq := globalOrbit_choice_independent hglobal
    (globalOrbit I M hglobal state s) hshiftedZero hshifted
  rw [heq]
  rfl

theorem globalOrbit_fiberScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (state : TangentBundle I M)
    (scale time : ℝ) :
    globalOrbit I M hglobal (GeodesicFlow.fiberScale I scale state) time =
      GeodesicFlow.fiberScale I scale
        (globalOrbit I M hglobal state (time * scale)) := by
  let orbit := globalOrbit I M hglobal state
  let rescaled : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I scale ∘ orbit ∘ (· * scale)
  have hrescaledOn := GeodesicFlow.orbit_timeRescale I M scale
    ((globalOrbit_isMIntegralCurve hglobal state).isMIntegralCurveOn univ)
  have hrescaled : IsMIntegralCurve rescaled (GeodesicODE.geodesicSpray I M) := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    change IsMIntegralCurveOn
      (GeodesicFlow.fiberScale I scale ∘ orbit ∘ (· * scale))
      (GeodesicODE.geodesicSpray I M) univ
    apply hrescaledOn.mono
    intro parameter _
    exact mem_univ (parameter * scale)
  have hrescaledZero : rescaled 0 = GeodesicFlow.fiberScale I scale state := by
    simp only [rescaled, Function.comp_apply, zero_mul, orbit]
    rw [globalOrbit_zero]
  have heq := globalOrbit_choice_independent hglobal
    (GeodesicFlow.fiberScale I scale state) hrescaledZero hrescaled
  rw [heq]
  rfl

set_option maxHeartbeats 8000000 in
theorem globalFlow_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (time : ℝ) :
    Continuous (fun state : TangentBundle I M => globalOrbit I M hglobal state time) := by
  rw [continuous_iff_continuousAt]
  intro state₀
  let good : Set ℝ := {t | ContinuousAt
    (fun state : TangentBundle I M => globalOrbit I M hglobal state t) state₀}
  have hzero : (0 : ℝ) ∈ good := by
    change ContinuousAt
      (fun state : TangentBundle I M => globalOrbit I M hglobal state 0) state₀
    have heq : (fun state : TangentBundle I M =>
        globalOrbit I M hglobal state 0) = id := by
      funext state
      exact globalOrbit_zero hglobal state
    rw [heq]
    exact continuousAt_id
  have hlocallyConstant (t : ℝ) : ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ →
      (t ∈ good ↔ t + s ∈ good) := by
    let stateAt := fun u : ℝ => globalOrbit I M hglobal state₀ u
    let center := stateAt t
    let package := localFlowPackageAt I M center
    have hcenterDomain : center ∈ package.stateDomain := package.state₀_mem
    have htimeContinuous : Continuous (fun s => globalOrbit I M hglobal center s) :=
      (globalOrbit_isMIntegralCurve hglobal center).continuous
    have hdomainNhd : (fun s => globalOrbit I M hglobal center s) ⁻¹'
        package.stateDomain ∈ 𝓝 0 := by
      apply htimeContinuous.continuousAt.preimage_mem_nhds
      rw [globalOrbit_zero]
      exact package.stateDomain_open.mem_nhds hcenterDomain
    obtain ⟨domainRadius, hdomainRadius, hdomainBall⟩ :=
      Metric.mem_nhds_iff.mp hdomainNhd
    let δ := min domainRadius package.coordinatePackage.variation.ε
    have hδ : 0 < δ := lt_min hdomainRadius
      package.coordinatePackage.variation.ε_pos
    refine ⟨δ, hδ, ?_⟩
    intro s hs
    have hsDomainRadius : |s| < domainRadius :=
      hs.trans_le (min_le_left _ _)
    have hsTime : s ∈ Ioo (-package.coordinatePackage.variation.ε)
        package.coordinatePackage.variation.ε := by
      exact abs_lt.mp (hs.trans_le (min_le_right _ _))
    have hnegTime : -s ∈ Ioo (-package.coordinatePackage.variation.ε)
        package.coordinatePackage.variation.ε := by
      exact abs_lt.mp (by
        rw [abs_neg]
        exact hs.trans_le (min_le_right _ _))
    let nextCenter := globalOrbit I M hglobal center s
    have hnextDomain : nextCenter ∈ package.stateDomain := by
      apply hdomainBall
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact hsDomainRadius
    have hflowContinuousAt {initial : TangentBundle I M}
        (hinitial : initial ∈ package.stateDomain) {u : ℝ}
        (hu : u ∈ Ioo (-package.coordinatePackage.variation.ε)
          package.coordinatePackage.variation.ε) :
        ContinuousAt (fun state => package.flow state u) initial := by
      have hpair : (initial, u) ∈ package.stateDomain ×ˢ
          Ioo (0 - package.coordinatePackage.variation.ε)
            (0 + package.coordinatePackage.variation.ε) :=
        ⟨hinitial, by simpa only [zero_sub, zero_add] using hu⟩
      have hjoint := package.flow_continuousOn.continuousAt
        ((package.stateDomain_open.prod isOpen_Ioo).mem_nhds hpair)
      have hinput : ContinuousAt
          (fun state : TangentBundle I M => (state, u)) initial :=
        continuousAt_id.prodMk continuousAt_const
      have hresult : ContinuousAt
          ((fun stateTime : (TangentBundle I M) × ℝ =>
            package.flow stateTime.1 stateTime.2) ∘
              fun state : TangentBundle I M => (state, u)) initial :=
        hjoint.comp (f := fun state : TangentBundle I M => (state, u)) hinput
      simpa only [Function.comp_def] using hresult
    constructor
    · intro ht
      change ContinuousAt (fun state : TangentBundle I M =>
        globalOrbit I M hglobal state t) state₀ at ht
      have hstateAt : (fun state : TangentBundle I M =>
          globalOrbit I M hglobal state t) state₀ = center := rfl
      have heventuallyDomain : ∀ᶠ state in 𝓝 state₀,
          globalOrbit I M hglobal state t ∈ package.stateDomain :=
        ht (package.stateDomain_open.mem_nhds (by simpa only [hstateAt] using hcenterDomain))
      have hcomposition : ContinuousAt
          ((fun initial : TangentBundle I M => package.flow initial s) ∘
            fun state : TangentBundle I M => globalOrbit I M hglobal state t) state₀ :=
        (hflowContinuousAt hcenterDomain hsTime).comp
          (f := fun state : TangentBundle I M => globalOrbit I M hglobal state t) ht
      change ContinuousAt (fun state : TangentBundle I M =>
        globalOrbit I M hglobal state (t + s)) state₀
      apply hcomposition.congr_of_eventuallyEq
      filter_upwards [heventuallyDomain] with state hstateDomain
      calc
        globalOrbit I M hglobal state (t + s) =
            globalOrbit I M hglobal state (s + t) := by rw [add_comm]
        _ = globalOrbit I M hglobal
              (globalOrbit I M hglobal state t) s :=
            (globalOrbit_add hglobal state t s).symm
        _ = package.flow (globalOrbit I M hglobal state t) s :=
            globalOrbit_eq_localFlow hglobal package hstateDomain hsTime
    · intro hnext
      change ContinuousAt (fun state : TangentBundle I M =>
        globalOrbit I M hglobal state (t + s)) state₀ at hnext
      have hstateAtNext : (fun state : TangentBundle I M =>
          globalOrbit I M hglobal state (t + s)) state₀ = nextCenter := by
        dsimp only [nextCenter, center, stateAt]
        rw [add_comm, ← globalOrbit_add hglobal state₀ t s]
      have heventuallyDomain : ∀ᶠ state in 𝓝 state₀,
          globalOrbit I M hglobal state (t + s) ∈ package.stateDomain :=
        hnext (package.stateDomain_open.mem_nhds (hstateAtNext ▸ hnextDomain))
      have hcomposition : ContinuousAt
          ((fun initial : TangentBundle I M => package.flow initial (-s)) ∘
            fun state : TangentBundle I M =>
              globalOrbit I M hglobal state (t + s)) state₀ :=
        (hflowContinuousAt hnextDomain hnegTime).comp_of_eq
          (f := fun state : TangentBundle I M =>
            globalOrbit I M hglobal state (t + s)) hnext hstateAtNext
      change ContinuousAt (fun state : TangentBundle I M =>
        globalOrbit I M hglobal state t) state₀
      apply hcomposition.congr_of_eventuallyEq
      filter_upwards [heventuallyDomain] with state hstateDomain
      calc
        globalOrbit I M hglobal state t =
            globalOrbit I M hglobal state (-s + (t + s)) := by
              congr 2
              ring
        _ = globalOrbit I M hglobal
              (globalOrbit I M hglobal state (t + s)) (-s) :=
            (globalOrbit_add hglobal state (t + s) (-s)).symm
        _ = package.flow (globalOrbit I M hglobal state (t + s)) (-s) :=
            globalOrbit_eq_localFlow hglobal package hstateDomain hnegTime
  have hopen : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨δ, hδ, hstable⟩ := hlocallyConstant t
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, ?_⟩
    intro u hu
    have hdiff : |u - t| < δ := by
      rw [mem_ball, Real.dist_eq] at hu
      simpa only [abs_sub_comm] using hu
    have hrewrite : t + (u - t) = u := by ring
    have hmem := (hstable (u - t) hdiff).mp ht
    rw [hrewrite] at hmem
    exact hmem
  have hclosed : IsClosed good := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨δ, hδ, hstable⟩ := hlocallyConstant t
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, ?_⟩
    intro u hu
    change u ∉ good
    intro huGood
    have hdiff : |u - t| < δ := by
      rw [mem_ball, Real.dist_eq] at hu
      simpa only [abs_sub_comm] using hu
    have hrewrite : t + (u - t) = u := by ring
    apply ht
    apply (hstable (u - t) hdiff).mpr
    rw [hrewrite]
    exact huGood
  have hall : good = univ := (show IsClopen good from ⟨hclosed, hopen⟩).eq_univ
    ⟨0, hzero⟩
  have htime : time ∈ good := by rw [hall]; exact mem_univ time
  exact htime

theorem globalFlow_continuousOn_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (K : Set (TangentBundle I M))
    (_hK : IsCompact K) (time : ℝ) :
    ContinuousOn (fun state => globalOrbit I M hglobal state time) K :=
  (globalFlow_continuous hglobal time).continuousOn

noncomputable def exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (p : M) (v : TangentSpace I p) : M :=
  (globalOrbit I M hglobal ⟨p, v⟩ 1).1

theorem exp_smul_eq_orbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (p : M) (v : TangentSpace I p) (t : ℝ) :
    exp I M hglobal p (t • v) =
      (globalOrbit I M hglobal ⟨p, v⟩ t).1 := by
  let orbit := globalOrbit I M hglobal ⟨p, v⟩
  let rescaled : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I t ∘ orbit ∘ (· * t)
  have hrescaledOn := GeodesicFlow.orbit_timeRescale I M t
    ((globalOrbit_isMIntegralCurve hglobal ⟨p, v⟩).isMIntegralCurveOn univ)
  have hrescaled : IsMIntegralCurve rescaled (GeodesicODE.geodesicSpray I M) := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    change IsMIntegralCurveOn
      (GeodesicFlow.fiberScale I t ∘ orbit ∘ (· * t))
      (GeodesicODE.geodesicSpray I M) univ
    apply hrescaledOn.mono
    intro u _
    exact mem_univ (u * t)
  have hrescaledZero : rescaled 0 = (⟨p, t • v⟩ : TangentBundle I M) := by
    simp only [rescaled, Function.comp_apply, zero_mul, orbit]
    rw [globalOrbit_zero]
    rfl
  have heq := globalOrbit_choice_independent hglobal
    (⟨p, t • v⟩ : TangentBundle I M) hrescaledZero hrescaled
  change (globalOrbit I M hglobal (⟨p, t • v⟩ : TangentBundle I M) 1).1 =
    (orbit t).1
  rw [heq]
  simp only [rescaled, orbit, Function.comp_apply, one_mul]
  rfl

theorem exp_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (p : M) :
    Continuous (exp I M hglobal p) := by
  change Continuous (fun v : TangentSpace I p =>
    (globalOrbit I M hglobal (⟨p, v⟩ : TangentBundle I M) 1).1)
  exact (FiberBundle.continuous_proj E (fun q : M => TangentSpace I q)).comp
    ((globalFlow_continuous hglobal 1).comp
      (FiberBundle.continuous_totalSpaceMk E (fun q : M => TangentSpace I q) p))

theorem exp_continuousOn_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hglobal : HasGlobalSprayOrbits I M) (p : M) (radius : ℝ) :
    ContinuousOn (exp I M hglobal p) (closedBall 0 radius) :=
  (exp_continuous hglobal p).continuousOn

end Submission.Exponential
