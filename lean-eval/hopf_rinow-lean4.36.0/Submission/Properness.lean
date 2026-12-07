import Submission.Exponential

open Bundle
open scoped ContDiff ENNReal Manifold Topology
open Filter Set Metric

namespace Submission.Properness

lemma path_hits_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p q : M} {radius : ℝ} (hradius : 0 ≤ radius)
    (hfar : radius ≤ dist p q) :
    (sphere p radius).Nonempty := by
  have hfinite : Manifold.riemannianEDist I p q < ⊤ := by
    rw [← IsRiemannianManifold.out]
    exact (edist_ne_top p q).lt_top
  obtain ⟨γ, hγzero, hγone, hγsmooth, _⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hfinite
  have hcontinuous : ContinuousOn (fun t : ℝ => dist p (γ t)) (Icc 0 1) := by
    intro time htime
    exact continuousWithinAt_const.dist (hγsmooth time htime).continuousWithinAt
  have hradiusIcc : radius ∈ Icc (dist p (γ 0)) (dist p (γ 1)) := by
    rw [hγzero, hγone, dist_self]
    exact ⟨hradius, hfar⟩
  obtain ⟨time, htime, htimeRadius⟩ :=
    intermediate_value_Icc zero_le_one hcontinuous hradiusIcc
  exact ⟨γ time, by simpa only [mem_sphere, dist_comm] using htimeRadius⟩

theorem compactSphere_distanceSplitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p q : M} {radius : ℝ} (hradius : 0 ≤ radius)
    (hfar : radius ≤ dist p q) (hcompact : IsCompact (sphere p radius)) :
    ∃ x ∈ sphere p radius, dist p q = radius + dist x q := by
  have hsphere : (sphere p radius).Nonempty :=
    path_hits_sphere (I := I) hradius hfar
  obtain ⟨x, hx, hxmin⟩ := hcompact.exists_isMinOn hsphere
    ((continuous_id.dist (continuous_const : Continuous fun _ : M => q)).continuousOn)
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · have hpx : dist p x = radius := by
      simpa only [mem_sphere, dist_comm] using hx
    calc
      dist p q ≤ dist p x + dist x q := dist_triangle p x q
      _ = radius + dist x q := by rw [hpx]
  · by_contra hnot
    have hstrict : dist p q < radius + dist x q := lt_of_not_ge hnot
    have hstrictE : Manifold.riemannianEDist I p q <
        ENNReal.ofReal (radius + dist x q) := by
      rw [← IsRiemannianManifold.out, edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt dist_nonneg hstrict) |>.2 hstrict
    obtain ⟨γ, hγzero, hγone, hγsmooth, hγlength⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hstrictE
    have hcontinuous : ContinuousOn (fun t : ℝ => dist p (γ t)) (Icc 0 1) := by
      intro time htime
      exact continuousWithinAt_const.dist (hγsmooth time htime).continuousWithinAt
    have hradiusIcc : radius ∈ Icc (dist p (γ 0)) (dist p (γ 1)) := by
      rw [hγzero, hγone, dist_self]
      exact ⟨hradius, hfar⟩
    obtain ⟨time, htime, htimeRadius⟩ :=
      intermediate_value_Icc zero_le_one hcontinuous hradiusIcc
    have hγtimeSphere : γ time ∈ sphere p radius := by
      simpa only [mem_sphere, dist_comm] using htimeRadius
    have hmin : dist x q ≤ dist (γ time) q := hxmin hγtimeSphere
    have hfirst : edist p (γ time) ≤ Manifold.pathELength I γ 0 time := by
      calc
        edist p (γ time) = Manifold.riemannianEDist I p (γ time) :=
          IsRiemannianManifold.out p (γ time)
        _ ≤ Manifold.pathELength I γ 0 time :=
          Manifold.riemannianEDist_le_pathELength
            (hγsmooth.mono <| Icc_subset_Icc_right htime.2)
            hγzero rfl htime.1
    have hsecond : edist (γ time) q ≤ Manifold.pathELength I γ time 1 := by
      calc
        edist (γ time) q = Manifold.riemannianEDist I (γ time) q :=
          IsRiemannianManifold.out (γ time) q
        _ ≤ Manifold.pathELength I γ time 1 :=
          Manifold.riemannianEDist_le_pathELength
            (hγsmooth.mono <| Icc_subset_Icc_left htime.1)
            rfl hγone htime.2
    have hcandidate : ENNReal.ofReal (radius + dist x q) ≤
        Manifold.pathELength I γ 0 1 := by
      rw [ENNReal.ofReal_add hradius dist_nonneg, ← htimeRadius, ← edist_dist]
      calc
        edist p (γ time) + ENNReal.ofReal (dist x q) ≤
            Manifold.pathELength I γ 0 time + Manifold.pathELength I γ time 1 :=
          add_le_add hfirst <| (ENNReal.ofReal_le_ofReal hmin).trans <| by
            simpa only [edist_dist] using hsecond
        _ = Manifold.pathELength I γ 0 1 :=
          Manifold.pathELength_add htime.1 htime.2
    exact (not_lt_of_ge hcandidate) hγlength

theorem initialState_speed_mul_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p : M} (package : NormalNeighborhood.TotallyNormalManifoldC2Package I M p)
    {innerRadius : ℝ}
    (hinner : ball package.coordinatePackage.center innerRadius ⊆
      ball package.coordinatePackage.center package.coordinatePackage.pairRadius)
    (hsegments : ∀ x ∈ ball package.coordinatePackage.center innerRadius,
      ∀ y ∈ ball package.coordinatePackage.center innerRadius,
        CMDiff[Icc 0 package.coordinatePackage.time] 1
            (package.coordinatePackage.radialPathBetween x y) ∧
        package.coordinatePackage.radialPathBetween x y 0 = (extChartAt I p).symm x ∧
        package.coordinatePackage.radialPathBetween x y package.coordinatePackage.time =
            (extChartAt I p).symm y ∧
        (∀ t ∈ Icc 0 package.coordinatePackage.time,
          package.coordinatePackage.radialPathBetween x y t ∈
            package.coordinatePackage.coordinateBall) ∧
        Manifold.pathELength I (package.coordinatePackage.radialPathBetween x y)
            0 package.coordinatePackage.time =
          Manifold.riemannianEDist I ((extChartAt I p).symm x)
            ((extChartAt I p).symm y))
    {x : M} (hxSource : x ∈ (extChartAt I p).source)
    (hxInner : extChartAt I p x ∈ ball package.coordinatePackage.center innerRadius) :
    package.coordinatePackage.time * ‖(package.initialState p x).2‖ = dist p x := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let state := package.initialState p x
  have hpNeighborhood : p ∈ package.neighborhood := package.center_mem
  have hxNeighborhood : x ∈ package.neighborhood := by
    refine ⟨?_, hinner hxInner⟩
    rw [← extChartAt_source I p]
    exact hxSource
  have hpInner : lower.center ∈ ball lower.center innerRadius := by
    exact mem_ball_self (by
      have := hxInner
      rw [mem_ball] at this
      exact lt_of_le_of_lt dist_nonneg this)
  obtain ⟨_, _, _, _, hlength⟩ :=
    hsegments lower.center hpInner (extChartAt I p x) hxInner
  have hpathLength := lower.radialPathBetween_pathELength
    (hinner hpInner) (hinner hxInner)
  have hpSymm : (extChartAt I p).symm lower.center = p := by
    rw [lower.center_eq, (extChartAt I p).left_inv (mem_extChartAt_source p)]
  have hxSymm : (extChartAt I p).symm (extChartAt I p x) = x :=
    (extChartAt I p).left_inv hxSource
  have hstateBase : state.1 ∈ (extChartAt I p).source := by
    rw [package.initialState_fst hpNeighborhood hxNeighborhood]
    exact mem_extChartAt_source p
  have henergy : NormalNeighborhood.coordinateEnergy I M p
      (lower.initialState lower.center (extChartAt I p x)) = ‖state.2‖ ^ 2 := by
    have hnorm := GeodesicExtension.coordinateEnergy_eq_norm_sq p state hstateBase
    rw [package.initialState_coordinates hpNeighborhood hxNeighborhood] at hnorm
    simpa only [state, ← lower.center_eq] using hnorm
  have heq : ENNReal.ofReal (lower.time * Real.sqrt
      (NormalNeighborhood.coordinateEnergy I M p
        (lower.initialState lower.center (extChartAt I p x)))) =
      ENNReal.ofReal (dist p x) := by
    calc
      _ = Manifold.pathELength I
          (lower.radialPathBetween lower.center (extChartAt I p x)) 0 lower.time :=
        hpathLength.symm
      _ = Manifold.riemannianEDist I p x := by simpa only [hpSymm, hxSymm] using hlength
      _ = edist p x := (IsRiemannianManifold.out p x).symm
      _ = ENNReal.ofReal (dist p x) := edist_dist p x
  rw [henergy, Real.sqrt_sq (norm_nonneg _)] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg lower.time_pos.le (norm_nonneg _)) dist_nonneg).mp heq

theorem initial_minimizing_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hglobal : Exponential.HasGlobalSprayOrbits I M) {p q : M} (hpq : p ≠ q) :
    ∃ radius : ℝ, 0 < radius ∧ ∃ x ∈ sphere p radius,
      dist p q = radius + dist x q ∧
      ∃ velocity : TangentSpace I p, ‖velocity‖ = 1 ∧
        (Exponential.globalOrbit I M hglobal
          (⟨p, velocity⟩ : TangentBundle I M) radius).1 = x := by
  let package := (NormalNeighborhood.totallyNormal_manifold_local_equiv_two I M p).some
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨innerRadius, hinnerRadius, hinner, hsegments⟩ :=
    NormalNeighborhood.exists_uniformRadialSegmentPackage package.coordinatePackage
  let U : Set M := package.neighborhood ∩
    (extChartAt I p) ⁻¹' ball lower.center innerRadius
  have hpNeighborhood : p ∈ package.neighborhood := package.center_mem
  have hpChart : extChartAt I p p = lower.center := lower.center_eq.symm
  have hpU : p ∈ U := by
    refine ⟨hpNeighborhood, ?_⟩
    rw [mem_preimage, hpChart]
    exact mem_ball_self hinnerRadius
  have hU_nhds : U ∈ 𝓝 p := by
    apply inter_mem
    · exact package.neighborhood_open.mem_nhds hpNeighborhood
    · apply (continuousAt_extChartAt p).preimage_mem_nhds
      rw [hpChart]
      exact ball_mem_nhds _ hinnerRadius
  obtain ⟨localRadius, hlocalRadius, hlocalBall⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
  obtain ⟨compactRadius, hcompactRadius, hcompactBall⟩ :=
    Metric.exists_isCompact_closedBall p
  have hdistance : 0 < dist p q := dist_pos.mpr hpq
  let radius := min (localRadius / 2) (min (compactRadius / 2) (dist p q / 2))
  have hradius : 0 < radius := by
    exact lt_min (half_pos hlocalRadius)
      (lt_min (half_pos hcompactRadius) (half_pos hdistance))
  have hradiusLocal : radius ≤ localRadius :=
    (min_le_left _ _).trans (half_le_self hlocalRadius.le)
  have hradiusCompact : radius ≤ compactRadius :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (half_le_self hcompactRadius.le)
  have hradiusDistance : radius ≤ dist p q :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans
      (half_le_self hdistance.le)
  have hcompactSphere : IsCompact (sphere p radius) :=
    hcompactBall.of_isClosed_subset isClosed_sphere
      (sphere_subset_closedBall.trans (closedBall_subset_closedBall hradiusCompact))
  obtain ⟨x, hxSphere, hsplit⟩ :=
    compactSphere_distanceSplitting (I := I) hradius.le hradiusDistance hcompactSphere
  have hxClosed : x ∈ closedBall p radius := sphere_subset_closedBall hxSphere
  have hxU : x ∈ U := hlocalBall <|
    closedBall_subset_closedBall hradiusLocal hxClosed
  have hxNeighborhood : x ∈ package.neighborhood := hxU.1
  have hxSource : x ∈ (extChartAt I p).source := by
    rw [extChartAt_source I p]
    exact hxNeighborhood.1
  have hxInner : extChartAt I p x ∈ ball lower.center innerRadius := hxU.2
  let initial := package.initialState p x
  have hinitialBase : initial.1 = p := package.initialState_fst hpNeighborhood hxNeighborhood
  obtain ⟨velocity, hinitial⟩ : ∃ velocity : TangentSpace I p,
      initial = (⟨p, velocity⟩ : TangentBundle I M) := by
    rcases initial with ⟨base, fiber⟩
    dsimp only at hinitialBase
    subst base
    exact ⟨fiber, rfl⟩
  have hspeedTime : lower.time * ‖velocity‖ = radius := by
    have hspeed := initialState_speed_mul_time package hinner hsegments hxSource hxInner
    change lower.time * ‖initial.2‖ = dist p x at hspeed
    rw [hinitial] at hspeed
    have hpx : dist p x = radius := by
      simpa only [mem_sphere, dist_comm] using hxSphere
    exact hspeed.trans hpx
  have hvelocityPos : 0 < ‖velocity‖ := by
    by_contra hnot
    have hzero : ‖velocity‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
    rw [hzero, mul_zero] at hspeedTime
    exact hradius.ne' hspeedTime.symm
  let unitVelocity : TangentSpace I p := ‖velocity‖⁻¹ • velocity
  have hunitVelocity : ‖unitVelocity‖ = 1 := by
    dsimp only [unitVelocity]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvelocityPos,
      inv_mul_cancel₀ hvelocityPos.ne']
  have htimeScale : radius * ‖velocity‖⁻¹ = lower.time := by
    rw [← hspeedTime]
    field_simp [hvelocityPos.ne']
  have htimeMem : lower.time ∈ Ioo
      (-package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      package.intrinsicFlowPackage.coordinatePackage.variation.ε := by
    change lower.time ∈ Ioo
      (-lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
      lower.intrinsicFlowPackage.coordinatePackage.variation.ε
    rw [lower.intrinsicFlowPackage_epsilon]
    simpa only [zero_sub, zero_add] using lower.time_mem
  have horiginalAtTime :
      (Exponential.globalOrbit I M hglobal
        (⟨p, velocity⟩ : TangentBundle I M) lower.time).1 = x := by
    have heq := Exponential.globalOrbit_eq_localFlow hglobal
      package.intrinsicFlowPackage
      (package.initialState_mem_stateDomain hpNeighborhood hxNeighborhood) htimeMem
    change Exponential.globalOrbit I M hglobal initial lower.time =
      package.intrinsicFlowPackage.flow initial lower.time at heq
    rw [hinitial] at heq
    have hend := package.radialOrbit_end hpNeighborhood hxNeighborhood
    change (package.intrinsicFlowPackage.flow initial lower.time).1 = x at hend
    rw [hinitial] at hend
    exact (congrArg (fun z : TangentBundle I M => z.1) heq).trans hend
  have hunitAtRadius :
      (Exponential.globalOrbit I M hglobal
        (⟨p, unitVelocity⟩ : TangentBundle I M) radius).1 = x := by
    have hscaled := Exponential.globalOrbit_fiberScale hglobal
      (⟨p, velocity⟩ : TangentBundle I M) ‖velocity‖⁻¹ radius
    have hstateScale : GeodesicFlow.fiberScale I ‖velocity‖⁻¹
        (⟨p, velocity⟩ : TangentBundle I M) =
        (⟨p, unitVelocity⟩ : TangentBundle I M) := by
      rfl
    rw [hstateScale, htimeScale] at hscaled
    rw [hscaled]
    exact horiginalAtTime
  exact ⟨radius, hradius, x, hxSphere, hsplit, unitVelocity,
    hunitVelocity, hunitAtRadius⟩

theorem normalizedRadialPath_dist_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p : M} (package : NormalNeighborhood.TotallyNormalCoordinateC2Package I M p)
    {innerRadius : ℝ}
    (hinner : ball package.center innerRadius ⊆ ball package.center package.pairRadius)
    (hsegments : ∀ x ∈ ball package.center innerRadius,
      ∀ y ∈ ball package.center innerRadius,
        CMDiff[Icc 0 package.time] 1 (package.radialPathBetween x y) ∧
        package.radialPathBetween x y 0 = (extChartAt I p).symm x ∧
        package.radialPathBetween x y package.time = (extChartAt I p).symm y ∧
        (∀ t ∈ Icc 0 package.time,
          package.radialPathBetween x y t ∈ package.coordinateBall) ∧
        Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
          Manifold.riemannianEDist I ((extChartAt I p).symm x)
            ((extChartAt I p).symm y))
    {x y : E} (hx : x ∈ ball package.center innerRadius)
    (hy : y ∈ ball package.center innerRadius)
    {distance : ℝ} (hdistance : dist ((extChartAt I p).symm x)
      ((extChartAt I p).symm y) = distance) (hdistancePos : 0 < distance) :
    ∀ s ∈ Icc 0 distance, ∀ t ∈ Icc 0 distance,
      dist (package.radialPathBetween x y (package.time * s / distance))
          (package.radialPathBetween x y (package.time * t / distance)) = |t - s| := by
  obtain ⟨_, hstart, hend, _, hlength⟩ := hsegments x hx y hy
  have hfull : Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
      ENNReal.ofReal distance := by
    rw [hlength, ← IsRiemannianManifold.out, edist_dist, hdistance]
  have hformula := package.toTotallyNormalCoordinatePackage.radialPathBetween_pathELength
    (hinner hx) (hinner hy)
  have hspeed : package.time * Real.sqrt
      (NormalNeighborhood.coordinateEnergy I M p
        (package.toTotallyNormalCoordinatePackage.initialState x y)) = distance := by
    apply (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg package.time_pos.le (Real.sqrt_nonneg _)) hdistancePos.le).mp
    exact hformula.symm.trans hfull
  intro s hs t ht
  have hsTime : package.time * s / distance ∈ Icc 0 package.time := by
    constructor
    · exact div_nonneg (mul_nonneg package.time_pos.le hs.1) hdistancePos.le
    · apply (div_le_iff₀ hdistancePos).2
      nlinarith [package.time_pos, ht.2, hs.2]
  have htTime : package.time * t / distance ∈ Icc 0 package.time := by
    constructor
    · exact div_nonneg (mul_nonneg package.time_pos.le ht.1) hdistancePos.le
    · apply (div_le_iff₀ hdistancePos).2
      nlinarith [package.time_pos, ht.2]
  have hglobal : Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
      Manifold.riemannianEDist I (package.radialPathBetween x y 0)
        (package.radialPathBetween x y package.time) := by
    rw [hstart, hend]
    exact hlength
  rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)]
  rw [← edist_dist]
  rw [IsRiemannianManifold.out (I := I)]
  rw [package.toTotallyNormalCoordinatePackage.radialPathBetween_riemannianEDist_eq
    (hinner hx) (hinner hy) hglobal hsTime htTime]
  apply ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _) |>.2
  rw [show package.time * t / distance - package.time * s / distance =
    package.time * (t - s) / distance by ring]
  rw [abs_div, abs_mul, abs_of_pos package.time_pos, abs_of_pos hdistancePos]
  calc
    package.time * |t - s| / distance * Real.sqrt
        (NormalNeighborhood.coordinateEnergy I M p
          (package.toTotallyNormalCoordinatePackage.initialState x y)) =
        |t - s| * (package.time * Real.sqrt
          (NormalNeighborhood.coordinateEnergy I M p
            (package.toTotallyNormalCoordinatePackage.initialState x y))) / distance := by ring
    _ = |t - s| := by rw [hspeed]; field_simp [hdistancePos.ne']

lemma unitOrbit_local_edist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hglobal : Exponential.HasGlobalSprayOrbits I M) {p : M}
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    ∀ t₀ : ℝ, ∃ δ > (0 : ℝ), ∀ s t : ℝ,
      |s - t₀| < δ → |t - t₀| < δ →
        edist (Exponential.globalOrbit I M hglobal
          (⟨p, velocity⟩ : TangentBundle I M) s).1
          (Exponential.globalOrbit I M hglobal
            (⟨p, velocity⟩ : TangentBundle I M) t).1 = ENNReal.ofReal |t - s| := by
  let lift := Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M)
  have hintegral := Exponential.globalOrbit_isMIntegralCurve hglobal
    (⟨p, velocity⟩ : TangentBundle I M)
  intro t₀
  obtain ⟨δ, hδ, hlocal⟩ :=
    GeodesicExtension.projectedGlobalSpray_edist_eq hintegral t₀
  refine ⟨δ, hδ, ?_⟩
  intro s t hs ht
  have hnormZero : ‖(lift 0).2‖ = 1 := by
    change ‖(Exponential.globalOrbit I M hglobal
      (⟨p, velocity⟩ : TangentBundle I M) 0).2‖ = 1
    rw [Exponential.globalOrbit_zero]
    exact hvelocity
  have hresult := hlocal s t hs ht
  rw [hnormZero, ENNReal.ofReal_one, one_mul] at hresult
  exact hresult

lemma unitOrbit_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hglobal : Exponential.HasGlobalSprayOrbits I M) {p : M}
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) (s t : ℝ) :
    dist (Exponential.globalOrbit I M hglobal
      (⟨p, velocity⟩ : TangentBundle I M) s).1
      (Exponential.globalOrbit I M hglobal
        (⟨p, velocity⟩ : TangentBundle I M) t).1 ≤ |t - s| := by
  let lift := Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M)
  let left := min s (min t 0) - 1
  let right := max s (max t 0) + 1
  have hs : s ∈ Ioo left right := by
    dsimp only [left, right]
    constructor
    · linarith [min_le_left s (min t 0)]
    · linarith [le_max_left s (max t 0)]
  have ht : t ∈ Ioo left right := by
    dsimp only [left, right]
    constructor
    · linarith [min_le_right s (min t 0), min_le_left t 0]
    · linarith [le_max_right s (max t 0), le_max_left t 0]
  have hzeroMem : (0 : ℝ) ∈ Ioo left right := by
    dsimp only [left, right]
    constructor
    · linarith [min_le_right s (min t 0), min_le_right t 0]
    · linarith [le_max_right s (max t 0), le_max_right t 0]
  have hintegral := (Exponential.globalOrbit_isMIntegralCurve hglobal
    (⟨p, velocity⟩ : TangentBundle I M)).isMIntegralCurveOn (Ioo left right)
  have hspeed : ‖(lift s).2‖ = 1 := by
    calc
      ‖(lift s).2‖ = ‖(lift 0).2‖ :=
        GeodesicExtension.sprayEnergy_eq hintegral hs hzeroMem
      _ = ‖velocity‖ := by
        change ‖(Exponential.globalOrbit I M hglobal
          (⟨p, velocity⟩ : TangentBundle I M) 0).2‖ = ‖velocity‖
        rw [Exponential.globalOrbit_zero]
      _ = 1 := hvelocity
  have hbound := GeodesicExtension.projectedSpray_edist_le hintegral hs ht
  have hbound' : ENNReal.ofReal (dist (lift s).1 (lift t).1) ≤
      ENNReal.ofReal |t - s| := by
    change edist (lift s).1 (lift t).1 ≤
      ENNReal.ofReal ‖(lift s).2‖ * ENNReal.ofReal |t - s| at hbound
    rw [edist_dist, hspeed, ENNReal.ofReal_one, one_mul] at hbound
    exact hbound
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hbound'

theorem minimizing_broken_geodesic_noCorner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {oldLift newLift : ℝ → TangentBundle I M} {η : ℝ → M}
    (hold : IsMIntegralCurve oldLift (GeodesicODE.geodesicSpray I M))
    (hnew : IsMIntegralCurve newLift (GeodesicODE.geodesicSpray I M))
    {a b center : ℝ} (hcenter : center ∈ Ioo a b)
    (holdProjection : ∀ t ∈ Ioo a b, (oldLift t).1 = η t)
    (hnewProjection : ∀ t ∈ Ioo a b, (newLift t).1 = η t) :
    oldLift = newLift := by
  have hstateEq : oldLift center = newLift center :=
    GeodesicExtension.sprayLifts_eq_at
      isOpen_Ioo isOpen_Ioo hcenter hcenter
      (hold.isMIntegralCurveOn (Ioo a b))
      (hnew.isMIntegralCurveOn (Ioo a b)) holdProjection hnewProjection
  exact Exponential.integralCurve_unique_at hold hnew hstateEq

set_option maxHeartbeats 8000000 in
theorem distanceEqualityTimes_extend
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) {p q : M}
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {s : ℝ} (hspos : 0 < s) (hslt : s < dist p q)
    (hequality : dist p q = s + dist
      (Exponential.globalOrbit I M hglobal
        (⟨p, velocity⟩ : TangentBundle I M) s).1 q) :
    ∃ u : ℝ, s < u ∧ u < dist p q ∧
      dist p q = u + dist
        (Exponential.globalOrbit I M hglobal
          (⟨p, velocity⟩ : TangentBundle I M) u).1 q := by
  let lift := Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M)
  let ray : ℝ → M := fun t => (lift t).1
  let y := ray s
  have hrayZero : ray 0 = p := by
    dsimp only [ray, lift]
    rw [Exponential.globalOrbit_zero]
  have hyq : dist y q = dist p q - s := by
    dsimp only [y, ray, lift]
    linarith
  have hyqPos : 0 < dist y q := by rw [hyq]; linarith
  let package := (NormalNeighborhood.totallyNormal_manifold_local_equiv_two I M y).some
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨innerRadius, hinnerRadius, hinner, hsegments⟩ :=
    NormalNeighborhood.exists_uniformRadialSegmentPackage package.coordinatePackage
  let U : Set M := package.neighborhood ∩
    (extChartAt I y) ⁻¹' ball lower.center innerRadius
  have hyNeighborhood : y ∈ package.neighborhood := package.center_mem
  have hyChart : extChartAt I y y = lower.center := lower.center_eq.symm
  have hU_nhds : U ∈ 𝓝 y := by
    apply inter_mem
    · exact package.neighborhood_open.mem_nhds hyNeighborhood
    · apply (continuousAt_extChartAt y).preimage_mem_nhds
      rw [hyChart]
      exact ball_mem_nhds _ hinnerRadius
  obtain ⟨localRadius, hlocalRadius, hlocalBall⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
  obtain ⟨compactRadius, hcompactRadius, hcompactBall⟩ :=
    Metric.exists_isCompact_closedBall y
  let radius := min (localRadius / 2) (min (compactRadius / 2) (dist y q / 2))
  have hradius : 0 < radius := lt_min (half_pos hlocalRadius)
    (lt_min (half_pos hcompactRadius) (half_pos hyqPos))
  have hradiusLocal : radius ≤ localRadius :=
    (min_le_left _ _).trans (half_le_self hlocalRadius.le)
  have hradiusCompact : radius ≤ compactRadius :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (half_le_self hcompactRadius.le)
  have hradiusYQ : radius ≤ dist y q :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (half_le_self hyqPos.le)
  have hcompactSphere : IsCompact (sphere y radius) :=
    hcompactBall.of_isClosed_subset isClosed_sphere
      (sphere_subset_closedBall.trans (closedBall_subset_closedBall hradiusCompact))
  obtain ⟨w, hwSphere, hsplit⟩ :=
    compactSphere_distanceSplitting (I := I) hradius.le hradiusYQ hcompactSphere
  have hwU : w ∈ U := hlocalBall <| closedBall_subset_closedBall hradiusLocal <|
    sphere_subset_closedBall hwSphere
  have hwSource : w ∈ (extChartAt I y).source := by
    rw [extChartAt_source I y]
    exact hwU.1.1
  have hwInner : extChartAt I y w ∈ ball lower.center innerRadius := hwU.2
  have hcenterInner : lower.center ∈ ball lower.center innerRadius :=
    mem_ball_self hinnerRadius
  have hySymm : (extChartAt I y).symm lower.center = y := by
    rw [lower.center_eq, (extChartAt I y).left_inv (mem_extChartAt_source y)]
  have hwSymm : (extChartAt I y).symm (extChartAt I y w) = w :=
    (extChartAt I y).left_inv hwSource
  have hyw : dist y w = radius := by
    simpa only [mem_sphere, dist_comm] using hwSphere
  have hywCoordinates : dist ((extChartAt I y).symm lower.center)
      ((extChartAt I y).symm (extChartAt I y w)) = radius := by
    rw [hySymm, hwSymm]
    exact hyw
  let β : ℝ → M := fun u => lower.radialPathBetween lower.center
    (extChartAt I y w) (lower.time * u / radius)
  have hβdist : ∀ a ∈ Icc 0 radius, ∀ b ∈ Icc 0 radius,
      dist (β a) (β b) = |b - a| := by
    simpa only [β] using normalizedRadialPath_dist_eq
      package.coordinatePackage hinner hsegments hcenterInner hwInner
        hywCoordinates hradius
  obtain ⟨_, hβstartRaw, hβendRaw, _, _⟩ :=
    hsegments lower.center hcenterInner (extChartAt I y w) hwInner
  have hβzero : β 0 = y := by
    dsimp only [β]
    rw [mul_zero, zero_div, hβstartRaw, hySymm]
  have hβradius : β radius = w := by
    dsimp only [β]
    rw [mul_div_cancel_right₀ lower.time hradius.ne', hβendRaw, hwSymm]
  have hdpyUpper : dist p y ≤ s := by
    have hbound := unitOrbit_dist_le hglobal velocity hvelocity 0 s
    change dist (ray 0) (ray s) ≤ |s - 0| at hbound
    simp only [hrayZero, sub_zero, abs_of_pos hspos] at hbound
    exact hbound
  have hdpy : dist p y = s := by
    have htriangle := dist_triangle p y q
    linarith
  have hOldOrdered : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b →
      dist (ray a) (ray b) = b - a := by
    intro a ha b hb hab
    have habUpper := unitOrbit_dist_le hglobal velocity hvelocity a b
    change dist (ray a) (ray b) ≤ |b - a| at habUpper
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at habUpper
    have hpa := unitOrbit_dist_le hglobal velocity hvelocity 0 a
    change dist (ray 0) (ray a) ≤ |a - 0| at hpa
    simp only [hrayZero, sub_zero, abs_of_nonneg ha.1] at hpa
    have hby := unitOrbit_dist_le hglobal velocity hvelocity b s
    change dist (ray b) (ray s) ≤ |s - b| at hby
    rw [abs_of_nonneg (sub_nonneg.mpr hb.2)] at hby
    have hchain : dist p y ≤ dist p (ray a) + dist (ray a) (ray b) +
        dist (ray b) y := by
      calc
        dist p y ≤ dist p (ray a) + dist (ray a) y := dist_triangle _ _ _
        _ ≤ dist p (ray a) + (dist (ray a) (ray b) + dist (ray b) y) := by
          gcongr
          exact dist_triangle _ _ _
        _ = _ := by ring
    apply le_antisymm habUpper
    linarith
  have hdyw : dist y w = radius := hyw
  have hdpwUpper : dist p w ≤ s + radius := by
    calc
      dist p w ≤ dist p y + dist y w := dist_triangle _ _ _
      _ = s + radius := by rw [hdpy, hdyw]
  have hdpw : dist p w = s + radius := by
    have hpwq := dist_triangle p w q
    have hequalityY : dist p q = s + dist y q := by
      simpa only [y, ray, lift] using hequality
    linarith [hequalityY, hsplit]
  let endpoint := s + radius
  let η : ℝ → M := fun t => if t ≤ s then ray t else β (t - s)
  have hηOrdered : ∀ a ∈ Icc 0 endpoint, ∀ b ∈ Icc 0 endpoint, a ≤ b →
      dist (η a) (η b) = b - a := by
    intro a ha b hb hab
    by_cases hbOld : b ≤ s
    · have haOld : a ≤ s := hab.trans hbOld
      rw [show η a = ray a by simp [η, haOld], show η b = ray b by simp [η, hbOld]]
      exact hOldOrdered a ⟨ha.1, haOld⟩ b ⟨hb.1, hbOld⟩ hab
    by_cases haOld : a ≤ s
    · have hsB : s ≤ b := le_of_not_ge hbOld
      have haRay : η a = ray a := by simp [η, haOld]
      have hbBeta : η b = β (b - s) := by simp [η, hbOld]
      rw [haRay, hbBeta]
      have hbParam : b - s ∈ Icc 0 radius := by
        constructor
        · exact sub_nonneg.mpr hsB
        · apply sub_le_iff_le_add.mpr
          simpa only [endpoint, add_comm] using hb.2
      have hzeroParam : (0 : ℝ) ∈ Icc 0 radius := ⟨le_rfl, hradius.le⟩
      have hright := hβdist 0 hzeroParam (b - s) hbParam
      simp only [hβzero, sub_zero, abs_of_nonneg hbParam.1] at hright
      have htail := hβdist (b - s) hbParam radius ⟨hradius.le, le_rfl⟩
      rw [hβradius, abs_of_nonneg (sub_nonneg.mpr hbParam.2)] at htail
      have hpa := unitOrbit_dist_le hglobal velocity hvelocity 0 a
      change dist (ray 0) (ray a) ≤ |a - 0| at hpa
      simp only [hrayZero, sub_zero, abs_of_nonneg ha.1] at hpa
      have hupper : dist (ray a) (β (b - s)) ≤ b - a := by
        calc
          dist (ray a) (β (b - s)) ≤ dist (ray a) y + dist y (β (b - s)) :=
            dist_triangle _ _ _
          _ ≤ (s - a) + (b - s) := by
            gcongr
            · have hold := hOldOrdered a ⟨ha.1, haOld⟩ s ⟨hspos.le, le_rfl⟩ haOld
              change dist (ray a) (ray s) ≤ s - a
              exact hold.le
            · exact hright.le
          _ = b - a := by ring
      have hlowerChain : dist p w ≤ dist p (ray a) +
          dist (ray a) (β (b - s)) + dist (β (b - s)) w := by
        calc
          dist p w ≤ dist p (ray a) + dist (ray a) w := dist_triangle _ _ _
          _ ≤ dist p (ray a) +
              (dist (ray a) (β (b - s)) + dist (β (b - s)) w) := by
            gcongr
            exact dist_triangle _ _ _
          _ = _ := by ring
      apply le_antisymm hupper
      linarith
    · have hsA : s < a := lt_of_not_ge haOld
      have haParam : a - s ∈ Icc 0 radius := by
        constructor
        · exact sub_nonneg.mpr hsA.le
        · apply sub_le_iff_le_add.mpr
          simpa only [endpoint, add_comm] using ha.2
      have hbParam : b - s ∈ Icc 0 radius := by
        constructor
        · exact sub_nonneg.mpr (hsA.le.trans hab)
        · apply sub_le_iff_le_add.mpr
          simpa only [endpoint, add_comm] using hb.2
      rw [show η a = β (a - s) by simp [η, haOld],
        show η b = β (b - s) by simp [η, not_le.mpr (hsA.trans_le hab)]]
      rw [hβdist (a - s) haParam (b - s) hbParam,
        abs_of_nonneg (sub_nonneg.mpr (sub_le_sub_right hab s))]
      ring
  have hηdist : ∀ a ∈ Icc 0 endpoint, ∀ b ∈ Icc 0 endpoint,
      dist (η a) (η b) = |b - a| := by
    intro a ha b hb
    rcases le_total a b with hab | hba
    · rw [hηOrdered a ha b hb hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    · rw [dist_comm, hηOrdered b hb a ha hba, abs_of_nonpos (sub_nonpos.mpr hba)]
      ring
  have hendpointPos : 0 < endpoint := by dsimp only [endpoint]; linarith
  have hηlocal : ∃ c : NNReal, ∀ t₀ ∈ Ioo 0 endpoint, ∃ δ > (0 : ℝ),
      ∀ a b : ℝ,
        a ∈ Ioo (max 0 (t₀ - δ)) (min endpoint (t₀ + δ)) →
        b ∈ Ioo (max 0 (t₀ - δ)) (min endpoint (t₀ + δ)) →
        edist (η a) (η b) = (c : ENNReal) * ENNReal.ofReal |b - a| := by
    refine ⟨1, ?_⟩
    intro t₀ _
    refine ⟨1, zero_lt_one, ?_⟩
    intro a b ha hb
    have haIcc : a ∈ Icc 0 endpoint :=
      ⟨(le_max_left _ _).trans ha.1.le, ha.2.le.trans (min_le_left _ _)⟩
    have hbIcc : b ∈ Icc 0 endpoint :=
      ⟨(le_max_left _ _).trans hb.1.le, hb.2.le.trans (min_le_left _ _)⟩
    rw [edist_dist, hηdist a haIcc b hbIcc]
    norm_num
  obtain ⟨extension, hextensionGeodesic, hextensionEq⟩ :=
    hcomplete 0 endpoint η hendpointPos hηlocal
  rcases hextensionGeodesic with ⟨speed, hextensionLocal⟩
  let center := s / 2
  have hcenterInterior : center ∈ Ioo 0 endpoint := by
    dsimp only [center, endpoint]
    constructor <;> linarith
  obtain ⟨δ, hδ, hδlocal⟩ := hextensionLocal center
  let step := min (δ / 2) (s / 4)
  have hstep : 0 < step := lt_min (half_pos hδ) (by linarith)
  have hcenterStepInterior : center + step ∈ Ioo 0 endpoint := by
    dsimp only [center, step, endpoint]
    constructor
    · linarith
    · have hle : min (δ / 2) (s / 4) ≤ s / 4 := min_le_right _ _
      linarith
  have hcenterClose : |center - center| < δ := by simpa using hδ
  have hstepClose : |center + step - center| < δ := by
    rw [add_sub_cancel_left, abs_of_pos hstep]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hspeedEquation := hδlocal center (center + step) hcenterClose hstepClose
  rw [hextensionEq center hcenterInterior,
    hextensionEq (center + step) hcenterStepInterior, edist_dist,
    hηdist center ⟨hcenterInterior.1.le, hcenterInterior.2.le⟩
      (center + step) ⟨hcenterStepInterior.1.le, hcenterStepInterior.2.le⟩,
    abs_of_nonneg (by linarith : 0 ≤ center + step - center),
    add_sub_cancel_left] at hspeedEquation
  have hspeedReal := congrArg ENNReal.toReal hspeedEquation
  rw [ENNReal.toReal_ofReal hstep.le, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal hstep.le] at hspeedReal
  have hspeedOne : speed = 1 := by
    apply NNReal.eq
    norm_num
    nlinarith
  subst speed
  obtain ⟨extensionLift, hextensionLift, hextensionProjection⟩ :=
    NormalNeighborhood.globalGeodesic_hasLift (I := I) (γ := extension) (c := 1)
      hextensionLocal (by norm_num)
  have hcenterOld : center ∈ Ioo 0 s := by
    dsimp only [center]
    constructor <;> linarith
  have hliftsEq : lift = extensionLift :=
    minimizing_broken_geodesic_noCorner
      (Exponential.globalOrbit_isMIntegralCurve hglobal
        (⟨p, velocity⟩ : TangentBundle I M)) hextensionLift hcenterOld
      (fun t ht => by
        change ray t = η t
        simp [η, ht.2.le])
      (fun t ht => by
        rw [hextensionProjection]
        exact hextensionEq t ⟨ht.1, ht.2.trans (lt_add_of_pos_right s hradius)⟩)
  let advance := radius / 2
  let u := s + advance
  have hadvance : 0 < advance := half_pos hradius
  have huInterior : u ∈ Ioo 0 endpoint := by
    dsimp only [u, advance, endpoint]
    constructor <;> linarith
  have hadvanceParam : advance ∈ Icc 0 radius := by
    exact ⟨hadvance.le, half_le_self hradius.le⟩
  have hzeroParam : (0 : ℝ) ∈ Icc 0 radius := ⟨le_rfl, hradius.le⟩
  have hradiusParam : radius ∈ Icc 0 radius := ⟨hradius.le, le_rfl⟩
  have hrayU : ray u = β advance := by
    calc
      ray u = (extensionLift u).1 := by rw [← hliftsEq]
      _ = extension u := hextensionProjection u
      _ = η u := hextensionEq u huInterior
      _ = β advance := by
        simp only [η, u, advance]
        rw [if_neg (not_le.mpr (lt_add_of_pos_right s hadvance)), add_sub_cancel_left]
  have hyAdvance : dist y (β advance) = advance := by
    have h := hβdist 0 hzeroParam advance hadvanceParam
    simp only [hβzero, sub_zero, abs_of_nonneg hadvance.le] at h
    exact h
  have hAdvanceW : dist (β advance) w = radius - advance := by
    have h := hβdist advance hadvanceParam radius hradiusParam
    rw [hβradius, abs_of_nonneg (sub_nonneg.mpr hadvanceParam.2)] at h
    exact h
  have hAdvanceQ : dist (β advance) q = radius - advance + dist w q := by
    have hlower := dist_triangle y (β advance) q
    have hupper := dist_triangle (β advance) w q
    linarith
  refine ⟨u, by dsimp only [u]; linarith, ?_, ?_⟩
  · dsimp only [u, advance]
    linarith [hyq, hradiusYQ, hradius]
  · rw [show (lift u).1 = ray u by rfl, hrayU]
    dsimp only [u, advance]
    have hequalityY : dist p q = s + dist y q := by
      simpa only [y, ray, lift] using hequality
    dsimp only [advance] at hAdvanceQ
    linarith [hequalityY, hsplit]

noncomputable def distanceEqualityTimes
    {M : Type*} [MetricSpace M] (p q : M) (γ : ℝ → M) (radius : ℝ) : Set ℝ :=
  Icc radius (dist p q) ∩ {t | dist p q = t + dist (γ t) q}

theorem distanceEqualityTimes_exists_max
    {M : Type*} [MetricSpace M] {p q : M} {γ : ℝ → M} {radius : ℝ}
    (hclosed : IsClosed (distanceEqualityTimes p q γ radius))
    (hnonempty : (distanceEqualityTimes p q γ radius).Nonempty) :
    sSup (distanceEqualityTimes p q γ radius) ∈
      distanceEqualityTimes p q γ radius := by
  apply hclosed.csSup_mem hnonempty
  exact ⟨dist p q, fun _ ht => ht.1.2⟩

theorem distanceEqualityTimes_max_eq_dist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) {p q : M}
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {radius : ℝ} (hradius : 0 < radius) (hradiusDistance : radius ≤ dist p q)
    (hradiusEq : dist p q = radius + dist
      (Exponential.globalOrbit I M hglobal
        (⟨p, velocity⟩ : TangentBundle I M) radius).1 q) :
    sSup (distanceEqualityTimes p q
      (fun t => (Exponential.globalOrbit I M hglobal
        (⟨p, velocity⟩ : TangentBundle I M) t).1) radius) = dist p q := by
  let ray : ℝ → M := fun t => (Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M) t).1
  let S := distanceEqualityTimes p q ray radius
  have hrayContinuous : Continuous ray := by
    exact (FiberBundle.continuous_proj E (fun z : M => TangentSpace I z)).comp
      (Exponential.globalOrbit_isMIntegralCurve hglobal
        (⟨p, velocity⟩ : TangentBundle I M)).continuous
  have hrightContinuous : Continuous (fun t => t + dist (ray t) q) :=
    continuous_id.add (hrayContinuous.dist continuous_const)
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq continuous_const hrightContinuous)
  have hradiusS : radius ∈ S := ⟨⟨le_rfl, hradiusDistance⟩, hradiusEq⟩
  have hSnonempty : S.Nonempty := ⟨radius, hradiusS⟩
  have hSbounded : BddAbove S := ⟨dist p q, fun _ ht => ht.1.2⟩
  have hmaximalS : sSup S ∈ S := distanceEqualityTimes_exists_max hSclosed hSnonempty
  apply le_antisymm hmaximalS.1.2
  by_contra hnot
  have hmaximalLt : sSup S < dist p q := lt_of_not_ge hnot
  have hmaximalPos : 0 < sSup S := hradius.trans_le hmaximalS.1.1
  obtain ⟨u, hmaximalU, huDistance, huEq⟩ := distanceEqualityTimes_extend
    hcomplete hglobal velocity hvelocity hmaximalPos hmaximalLt hmaximalS.2
  have huS : u ∈ S := ⟨⟨hmaximalS.1.1.trans hmaximalU.le, huDistance.le⟩, huEq⟩
  exact (not_lt_of_ge (le_csSup hSbounded huS)) hmaximalU

theorem unitRay_reaches
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) {p q : M} (hpq : p ≠ q) :
    ∃ velocity : TangentSpace I p, ‖velocity‖ = 1 ∧
      (Exponential.globalOrbit I M hglobal
        (⟨p, velocity⟩ : TangentBundle I M) (dist p q)).1 = q := by
  obtain ⟨radius, hradius, x, hxSphere, hsplit, velocity, hvelocity, hrayRadius⟩ :=
    initial_minimizing_ray hglobal hpq
  let lift := Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M)
  let ray : ℝ → M := fun t => (lift t).1
  let distance := dist p q
  have hradiusDistance : radius ≤ distance := by
    dsimp only [distance]
    rw [hsplit]
    exact le_add_of_nonneg_right dist_nonneg
  have hradiusEq : distance = radius + dist (ray radius) q := by
    dsimp only [distance, ray, lift]
    rw [hrayRadius]
    exact hsplit
  let S : Set ℝ := Icc radius distance ∩
    {t | distance = t + dist (ray t) q}
  have hrayContinuous : Continuous ray := by
    exact (FiberBundle.continuous_proj E (fun z : M => TangentSpace I z)).comp
      (Exponential.globalOrbit_isMIntegralCurve hglobal
        (⟨p, velocity⟩ : TangentBundle I M)).continuous
  have hrightContinuous : Continuous (fun t => t + dist (ray t) q) :=
    continuous_id.add (hrayContinuous.dist continuous_const)
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq continuous_const hrightContinuous)
  have hradiusS : radius ∈ S := ⟨⟨le_rfl, hradiusDistance⟩, hradiusEq⟩
  have hSnonempty : S.Nonempty := ⟨radius, hradiusS⟩
  have hSbounded : BddAbove S := ⟨distance, fun _ ht => ht.1.2⟩
  let maximal := sSup S
  have hmaximalS : maximal ∈ S := hSclosed.csSup_mem hSnonempty hSbounded
  have hmaximalPos : 0 < maximal := hradius.trans_le hmaximalS.1.1
  have hmaximalEq : maximal = distance := by
    exact distanceEqualityTimes_max_eq_dist hcomplete hglobal velocity hvelocity
      hradius hradiusDistance hradiusEq
  have hterminal := hmaximalS.2
  rw [hmaximalEq] at hterminal
  change distance = distance + dist (ray distance) q at hterminal
  have hzero : dist (ray distance) q = 0 := by
    linarith [dist_nonneg (x := ray distance) (y := q)]
  refine ⟨velocity, hvelocity, ?_⟩
  exact dist_eq_zero.mp hzero

theorem exists_minimizing_geodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) (p q : M) :
    ∃ velocity : TangentSpace I p, ‖velocity‖ = dist p q ∧
      Exponential.exp I M hglobal p velocity = q := by
  by_cases hpq : p = q
  · subst q
    refine ⟨0, by simp, ?_⟩
    change (Exponential.globalOrbit I M hglobal
      (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) 1).1 = p
    have hscaled := Exponential.globalOrbit_fiberScale hglobal
      (⟨p, (0 : TangentSpace I p)⟩ : TangentBundle I M) 0 1
    have hbase := congrArg (fun z : TangentBundle I M => z.1) hscaled
    simpa only [GeodesicFlow.fiberScale, zero_smul, one_mul,
      Exponential.globalOrbit_zero] using hbase
  · obtain ⟨unitVelocity, hunitVelocity, hterminal⟩ :=
      unitRay_reaches hcomplete hglobal hpq
    refine ⟨dist p q • unitVelocity, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, hunitVelocity, mul_one]
    · rw [Exponential.exp_smul_eq_orbit]
      exact hterminal

lemma dist_exp_le_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hglobal : Exponential.HasGlobalSprayOrbits I M) (p : M)
    (velocity : TangentSpace I p) :
    dist p (Exponential.exp I M hglobal p velocity) ≤ ‖velocity‖ := by
  let lift := Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M)
  have hzero : (0 : ℝ) ∈ Ioo (-1) 2 := by norm_num
  have hone : (1 : ℝ) ∈ Ioo (-1) 2 := by norm_num
  have hintegral := (Exponential.globalOrbit_isMIntegralCurve hglobal
    (⟨p, velocity⟩ : TangentBundle I M)).isMIntegralCurveOn (Ioo (-1) 2)
  have hbound := GeodesicExtension.projectedSpray_edist_le hintegral hzero hone
  have hzeroState : lift 0 = (⟨p, velocity⟩ : TangentBundle I M) :=
    Exponential.globalOrbit_zero hglobal _
  change edist (lift 0).1 (lift 1).1 ≤
    ENNReal.ofReal ‖(lift 0).2‖ * ENNReal.ofReal |(1 : ℝ) - 0| at hbound
  rw [hzeroState, edist_dist] at hbound
  norm_num at hbound
  have hbound' : ENNReal.ofReal
      (dist p (Exponential.exp I M hglobal p velocity)) ≤ ENNReal.ofReal ‖velocity‖ := by
    simpa only [lift, Exponential.exp, ofReal_norm] using hbound
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hbound'

theorem exp_image_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) (p : M) {radius : ℝ}
    (_hradius : 0 ≤ radius) :
    closedBall p radius = Exponential.exp I M hglobal p ''
      closedBall (0 : TangentSpace I p) radius := by
  ext q
  constructor
  · intro hq
    obtain ⟨velocity, hnorm, hexp⟩ :=
      exists_minimizing_geodesic hcomplete hglobal p q
    refine ⟨velocity, ?_, hexp⟩
    rw [mem_closedBall, dist_zero_right, hnorm]
    simpa only [mem_closedBall, dist_comm] using hq
  · rintro ⟨velocity, hvelocity, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hvelocity
    rw [mem_closedBall, dist_comm]
    exact (dist_exp_le_norm hglobal p velocity).trans hvelocity

theorem isCompact_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) (p : M) (radius : ℝ) :
    IsCompact (closedBall p radius) := by
  by_cases hradius : 0 ≤ radius
  · rw [exp_image_closedBall hcomplete hglobal p hradius]
    letI : FiniteDimensional ℝ (TangentSpace I p) :=
      FiniteDimensional.of_injective
        (GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
        (GeodesicODE.tangentToModelLinearEquiv I p).injective
    letI : ProperSpace (TangentSpace I p) :=
      FiniteDimensional.proper_real (TangentSpace I p)
    exact (ProperSpace.isCompact_closedBall (0 : TangentSpace I p) radius).image
      (Exponential.exp_continuous hglobal p)
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hradius)]
    exact isCompact_empty

theorem properSpaceOfGeodesicallyComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) : ProperSpace M where
  isCompact_closedBall := isCompact_closedBall hcomplete hglobal

theorem exists_compact_metricSphere
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] (p : M) :
    ∃ radius : ℝ, 0 < radius ∧ IsCompact (sphere p radius) := by
  obtain ⟨radius, hradius, hcompact⟩ := Metric.exists_isCompact_closedBall p
  exact ⟨radius, hradius,
    hcompact.of_isClosed_subset isClosed_sphere sphere_subset_closedBall⟩

theorem exists_compact_normalSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [LocallyCompactSpace M]
    (hcomplete : LeanEval.Geometry.IsGeodesicallyComplete M)
    (hglobal : Exponential.HasGlobalSprayOrbits I M) (p : M) :
    ∃ radius : ℝ, 0 < radius ∧ IsCompact (sphere p radius) ∧
      (∀ x ∈ sphere p radius, ∃ velocity : TangentSpace I p,
        ‖velocity‖ = radius ∧ Exponential.exp I M hglobal p velocity = x) ∧
      ∀ x ∈ sphere p radius, ∃ velocity : TangentSpace I p,
        ‖velocity‖ = 1 ∧
        (Exponential.globalOrbit I M hglobal
          (⟨p, velocity⟩ : TangentBundle I M) radius).1 = x ∧
        ∀ s ∈ Icc 0 radius,
          dist p (Exponential.globalOrbit I M hglobal
            (⟨p, velocity⟩ : TangentBundle I M) s).1 = s := by
  obtain ⟨radius, hradius, hcompact⟩ := exists_compact_metricSphere p
  have honto : ∀ x ∈ sphere p radius, ∃ velocity : TangentSpace I p,
      ‖velocity‖ = radius ∧ Exponential.exp I M hglobal p velocity = x := by
    intro x hx
    obtain ⟨velocity, hvelocity, hexp⟩ :=
      exists_minimizing_geodesic hcomplete hglobal p x
    refine ⟨velocity, ?_, hexp⟩
    rw [hvelocity]
    simpa only [mem_sphere, dist_comm] using hx
  refine ⟨radius, hradius, hcompact, honto, ?_⟩
  intro x hx
  obtain ⟨original, horiginalNorm, horiginalExp⟩ := honto x hx
  let velocity : TangentSpace I p := radius⁻¹ • original
  have hvelocity : ‖velocity‖ = 1 := by
    dsimp only [velocity]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hradius, horiginalNorm,
      inv_mul_cancel₀ hradius.ne']
  have hendpoint : (Exponential.globalOrbit I M hglobal
      (⟨p, velocity⟩ : TangentBundle I M) radius).1 = x := by
    have hscaled := Exponential.globalOrbit_fiberScale hglobal
      (⟨p, original⟩ : TangentBundle I M) radius⁻¹ radius
    rw [mul_inv_cancel₀ hradius.ne'] at hscaled
    calc
      (Exponential.globalOrbit I M hglobal
          (⟨p, velocity⟩ : TangentBundle I M) radius).1 =
          (GeodesicFlow.fiberScale I radius⁻¹
            (Exponential.globalOrbit I M hglobal
              (⟨p, original⟩ : TangentBundle I M) 1)).1 :=
        congrArg (fun state : TangentBundle I M => state.1) hscaled
      _ = (Exponential.globalOrbit I M hglobal
          (⟨p, original⟩ : TangentBundle I M) 1).1 := rfl
      _ = x := horiginalExp
  refine ⟨velocity, hvelocity, hendpoint, ?_⟩
  intro s hs
  let ray : ℝ → M := fun t => (Exponential.globalOrbit I M hglobal
    (⟨p, velocity⟩ : TangentBundle I M) t).1
  have hrayZero : ray 0 = p := by
    dsimp only [ray]
    rw [Exponential.globalOrbit_zero]
  have hrayRadius : ray radius = x := hendpoint
  have hupperRaw := unitOrbit_dist_le hglobal velocity hvelocity 0 s
  have hupper : dist p (ray s) ≤ s := by
    change dist (ray 0) (ray s) ≤ |s - 0| at hupperRaw
    rw [hrayZero, sub_zero, abs_of_nonneg hs.1] at hupperRaw
    exact hupperRaw
  have htailRaw := unitOrbit_dist_le hglobal velocity hvelocity s radius
  have htail : dist (ray s) x ≤ radius - s := by
    change dist (ray s) (ray radius) ≤ |radius - s| at htailRaw
    rw [hrayRadius, abs_of_nonneg (sub_nonneg.mpr hs.2)] at htailRaw
    exact htailRaw
  have hxDistance : dist p x = radius := by
    simpa only [mem_sphere, dist_comm] using hx
  have hlower : s ≤ dist p (ray s) := by
    have htriangle := dist_triangle p (ray s) x
    linarith
  exact le_antisymm hupper hlower

theorem normalSphere_exists_min_dist
    {M : Type*} [MetricSpace M] {p q : M} {radius : ℝ}
    (hcompact : IsCompact (sphere p radius)) (hnonempty : (sphere p radius).Nonempty) :
    ∃ x ∈ sphere p radius, IsMinOn (fun y => dist y q) (sphere p radius) x :=
  hcompact.exists_isMinOn hnonempty
    ((continuous_id.dist (continuous_const : Continuous fun _ : M => q)).continuousOn)

theorem normalSphere_distance_split
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p q : M} {radius : ℝ} (hradius : 0 ≤ radius)
    (hfar : radius ≤ dist p q) (hcompact : IsCompact (sphere p radius)) :
    ∃ x ∈ sphere p radius, dist p q = radius + dist x q :=
  compactSphere_distanceSplitting (I := I) hradius hfar hcompact

end Submission.Properness
