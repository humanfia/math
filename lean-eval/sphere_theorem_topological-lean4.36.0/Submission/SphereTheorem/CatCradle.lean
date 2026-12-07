import Submission.SphereTheorem.VariableCurvature

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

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

theorem IsMetricSegment.first_subsegment
    {X : Type*} [PseudoMetricSpace X]
    {first last : X} {curve : ℝ → X}
    (segment : IsMetricSegment first last curve)
    {time : ℝ} (htime : time ∈ Icc (0 : ℝ) 1) :
    IsMetricSegment first (curve time) (fun parameter => curve (parameter * time)) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hdistance :
      dist first (curve time) = time * dist first last := by
    calc
      dist first (curve time) = dist (curve 0) (curve time) := by
        rw [segment.start_eq]
      _ = |time - 0| * dist first last :=
        segment.dist_eq 0 hzero time htime
      _ = time * dist first last := by
        rw [sub_zero, abs_of_nonneg htime.1]
  refine ⟨by simp only [zero_mul, segment.start_eq],
    by simp only [one_mul], ?_⟩
  intro source hsource target htarget
  have hsourceTime : source * time ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hsource.1 htime.1
    · calc
        source * time ≤ 1 * time :=
          mul_le_mul_of_nonneg_right hsource.2 htime.1
        _ = time := one_mul time
        _ ≤ 1 := htime.2
  have htargetTime : target * time ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg htarget.1 htime.1
    · calc
        target * time ≤ 1 * time :=
          mul_le_mul_of_nonneg_right htarget.2 htime.1
        _ = time := one_mul time
        _ ≤ 1 := htime.2
  rw [segment.dist_eq _ hsourceTime _ htargetTime, hdistance]
  rw [show target * time - source * time = (target - source) * time by ring,
    abs_mul, abs_of_nonneg htime.1]
  ring

theorem IsMetricSegment.second_subsegment
    {X : Type*} [PseudoMetricSpace X]
    {first last : X} {curve : ℝ → X}
    (segment : IsMetricSegment first last curve)
    {time : ℝ} (htime : time ∈ Icc (0 : ℝ) 1) :
    IsMetricSegment (curve time) last
      (fun parameter => curve (time + (1 - time) * parameter)) := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hdistance :
      dist (curve time) last = (1 - time) * dist first last := by
    calc
      dist (curve time) last = dist (curve time) (curve 1) := by
        rw [segment.end_eq]
      _ = |1 - time| * dist first last :=
        segment.dist_eq time htime 1 hone
      _ = (1 - time) * dist first last := by
        rw [abs_of_nonneg (sub_nonneg.mpr htime.2)]
  refine ⟨by simp only [mul_zero, add_zero],
    by
      have hparameter : time + (1 - time) * 1 = 1 := by ring
      rw [hparameter, segment.end_eq], ?_⟩
  intro source hsource target htarget
  have hscale : 0 ≤ 1 - time := sub_nonneg.mpr htime.2
  have hsourceTime : time + (1 - time) * source ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg htime.1 (mul_nonneg hscale hsource.1)
    · calc
        time + (1 - time) * source ≤ time + (1 - time) * 1 := by
          have hproduct :=
            mul_le_mul_of_nonneg_left hsource.2 hscale
          linarith
        _ = 1 := by ring
  have htargetTime : time + (1 - time) * target ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg htime.1 (mul_nonneg hscale htarget.1)
    · calc
        time + (1 - time) * target ≤ time + (1 - time) * 1 := by
          have hproduct :=
            mul_le_mul_of_nonneg_left htarget.2 hscale
          linarith
        _ = 1 := by ring
  rw [segment.dist_eq _ hsourceTime _ htargetTime, hdistance]
  rw [show (time + (1 - time) * target) -
      (time + (1 - time) * source) =
        (target - source) * (1 - time) by ring,
    abs_mul, abs_of_nonneg hscale]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem tangentTransport_neg
    {first last : M} (hfirstLast : first = last)
    (vector : TangentSpace I first) :
    hfirstLast ▸ (-vector) = -(hfirstLast ▸ vector) := by
  cases hfirstLast
  rfl

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
    (first last : M) (direction : TangentSpace I first)
    (hdirection : ‖direction‖ = 1)
    (hendpoint :
      expMap (I := I) (M := M) first
        ((dist first last) • direction) = last)
    (hpositive : 0 < dist first last) :
    ∃ edge : CoherentMinimizingGeodesicEdge (I := I) first last,
      edge.forward = (dist first last) • direction ∧
        edge.unitForward = direction := by
  let length := dist first last
  let forward : TangentSpace I first := length • direction
  have hlength : 0 < length := hpositive
  have hradial :
      RadialMinimizesTo (I := I) (M := M) first direction length := by
    apply radialMinimizesTo_of_endpointDistance
      (I := I) (M := M) first direction hdirection hlength.le
    rw [← expMap_smul, hendpoint]
  have hforwardNorm : ‖forward‖ = dist first last := by
    dsimp only [forward, length]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpositive, hdirection, mul_one]
  have hmetric :
      IsMetricSegment first last
        (geodesic (I := I) (M := M) first forward) := by
    refine ⟨by simp only [geodesic, globalGeodesicOrbit_initial], ?_, ?_⟩
    · simpa only [expMap] using hendpoint
    · intro source hsource target htarget
      have hsourceScaled : source * length ∈ Icc (0 : ℝ) length := by
        constructor
        · exact mul_nonneg hsource.1 hlength.le
        · calc
            source * length ≤ 1 * length :=
              mul_le_mul_of_nonneg_right hsource.2 hlength.le
            _ = length := one_mul length
      have htargetScaled : target * length ∈ Icc (0 : ℝ) length := by
        constructor
        · exact mul_nonneg htarget.1 hlength.le
        · calc
            target * length ≤ 1 * length :=
              mul_le_mul_of_nonneg_right htarget.2 hlength.le
            _ = length := one_mul length
      have hsourceDistance :
          dist first
              (geodesic (I := I) (M := M) first direction
                (source * length)) =
            source * length :=
        hradial.2 (source * length) hsourceScaled
      have htargetDistance :
          dist first
              (geodesic (I := I) (M := M) first direction
                (target * length)) =
            target * length :=
        hradial.2 (target * length) htargetScaled
      have hsourceCurve :
          geodesic (I := I) (M := M) first forward source =
            geodesic (I := I) (M := M) first direction
              (source * length) := by
        dsimp only [forward]
        exact geodesic_scale (I := I) (M := M)
          first direction length source
      have htargetCurve :
          geodesic (I := I) (M := M) first forward target =
            geodesic (I := I) (M := M) first direction
              (target * length) := by
        dsimp only [forward]
        exact geodesic_scale (I := I) (M := M)
          first direction length target
      rw [hsourceCurve, htargetCurve]
      by_cases hsourceTarget : source ≤ target
      · have hupper := dist_geodesic_le_time_sub
          (I := I) (M := M) first direction hdirection
          (mul_le_mul_of_nonneg_right hsourceTarget hlength.le)
        have hlower := dist_triangle first
          (geodesic (I := I) (M := M) first direction (source * length))
          (geodesic (I := I) (M := M) first direction (target * length))
        rw [hsourceDistance, htargetDistance] at hlower
        rw [abs_of_nonneg (sub_nonneg.mpr hsourceTarget)]
        apply le_antisymm
        · simpa only [sub_mul] using hupper
        · nlinarith
      · have htargetSource : target ≤ source := le_of_not_ge hsourceTarget
        have hupper := dist_geodesic_le_time_sub
          (I := I) (M := M) first direction hdirection
          (mul_le_mul_of_nonneg_right htargetSource hlength.le)
        have hlower := dist_triangle first
          (geodesic (I := I) (M := M) first direction (target * length))
          (geodesic (I := I) (M := M) first direction (source * length))
        rw [htargetDistance, hsourceDistance] at hlower
        rw [abs_of_nonpos (sub_nonpos.mpr htargetSource), neg_sub]
        apply le_antisymm
        · calc
            dist
                (geodesic (I := I) (M := M) first direction
                  (source * length))
                (geodesic (I := I) (M := M) first direction
                  (target * length)) =
              dist
                (geodesic (I := I) (M := M) first direction
                  (target * length))
                (geodesic (I := I) (M := M) first direction
                  (source * length)) := dist_comm _ _
            _ ≤ source * length - target * length := hupper
            _ = (source - target) * dist first last := by
              dsimp only [length]
              ring
        · calc
            (source - target) * dist first last ≤
                dist
                  (geodesic (I := I) (M := M) first direction
                    (target * length))
                  (geodesic (I := I) (M := M) first direction
                    (source * length)) := by
              dsimp only [length] at hlower ⊢
              nlinarith
            _ =
                dist
                  (geodesic (I := I) (M := M) first direction
                    (source * length))
                  (geodesic (I := I) (M := M) first direction
                    (target * length)) := dist_comm _ _
  obtain ⟨edge, hforward, _, _⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_forward
      (I := I) first last forward hforwardNorm hendpoint hmetric
  refine ⟨edge, hforward, ?_⟩
  unfold CoherentMinimizingGeodesicEdge.unitForward
  rw [hforward]
  dsimp only [forward, length]
  rw [smul_smul]
  have hcancel : (dist first last)⁻¹ * dist first last = 1 :=
    inv_mul_cancel₀ hpositive.ne'
  rw [hcancel, one_smul]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem weakHingeDistance_of_not_counterexample
    {curvature perimeter : ℝ}
    (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstEndpoint :
      expMap (I := I) (M := M) vertex
        ((dist vertex firstPoint) • first) = firstPoint)
    (hlastEndpoint :
      expMap (I := I) (M := M) vertex
        ((dist vertex lastPoint) • last) = lastPoint)
    (hfirstPositive : 0 < dist vertex firstPoint)
    (hlastPositive : 0 < dist vertex lastPoint)
    (hperimeter :
      perimeter =
        dist vertex firstPoint + dist vertex lastPoint +
          dist firstPoint lastPoint)
    (hnot : perimeter ∉ positiveHingeCounterexamplePerimeters
      (I := I) (M := M) curvature) :
    dist firstPoint lastPoint ≤
      modelHingeDistance curvature
        (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  by_contra hweak
  apply hnot
  exact ⟨{
    vertex := vertex
    firstPoint := firstPoint
    lastPoint := lastPoint
    first := first
    last := last
    first_unit := hfirstUnit
    last_unit := hlastUnit
    first_endpoint := hfirstEndpoint
    last_endpoint := hlastEndpoint
    first_positive := hfirstPositive
    last_positive := hlastPositive
    perimeter_eq := hperimeter
    violates := lt_of_not_ge hweak }⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem CoherentMinimizingGeodesicEdge.exists_straightSplit
    {first last : M}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first last)
    (hfirstLast : first ≠ last)
    {time : ℝ} (htimePos : 0 < time) (htimeLt : time < 1) :
    ∃ (middle : M)
        (straight : StraightMinimizingGeodesicEdgePair (I := I)
          first middle last),
      middle = geodesic (I := I) (M := M) first edge.forward time ∧
        dist first middle = time * dist first last ∧
        dist middle last = (1 - time) * dist first last ∧
        straight.firstMiddle.unitForward = edge.unitForward ∧
        ∀ parameter,
          geodesic (I := I) (M := M) middle
              straight.middleLast.forward parameter =
            geodesic (I := I) (M := M) first edge.forward
              (time + (1 - time) * parameter) := by
  let initial : TangentBundle I M := ⟨first, edge.forward⟩
  let middleState : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M) initial time
  let firstForward : TangentSpace I first := time • edge.forward
  let secondForward : TangentSpace I middleState.1 :=
    (1 - time) • middleState.2
  have htime : time ∈ Icc (0 : ℝ) 1 := ⟨htimePos.le, htimeLt.le⟩
  have hfirstDistance :
      dist first middleState.1 = time * dist first last := by
    calc
      dist first middleState.1 =
          dist (geodesic (I := I) (M := M) first edge.forward 0)
            (geodesic (I := I) (M := M) first edge.forward time) := by
        rw [edge.forward_minimizing.start_eq]
        rfl
      _ = |time - 0| * dist first last :=
        edge.forward_minimizing.dist_eq 0
          (by constructor <;> norm_num) time htime
      _ = time * dist first last := by
        rw [sub_zero, abs_of_pos htimePos]
  have hsecondDistance :
      dist middleState.1 last = (1 - time) * dist first last := by
    calc
      dist middleState.1 last =
          dist (geodesic (I := I) (M := M) first edge.forward time)
            (geodesic (I := I) (M := M) first edge.forward 1) := by
        rw [edge.forward_minimizing.end_eq]
        rfl
      _ = |1 - time| * dist first last :=
        edge.forward_minimizing.dist_eq time htime 1
          (by constructor <;> norm_num)
      _ = (1 - time) * dist first last := by
        rw [abs_of_pos (sub_pos.mpr htimeLt)]
  have hfirstMetric : IsMetricSegment first middleState.1
      (geodesic (I := I) (M := M) first firstForward) := by
    have hsubsegment := edge.forward_minimizing.first_subsegment htime
    rw [show geodesic (I := I) (M := M) first firstForward =
      fun parameter => geodesic (I := I) (M := M) first edge.forward
        (parameter * time) by
          funext parameter
          exact geodesic_scale (I := I) (M := M)
            first edge.forward time parameter]
    exact hsubsegment
  have hsecondCurve (parameter : ℝ) :
      geodesic (I := I) (M := M) middleState.1 secondForward parameter =
        geodesic (I := I) (M := M) first edge.forward
          (time + (1 - time) * parameter) := by
    change
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨middleState.1, secondForward⟩ : TangentBundle I M) parameter).1 =
      (globalGeodesicOrbit (I := I) (M := M) initial
        (time + (1 - time) * parameter)).1
    calc
      (globalGeodesicOrbit (I := I) (M := M)
          (⟨middleState.1, secondForward⟩ : TangentBundle I M) parameter).1 =
          (globalGeodesicOrbit (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I (1 - time) middleState)
              parameter).1 := by rfl
      _ = (Submission.GeodesicFlow.fiberScale I (1 - time)
            (globalGeodesicOrbit (I := I) (M := M) middleState
              (parameter * (1 - time)))).1 := by
            exact congrArg Bundle.TotalSpace.proj
              (globalGeodesicOrbit_scale (I := I) (M := M)
                middleState (1 - time) parameter)
      _ = (globalGeodesicOrbit (I := I) (M := M) middleState
              (parameter * (1 - time))).1 := rfl
      _ = (globalGeodesicOrbit (I := I) (M := M) initial
              (parameter * (1 - time) + time)).1 := by
            exact congrArg Bundle.TotalSpace.proj
              (globalGeodesicOrbit_add (I := I) (M := M)
                initial time (parameter * (1 - time)))
      _ = (globalGeodesicOrbit (I := I) (M := M) initial
              (time + (1 - time) * parameter)).1 := by
            congr 2
            ring
  have hsecondMetric : IsMetricSegment middleState.1 last
      (geodesic (I := I) (M := M) middleState.1 secondForward) := by
    rw [show geodesic (I := I) (M := M) middleState.1 secondForward =
      fun parameter => geodesic (I := I) (M := M) first edge.forward
        (time + (1 - time) * parameter) by
          funext parameter
          exact hsecondCurve parameter]
    exact edge.forward_minimizing.second_subsegment htime
  have hfirstNorm : ‖firstForward‖ = dist first middleState.1 := by
    dsimp only [firstForward]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htimePos,
      edge.forward_norm, hfirstDistance]
  have hsecondNorm : ‖secondForward‖ = dist middleState.1 last := by
    have hmiddleNorm :
        ‖middleState.2‖ = ‖edge.forward‖ := by
      exact globalGeodesicOrbit_snd_norm
        (I := I) (M := M) initial time
    dsimp only [secondForward]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr htimeLt), hmiddleNorm,
      edge.forward_norm, hsecondDistance]
  obtain ⟨firstMiddle, hfirstForward, hfirstTerminalBase,
      hfirstBackward⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_forward
      (I := I) first middleState.1 firstForward hfirstNorm
        hfirstMetric.end_eq hfirstMetric
  obtain ⟨middleLast, hsecondForward, _, _⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_forward
      (I := I) middleState.1 last secondForward hsecondNorm
        hsecondMetric.end_eq hsecondMetric
  let firstTerminal : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M)
      (⟨first, firstForward⟩ : TangentBundle I M) 1
  have hfirstTerminal :
      firstTerminal =
        Submission.GeodesicFlow.fiberScale I time middleState := by
    have hscaledInitial :
        (⟨first, firstForward⟩ : TangentBundle I M) =
          Submission.GeodesicFlow.fiberScale I time initial := by
      rfl
    dsimp only [firstTerminal]
    rw [hscaledInitial]
    simpa only [middleState, one_mul] using
      globalGeodesicOrbit_scale (I := I) (M := M) initial time 1
  have hterminalBase :
      congrArg Bundle.TotalSpace.proj hfirstTerminal =
        hfirstTerminalBase := Subsingleton.elim _ _
  have hterminalSnd :
      hfirstTerminalBase ▸ firstTerminal.2 =
        time • middleState.2 := by
    rw [← hterminalBase]
    simpa only [Submission.GeodesicFlow.fiberScale] using
      totalSpace_transport_snd_eq hfirstTerminal
  have hfirstBackwardScaled :
      firstMiddle.backward = -(time • middleState.2) := by
    have htransportNeg :
        hfirstTerminalBase ▸ (-firstTerminal.2) =
          -(hfirstTerminalBase ▸ firstTerminal.2) := by
      exact tangentTransport_neg hfirstTerminalBase firstTerminal.2
    calc
      firstMiddle.backward =
          hfirstTerminalBase ▸ (-firstTerminal.2) := hfirstBackward
      _ = -(hfirstTerminalBase ▸ firstTerminal.2) := htransportNeg
      _ = -(time • middleState.2) := by rw [hterminalSnd]
  have hfirstNe : first ≠ middleState.1 := by
    apply dist_pos.mp
    rw [hfirstDistance]
    exact mul_pos htimePos (dist_pos.mpr hfirstLast)
  have hsecondNe : middleState.1 ≠ last := by
    apply dist_pos.mp
    rw [hsecondDistance]
    exact mul_pos (sub_pos.mpr htimeLt) (dist_pos.mpr hfirstLast)
  have hunitNeg :
      firstMiddle.reverse.unitForward = -middleLast.unitForward := by
    have hfirstScalarNe :
        time * dist first last ≠ 0 :=
      mul_ne_zero htimePos.ne' (dist_pos.mpr hfirstLast).ne'
    have hsecondScalarNe :
        (1 - time) * dist first last ≠ 0 :=
      mul_ne_zero (sub_pos.mpr htimeLt).ne'
        (dist_pos.mpr hfirstLast).ne'
    have hcoefficient :
        -((time * dist first last)⁻¹ * time) =
          -(((1 - time) * dist first last)⁻¹ * (1 - time)) := by
      field_simp [htimePos.ne', (sub_pos.mpr htimeLt).ne',
        (dist_pos.mpr hfirstLast).ne', hfirstScalarNe, hsecondScalarNe]
    unfold CoherentMinimizingGeodesicEdge.unitForward
    rw [dist_comm middleState.1 first, hfirstDistance, hsecondDistance,
      show firstMiddle.reverse.forward = firstMiddle.backward by rfl,
      hfirstBackwardScaled, hsecondForward]
    dsimp only [secondForward]
    simpa only [smul_neg, smul_smul, neg_smul] using
      congrArg (fun scalar : ℝ => scalar • middleState.2) hcoefficient
  have hstraight :
      InnerProductGeometry.angle firstMiddle.reverse.unitForward
          middleLast.unitForward = Real.pi := by
    rw [hunitNeg]
    have hunitNonzero : middleLast.unitForward ≠ 0 := by
      intro hzero
      have hnorm := middleLast.unitForward_norm hsecondNe
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    exact InnerProductGeometry.angle_neg_self_of_nonzero hunitNonzero
  have hfirstUnitDirection :
      firstMiddle.unitForward = edge.unitForward := by
    have hscalar :
        (time * dist first last)⁻¹ * time =
          (dist first last)⁻¹ := by
      field_simp [htimePos.ne', (dist_pos.mpr hfirstLast).ne']
    unfold CoherentMinimizingGeodesicEdge.unitForward
    rw [hfirstDistance, hfirstForward]
    dsimp only [firstForward]
    simpa only [smul_smul] using
      congrArg (fun scalar : ℝ => scalar • edge.forward) hscalar
  refine ⟨middleState.1, {
    firstMiddle := firstMiddle
    middleLast := middleLast
    first_ne_middle := hfirstNe
    middle_ne_last := hsecondNe
    distance_add := ?_
    angle_eq_pi := hstraight }, ?_, hfirstDistance, hsecondDistance,
      hfirstUnitDirection, ?_⟩
  · rw [hfirstDistance, hsecondDistance]
    ring
  · rfl
  · intro parameter
    rw [hsecondForward]
    exact hsecondCurve parameter

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem CoherentMinimizingGeodesicEdge.exists_uniform_cross_margin
    {first last other : M}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first last)
    (hdisjoint : ∀ time ∈ Icc (0 : ℝ) 1,
      geodesic (I := I) (M := M) first edge.forward time ≠ other)
    {diameter : ℝ}
    (hperimeter :
      dist first last + dist first other + dist last other < 2 * diameter) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ time ∈ Icc (0 : ℝ) 1,
        margin ≤ dist
          (geodesic (I := I) (M := M) first edge.forward time) other ∧
        dist (geodesic (I := I) (M := M) first edge.forward time) other +
            margin ≤ diameter := by
  let curve := geodesic (I := I) (M := M) first edge.forward
  let cross : ℝ → ℝ := fun time => dist (curve time) other
  let clearance : ℝ → ℝ := fun time =>
    min (cross time) (diameter - cross time)
  have hcrossLt :
      ∀ time ∈ Icc (0 : ℝ) 1, cross time < diameter := by
    intro time htime
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hfirstDistance :
        dist first (curve time) = time * dist first last := by
      calc
        dist first (curve time) = dist (curve 0) (curve time) := by
          dsimp only [curve]
          rw [edge.forward_minimizing.start_eq]
        _ = |time - 0| * dist first last :=
          edge.forward_minimizing.dist_eq 0 hzero time htime
        _ = time * dist first last := by
          rw [sub_zero, abs_of_nonneg htime.1]
    have hlastDistance :
        dist (curve time) last = (1 - time) * dist first last := by
      calc
        dist (curve time) last = dist (curve time) (curve 1) := by
          dsimp only [curve]
          rw [edge.forward_minimizing.end_eq]
        _ = |1 - time| * dist first last :=
          edge.forward_minimizing.dist_eq time htime 1 hone
        _ = (1 - time) * dist first last := by
          rw [abs_of_nonneg (sub_nonneg.mpr htime.2)]
    have hleft := dist_triangle (curve time) first other
    have hright := dist_triangle (curve time) last other
    have hfirstDistanceReverse :
        dist (curve time) first = time * dist first last :=
      (dist_comm _ _).trans hfirstDistance
    rw [hfirstDistanceReverse] at hleft
    rw [hlastDistance] at hright
    dsimp only [cross]
    linarith
  have hclearancePositive :
      ∀ time ∈ Icc (0 : ℝ) 1, 0 < clearance time := by
    intro time htime
    dsimp only [clearance]
    exact lt_min
      (dist_pos.mpr (hdisjoint time htime))
      (sub_pos.mpr (hcrossLt time htime))
  have hcontinuous : Continuous clearance := by
    have hcurve :
        Continuous (geodesic (I := I) (M := M) first edge.forward) :=
      geodesic_continuous (I := I) (M := M) first edge.forward
    have hcross : Continuous cross := by
      dsimp only [cross, curve]
      exact hcurve.dist continuous_const
    dsimp only [clearance]
    exact hcross.min (continuous_const.sub hcross)
  obtain ⟨time, htime, hminimal⟩ :=
    isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      hcontinuous.continuousOn
  let margin := clearance time
  have hmargin : 0 < margin := hclearancePositive time htime
  refine ⟨margin, hmargin, ?_⟩
  intro current hcurrent
  have hle : margin ≤ clearance current := hminimal hcurrent
  have hleft : clearance current ≤ cross current := min_le_left _ _
  have hright : clearance current ≤ diameter - cross current := min_le_right _ _
  constructor
  · exact hle.trans hleft
  · dsimp only [cross, curve] at hle hright ⊢
    linarith

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem PositiveHingeCounterexample.side_geodesic_ne_other
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (edge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint)
    (hfirstBound :
      dist counterexample.vertex counterexample.firstPoint ≤
        Real.pi / Real.sqrt curvature)
    (hlastBound :
      dist counterexample.vertex counterexample.lastPoint ≤
        Real.pi / Real.sqrt curvature)
    (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
    geodesic (I := I) (M := M)
      counterexample.vertex edge.forward time ≠ counterexample.lastPoint := by
  intro heq
  let curve :=
    geodesic (I := I) (M := M) counterexample.vertex edge.forward
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> norm_num
  have hfirstDistance :
      dist counterexample.vertex (curve time) =
        time * dist counterexample.vertex counterexample.firstPoint := by
    calc
      dist counterexample.vertex (curve time) =
          dist (curve 0) (curve time) := by
        dsimp only [curve]
        rw [edge.forward_minimizing.start_eq]
      _ = |time - 0| *
          dist counterexample.vertex counterexample.firstPoint :=
        edge.forward_minimizing.dist_eq 0 hzero time htime
      _ = time * dist counterexample.vertex counterexample.firstPoint := by
        rw [sub_zero, abs_of_nonneg htime.1]
  have hoppositeDistance :
      dist counterexample.firstPoint (curve time) =
        (1 - time) *
          dist counterexample.vertex counterexample.firstPoint := by
    calc
      dist counterexample.firstPoint (curve time) =
          dist (curve time) (curve 1) := by
        rw [dist_comm]
        dsimp only [curve]
        rw [edge.forward_minimizing.end_eq]
      _ = |1 - time| *
          dist counterexample.vertex counterexample.firstPoint :=
        edge.forward_minimizing.dist_eq time htime 1 hone
      _ = (1 - time) *
          dist counterexample.vertex counterexample.firstPoint := by
        rw [abs_of_nonneg (sub_nonneg.mpr htime.2)]
  have hradius :
      dist counterexample.vertex counterexample.lastPoint =
        time * dist counterexample.vertex counterexample.firstPoint := by
    rw [← heq]
    exact hfirstDistance
  have hopposite :
      dist counterexample.firstPoint counterexample.lastPoint =
        (1 - time) *
          dist counterexample.vertex counterexample.firstPoint := by
    rw [← heq]
    exact hoppositeDistance
  have hreverse := abs_radius_sub_le_modelHingeDistance
    hcurvature counterexample.first_unit counterexample.last_unit
    counterexample.first_positive.le counterexample.last_positive.le
    hfirstBound hlastBound
  rw [hradius] at hreverse
  have habs :
      |dist counterexample.vertex counterexample.firstPoint -
          time * dist counterexample.vertex counterexample.firstPoint| =
        (1 - time) *
          dist counterexample.vertex counterexample.firstPoint := by
    rw [show
      dist counterexample.vertex counterexample.firstPoint -
          time * dist counterexample.vertex counterexample.firstPoint =
        (1 - time) *
          dist counterexample.vertex counterexample.firstPoint by ring,
      abs_of_nonneg
        (mul_nonneg (sub_nonneg.mpr htime.2) dist_nonneg)]
  rw [habs, ← hopposite] at hreverse
  have hviolates := counterexample.violates
  rw [hradius] at hviolates
  exact (not_lt_of_ge hreverse) hviolates

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem PositiveHingeCounterexample.exists_uniform_side_margin
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (edge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint)
    (hfirstBound :
      dist counterexample.vertex counterexample.firstPoint ≤
        Real.pi / Real.sqrt curvature)
    (hlastBound :
      dist counterexample.vertex counterexample.lastPoint ≤
        Real.pi / Real.sqrt curvature)
    (hperimeter :
      perimeter < 2 * (Real.pi / Real.sqrt curvature)) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ time ∈ Icc (0 : ℝ) 1,
        margin ≤ dist
          (geodesic (I := I) (M := M)
            counterexample.vertex edge.forward time)
          counterexample.lastPoint ∧
        dist
            (geodesic (I := I) (M := M)
              counterexample.vertex edge.forward time)
            counterexample.lastPoint +
          margin ≤ Real.pi / Real.sqrt curvature := by
  apply edge.exists_uniform_cross_margin
  · exact counterexample.side_geodesic_ne_other
      hcurvature edge hfirstBound hlastBound
  · rw [← counterexample.perimeter_eq]
    exact hperimeter

structure CatCradleActualState (fixed actual : ℝ) where
  vertex : M
  firstPoint : M
  lastPoint : M
  firstEdge : CoherentMinimizingGeodesicEdge (I := I) vertex firstPoint
  lastEdge : CoherentMinimizingGeodesicEdge (I := I) vertex lastPoint
  first_ne : vertex ≠ firstPoint
  last_ne : vertex ≠ lastPoint
  first_length : dist vertex firstPoint = fixed
  endpoint_length : dist firstPoint lastPoint = actual
  long_gt_fixed : fixed < dist vertex lastPoint

structure ShortArmCatCradleSetup
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter) where
  fixed : ℝ
  middle : M
  straight : StraightMinimizingGeodesicEdgePair
    (I := I) counterexample.vertex middle counterexample.lastPoint
  shortEdge : CoherentMinimizingGeodesicEdge
    (I := I) counterexample.vertex counterexample.firstPoint
  cross : CoherentMinimizingGeodesicEdge
    (I := I) middle counterexample.firstPoint
  fixed_eq :
    fixed = (2 / 5 : ℝ) * dist counterexample.vertex counterexample.lastPoint
  remaining_length :
    dist middle counterexample.lastPoint = fixed
  short_direction :
    shortEdge.unitForward = counterexample.first
  long_direction :
    straight.firstMiddle.unitForward = counterexample.last
  two_fixed_lt_actual :
    2 * fixed < dist counterexample.firstPoint counterexample.lastPoint
  cross_gt_fixed :
    fixed < dist middle counterexample.firstPoint

namespace ShortArmCatCradleSetup

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem fixed_positive
    {curvature perimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample) :
    0 < setup.fixed := by
  rw [setup.fixed_eq]
  exact mul_pos (by norm_num) counterexample.last_positive

noncomputable def initial
    {curvature perimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample) :
    CatCradleActualState (I := I) (M := M) setup.fixed
      (dist counterexample.firstPoint counterexample.lastPoint) where
  vertex := setup.middle
  firstPoint := counterexample.lastPoint
  lastPoint := counterexample.firstPoint
  firstEdge := setup.straight.middleLast
  lastEdge := setup.cross
  first_ne := setup.straight.middle_ne_last
  last_ne := by
    apply dist_pos.mp
    exact setup.fixed_positive.trans setup.cross_gt_fixed
  first_length := setup.remaining_length
  endpoint_length := dist_comm _ _
  long_gt_fixed := setup.cross_gt_fixed

noncomputable def transitionTriangle
    {curvature perimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample) :
    OrientedCoherentMinimizingGeodesicTriangle
      (I := I) counterexample.vertex setup.middle counterexample.firstPoint where
  firstSecond := setup.straight.firstMiddle
  secondThird := setup.cross
  thirdFirst := setup.shortEdge.reverse

end ShortArmCatCradleSetup

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem PositiveHingeCounterexample.exists_shortArmCatCradleSetup
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (hshort :
      dist counterexample.vertex counterexample.firstPoint <
        dist counterexample.vertex counterexample.lastPoint / 5) :
    Nonempty (ShortArmCatCradleSetup (I := I) counterexample) := by
  let long := dist counterexample.vertex counterexample.lastPoint
  have hlong : 0 < long := counterexample.last_positive
  obtain ⟨longEdge, _, hlongDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.lastPoint
      counterexample.last counterexample.last_unit counterexample.last_endpoint
      counterexample.last_positive
  obtain ⟨shortEdge, _, hshortDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.firstPoint
      counterexample.first counterexample.first_unit counterexample.first_endpoint
      counterexample.first_positive
  obtain ⟨middle, straight, _, _, hremaining, hfirstDirection, _⟩ :=
    longEdge.exists_straightSplit
      (dist_pos.mp counterexample.last_positive)
      (show (0 : ℝ) < 3 / 5 by norm_num)
      (show (3 / 5 : ℝ) < 1 by norm_num)
  obtain ⟨cross⟩ :=
    exists_coherentMinimizingGeodesicEdge
      (I := I) middle counterexample.firstPoint
  let fixed := (2 / 5 : ℝ) * long
  have hremainingFixed :
      dist middle counterexample.lastPoint = fixed := by
    rw [hremaining]
    dsimp only [fixed]
    ring
  have hactualLower :
      long - dist counterexample.vertex counterexample.firstPoint ≤
        dist counterexample.firstPoint counterexample.lastPoint := by
    have htriangle := dist_triangle counterexample.vertex
      counterexample.firstPoint counterexample.lastPoint
    dsimp only [long]
    linarith
  have htwoFixed :
      2 * fixed < dist counterexample.firstPoint counterexample.lastPoint := by
    dsimp only [fixed, long]
    linarith
  have hcrossTriangle :
      dist counterexample.firstPoint counterexample.lastPoint ≤
        dist counterexample.firstPoint middle +
          dist middle counterexample.lastPoint :=
    dist_triangle counterexample.firstPoint middle counterexample.lastPoint
  have hcross :
      fixed < dist middle counterexample.firstPoint := by
    rw [dist_comm counterexample.firstPoint middle] at hcrossTriangle
    rw [hremainingFixed] at hcrossTriangle
    linarith
  refine ⟨{
    fixed := fixed
    middle := middle
    straight := straight
    shortEdge := shortEdge
    cross := cross
    fixed_eq := rfl
    remaining_length := hremainingFixed
    short_direction := hshortDirection
    long_direction := hfirstDirection.trans hlongDirection
    two_fixed_lt_actual := htwoFixed
    cross_gt_fixed := hcross }⟩

namespace CatCradleActualState

noncomputable def value
    {fixed actual : ℝ}
    (state : CatCradleActualState (I := I) (M := M) fixed actual) : ℝ :=
  dist state.vertex state.firstPoint + dist state.vertex state.lastPoint

end CatCradleActualState

namespace ShortArmCatCradleSetup

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem initial_value_le_arm_sum
    {curvature perimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample) :
    setup.initial.value ≤
      dist counterexample.vertex counterexample.lastPoint +
        dist counterexample.vertex counterexample.firstPoint := by
  have hcross :=
    dist_triangle setup.middle counterexample.vertex counterexample.firstPoint
  have hfirstDistance :
      dist setup.middle counterexample.vertex =
        dist counterexample.vertex counterexample.lastPoint - setup.fixed := by
    rw [dist_comm setup.middle counterexample.vertex,
      setup.straight.distance_add, setup.remaining_length]
    ring
  dsimp only [initial, CatCradleActualState.value]
  rw [setup.remaining_length]
  linarith

end ShortArmCatCradleSetup

namespace CatCradleActualState

structure Step
    {fixed actual : ℝ}
    (state : CatCradleActualState (I := I) (M := M) fixed actual) where
  middle : M
  straight : StraightMinimizingGeodesicEdgePair
    (I := I) state.vertex middle state.lastPoint
  cross : CoherentMinimizingGeodesicEdge
    (I := I) middle state.firstPoint
  remaining_length : dist middle state.lastPoint = fixed
  cross_gt_fixed : fixed < dist middle state.firstPoint
  first_direction :
    straight.firstMiddle.unitForward = state.lastEdge.unitForward

noncomputable def Step.toState
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    CatCradleActualState (I := I) (M := M) fixed actual where
  vertex := step.middle
  firstPoint := state.lastPoint
  lastPoint := state.firstPoint
  firstEdge := step.straight.middleLast
  lastEdge := step.cross
  first_ne := step.straight.middle_ne_last
  last_ne := by
    have hfixed : 0 < fixed := by
      rw [← state.first_length]
      exact dist_pos.mpr state.first_ne
    apply dist_pos.mp
    exact hfixed.trans step.cross_gt_fixed
  first_length := step.remaining_length
  endpoint_length := by
    rw [dist_comm]
    exact state.endpoint_length
  long_gt_fixed := step.cross_gt_fixed

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem Step.toState_value_le
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    step.toState.value ≤ state.value := by
  have hcrossTriangle :
      dist step.middle state.firstPoint ≤
        dist step.middle state.vertex + dist state.vertex state.firstPoint :=
    dist_triangle step.middle state.vertex state.firstPoint
  have hmiddleVertex :
      dist step.middle state.vertex =
        dist state.vertex state.lastPoint - fixed := by
    rw [dist_comm step.middle state.vertex,
      step.straight.distance_add, step.remaining_length]
    ring
  dsimp only [value, Step.toState]
  rw [step.remaining_length]
  linarith [hcrossTriangle, hmiddleVertex, state.first_length]

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_step
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (state : CatCradleActualState (I := I) (M := M) fixed actual) :
    Nonempty state.Step := by
  let long := dist state.vertex state.lastPoint
  let time := 1 - fixed / long
  have hlong : 0 < long := by
    exact lt_trans hfixed state.long_gt_fixed
  have htimePos : 0 < time := by
    dsimp only [time]
    rw [sub_pos, div_lt_one hlong]
    exact state.long_gt_fixed
  have htimeLt : time < 1 := by
    dsimp only [time]
    exact sub_lt_self 1 (div_pos hfixed hlong)
  obtain ⟨middle, straight, _, _, hremaining, hfirstDirection, _⟩ :=
    state.lastEdge.exists_straightSplit state.last_ne htimePos htimeLt
  have hremainingFixed : dist middle state.lastPoint = fixed := by
    rw [hremaining]
    dsimp only [time, long]
    rw [show 1 - (1 - fixed / dist state.vertex state.lastPoint) =
      fixed / dist state.vertex state.lastPoint by ring]
    exact div_mul_cancel₀ fixed hlong.ne'
  obtain ⟨cross⟩ :=
    exists_coherentMinimizingGeodesicEdge
      (I := I) middle state.firstPoint
  have hendpointTriangle :
      actual ≤ fixed + dist middle state.firstPoint := by
    calc
      actual = dist state.lastPoint state.firstPoint := by
        rw [dist_comm, state.endpoint_length]
      _ ≤ dist state.lastPoint middle + dist middle state.firstPoint :=
        dist_triangle state.lastPoint middle state.firstPoint
      _ = fixed + dist middle state.firstPoint := by
        rw [dist_comm state.lastPoint middle, hremainingFixed]
  have hcross : fixed < dist middle state.firstPoint := by
    linarith
  exact ⟨{
    middle := middle
    straight := straight
    cross := cross
    remaining_length := hremainingFixed
    cross_gt_fixed := hcross
    first_direction := hfirstDirection }⟩

noncomputable def nextStep
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (state : CatCradleActualState (I := I) (M := M) fixed actual) :
    state.Step :=
  Classical.choice (state.exists_step hfixed hactual)

noncomputable def next
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (state : CatCradleActualState (I := I) (M := M) fixed actual) :
    CatCradleActualState (I := I) (M := M) fixed actual :=
  (state.nextStep hfixed hactual).toState

noncomputable def actualAngle
    {fixed actual : ℝ}
    (state : CatCradleActualState (I := I) (M := M) fixed actual) : ℝ :=
  InnerProductGeometry.angle
    state.firstEdge.unitForward state.lastEdge.unitForward

noncomputable def Step.transitionTriangle
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    OrientedCoherentMinimizingGeodesicTriangle
      (I := I) state.vertex step.middle state.firstPoint where
  firstSecond := step.straight.firstMiddle
  secondThird := step.cross
  thirdFirst := state.firstEdge.reverse

noncomputable abbrev Step.Comparison
    {fixed actual curvature : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :=
  BidirectionalIntrinsicSphericalTriangle curvature
    (dist state.vertex step.middle)
    (dist state.vertex state.firstPoint)
    (dist step.middle state.firstPoint)
    step.straight.firstMiddle.unitForward state.firstEdge.unitForward
    step.straight.firstMiddle.reverse.unitForward step.cross.unitForward

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem Step.transition_actualAngle
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    InnerProductGeometry.angle step.straight.firstMiddle.unitForward
        state.firstEdge.unitForward = state.actualAngle := by
  rw [step.first_direction]
  exact InnerProductGeometry.angle_comm _ _

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem Step.adjacentAngle_add_next_actualAngle
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    InnerProductGeometry.angle step.straight.firstMiddle.reverse.unitForward
          step.cross.unitForward +
        step.toState.actualAngle = Real.pi := by
  exact InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi
    step.cross.unitForward step.straight.angle_eq_pi

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem actual_le_value
    {fixed actual : ℝ}
    (state : CatCradleActualState (I := I) (M := M) fixed actual) :
    actual ≤ state.value := by
  have htriangle :=
    dist_triangle state.firstPoint state.vertex state.lastPoint
  rw [state.endpoint_length] at htriangle
  simpa only [value, dist_comm state.firstPoint state.vertex] using htriangle

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem Step.firstDistance_eq_value_sub_two_fixed
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    dist state.vertex step.middle = state.value - 2 * fixed := by
  have hvalue :
      state.value = fixed + dist state.vertex state.lastPoint := by
    dsimp only [value]
    rw [state.first_length]
  linarith [step.straight.distance_add, step.remaining_length]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem Step.crossDistance_eq_next_value_sub_fixed
    {fixed actual : ℝ}
    {state : CatCradleActualState (I := I) (M := M) fixed actual}
    (step : state.Step) :
    dist step.middle state.firstPoint = step.toState.value - fixed := by
  dsimp only [value, Step.toState]
  rw [step.remaining_length]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem next_value_le
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (state : CatCradleActualState (I := I) (M := M) fixed actual) :
    (state.next hfixed hactual).value ≤ state.value :=
  (state.nextStep hfixed hactual).toState_value_le

noncomputable def sequence
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (initial : CatCradleActualState (I := I) (M := M) fixed actual) :
    ℕ → CatCradleActualState (I := I) (M := M) fixed actual
  | 0 => initial
  | index + 1 => (sequence hfixed hactual initial index).next hfixed hactual

omit [CompleteSpace E] [Nonempty M] in
@[simp] theorem sequence_zero
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (initial : CatCradleActualState (I := I) (M := M) fixed actual) :
    sequence hfixed hactual initial 0 = initial := rfl

omit [CompleteSpace E] [Nonempty M] in
@[simp] theorem sequence_succ
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (initial : CatCradleActualState (I := I) (M := M) fixed actual)
    (index : ℕ) :
    sequence hfixed hactual initial (index + 1) =
      (sequence hfixed hactual initial index).next hfixed hactual := rfl

omit [CompleteSpace E] [Nonempty M] in
theorem sequence_value_antitone
    {fixed actual : ℝ}
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (initial : CatCradleActualState (I := I) (M := M) fixed actual) :
    Antitone (fun index => (sequence hfixed hactual initial index).value) := by
  apply antitone_nat_of_succ_le
  intro index
  rw [sequence_succ]
  exact next_value_le hfixed hactual _

end CatCradleActualState

namespace ShortArmCatCradleSetup

omit [CompleteSpace E] [Nonempty M] in
theorem transition_perimeter_lt_shrink
    {curvature perimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample)
    (hshort :
      dist counterexample.vertex counterexample.firstPoint <
        dist counterexample.vertex counterexample.lastPoint / 5)
    (index : ℕ) :
    let hfixed : 0 < setup.fixed := by
      rw [setup.fixed_eq]
      exact mul_pos (by norm_num) counterexample.last_positive
    let state := CatCradleActualState.sequence hfixed
      setup.two_fixed_lt_actual setup.initial index
    let step := state.nextStep hfixed setup.two_fixed_lt_actual
    dist state.vertex step.middle +
          dist state.vertex state.firstPoint +
        dist step.middle state.firstPoint <
      (4 / 5 : ℝ) * perimeter := by
  let hfixed : 0 < setup.fixed := by
    rw [setup.fixed_eq]
    exact mul_pos (by norm_num) counterexample.last_positive
  let state := CatCradleActualState.sequence hfixed
    setup.two_fixed_lt_actual setup.initial index
  let step := state.nextStep hfixed setup.two_fixed_lt_actual
  change dist state.vertex step.middle +
        dist state.vertex state.firstPoint +
      dist step.middle state.firstPoint <
    (4 / 5 : ℝ) * perimeter
  have hvaluesAntitone :=
    CatCradleActualState.sequence_value_antitone hfixed
      setup.two_fixed_lt_actual setup.initial
  have hstateValue : state.value ≤ setup.initial.value := by
    exact hvaluesAntitone (Nat.zero_le index)
  have hinitialValue := setup.initial_value_le_arm_sum
  have hstepValue : step.toState.value ≤ state.value :=
    step.toState_value_le
  have hfirstDistance :
      dist state.vertex step.middle = state.value - 2 * setup.fixed :=
    step.firstDistance_eq_value_sub_two_fixed
  have hfirstRadius :
      dist state.vertex state.firstPoint = setup.fixed :=
    state.first_length
  have hcrossDistance :
      dist step.middle state.firstPoint = step.toState.value - setup.fixed :=
    step.crossDistance_eq_next_value_sub_fixed
  have hoppositeLower :
      dist counterexample.vertex counterexample.lastPoint -
          dist counterexample.vertex counterexample.firstPoint ≤
        dist counterexample.firstPoint counterexample.lastPoint := by
    have htriangle := dist_triangle counterexample.vertex
      counterexample.firstPoint counterexample.lastPoint
    linarith
  rw [hfirstDistance, hfirstRadius, hcrossDistance]
  have hperimeter := counterexample.perimeter_eq
  have hfixedEq := setup.fixed_eq
  linarith

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem initial_transition_perimeter_lt_shrink
    {curvature perimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample)
    (hshort :
      dist counterexample.vertex counterexample.firstPoint <
        dist counterexample.vertex counterexample.lastPoint / 5) :
    dist counterexample.vertex setup.middle +
          dist counterexample.vertex counterexample.firstPoint +
        dist setup.middle counterexample.firstPoint <
      (4 / 5 : ℝ) * perimeter := by
  have hcross :=
    dist_triangle setup.middle counterexample.vertex counterexample.firstPoint
  have hfirstDistance :
      dist counterexample.vertex setup.middle =
        dist counterexample.vertex counterexample.lastPoint - setup.fixed := by
    rw [setup.straight.distance_add, setup.remaining_length]
    ring
  have hoppositeLower :
      dist counterexample.vertex counterexample.lastPoint -
          dist counterexample.vertex counterexample.firstPoint ≤
        dist counterexample.firstPoint counterexample.lastPoint := by
    have htriangle := dist_triangle counterexample.vertex
      counterexample.firstPoint counterexample.lastPoint
    linarith
  have hperimeter := counterexample.perimeter_eq
  have hfixedEq := setup.fixed_eq
  rw [dist_comm setup.middle counterexample.vertex] at hcross
  linarith

end ShortArmCatCradleSetup

structure CatCradleComparisonSequence
    (curvature fixed actual : ℝ)
    (hfixed : 0 < fixed) (hactual : 2 * fixed < actual)
    (initial : CatCradleActualState (I := I) (M := M) fixed actual) where
  comparisons : ∀ index,
    let state :=
      CatCradleActualState.sequence hfixed hactual initial index
    (state.nextStep hfixed hactual).Comparison (curvature := curvature)

namespace CatCradleComparisonSequence

noncomputable def state
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (_sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    (index : ℕ) :
    CatCradleActualState (I := I) (M := M) fixed actual :=
  CatCradleActualState.sequence hfixed hactual initial index

noncomputable def step
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    (index : ℕ) :
    (sequence.state index).Step :=
  (sequence.state index).nextStep hfixed hactual

noncomputable def comparison
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    (index : ℕ) :
    (sequence.step index).Comparison (curvature := curvature) :=
  sequence.comparisons index

noncomputable def values
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    ℕ → ℝ :=
  fun index => (sequence.state index).value

noncomputable def transitionAngles
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    ℕ → ℝ :=
  fun index => InnerProductGeometry.angle
    (sequence.step index).straight.firstMiddle.unitForward
    (sequence.comparison index).atFirst.modelLastDirection

noncomputable def modelAngles
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    ℕ → ℝ
  | 0 => initial.actualAngle
  | index + 1 => Real.pi -
      InnerProductGeometry.angle
        (sequence.step index).straight.firstMiddle.reverse.unitForward
        (sequence.comparison index).atSecond.modelLastDirection

omit [CompleteSpace E] [Nonempty M] in
@[simp] theorem state_zero
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    sequence.state 0 = initial := rfl

omit [CompleteSpace E] [Nonempty M] in
@[simp] theorem state_succ
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    (index : ℕ) :
    sequence.state (index + 1) = (sequence.step index).toState := rfl

omit [CompleteSpace E] [Nonempty M] in
theorem actualAngle_le_modelAngle
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    ∀ index, (sequence.state index).actualAngle ≤
      sequence.modelAngles index
  | 0 => le_rfl
  | index + 1 => by
      have hincluded :=
        (sequence.comparison index).atSecond.included_angle_le
      have hsupplement :=
        (sequence.step index).adjacentAngle_add_next_actualAngle
      rw [state_succ]
      dsimp only [modelAngles]
      linarith

omit [CompleteSpace E] [Nonempty M] in
theorem transitionAngle_le_modelAngle
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    (index : ℕ) :
    sequence.transitionAngles index ≤ sequence.modelAngles index := by
  calc
    sequence.transitionAngles index ≤
        InnerProductGeometry.angle
          (sequence.step index).straight.firstMiddle.unitForward
          (sequence.state index).firstEdge.unitForward :=
      (sequence.comparison index).atFirst.included_angle_le
    _ = (sequence.state index).actualAngle :=
      (sequence.step index).transition_actualAngle
    _ ≤ sequence.modelAngles index :=
      sequence.actualAngle_le_modelAngle index

omit [CompleteSpace E] [Nonempty M] in
theorem modelAngle_nonnegative
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    ∀ index, 0 ≤ sequence.modelAngles index
  | 0 => InnerProductGeometry.angle_nonneg _ _
  | index + 1 => by
      dsimp only [modelAngles]
      linarith [InnerProductGeometry.angle_le_pi
        (sequence.step index).straight.firstMiddle.reverse.unitForward
        (sequence.comparison index).atSecond.modelLastDirection]

omit [CompleteSpace E] [Nonempty M] in
theorem modelAngle_le_pi
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) :
    ∀ index, sequence.modelAngles index ≤ Real.pi
  | 0 => InnerProductGeometry.angle_le_pi _ _
  | index + 1 => by
      dsimp only [modelAngles]
      linarith [InnerProductGeometry.angle_nonneg
        (sequence.step index).straight.firstMiddle.reverse.unitForward
        (sequence.comparison index).atSecond.modelLastDirection]

end CatCradleComparisonSequence

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def IntrinsicSphericalComparisonTriangle.toScalarIntrinsic
    {curvature : ℝ} {first second third : M}
    (comparison : IntrinsicSphericalComparisonTriangle
      (I := I) curvature first second third) :
    ScalarIntrinsicSphericalHinge curvature
      (dist first second) (dist first third) (dist second third)
      comparison.firstDirection comparison.thirdDirection where
  curvature_positive := comparison.curvature_positive
  modelLastDirection := comparison.modelThirdDirection
  first_unit := comparison.first_unit
  modelLast_unit := comparison.modelThird_unit
  opposite_exact := comparison.opposite_exact
  last_unit := comparison.third_unit
  included_angle_le := comparison.included_angle_le

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_bidirectionalIntrinsicSphericalTriangle_of_distance_le
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {first second third : M}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    (hfirstSecondBound :
      dist first second < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound :
      dist first third < Real.pi / Real.sqrt curvature)
    (hsecondThirdBound :
      dist second third < Real.pi / Real.sqrt curvature)
    (hperimeter :
      dist first second + dist first third + dist second third ≤
        2 * (Real.pi / Real.sqrt curvature))
    (hfirstWeak :
      dist second third ≤
        modelHingeDistance curvature
          (dist first second) (dist first third)
          triangle.firstSecond.unitForward
          triangle.thirdFirst.reverse.unitForward)
    (hsecondWeak :
      dist first third ≤
        modelHingeDistance curvature
          (dist second first) (dist second third)
          triangle.firstSecond.reverse.unitForward
          triangle.secondThird.unitForward) :
    Nonempty (BidirectionalIntrinsicSphericalTriangle curvature
      (dist first second) (dist first third) (dist second third)
      triangle.firstSecond.unitForward triangle.thirdFirst.reverse.unitForward
      triangle.firstSecond.reverse.unitForward triangle.secondThird.unitForward) := by
  obtain ⟨atFirst, hfirstDirection, hfirstThirdDirection⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature
      triangle.firstSecond.unitForward triangle.thirdFirst.reverse.unitForward
      (triangle.firstSecond.unitForward_norm hfirstSecond)
      (triangle.thirdFirst.reverse.unitForward_norm hfirstThird)
      (triangle.firstSecond.unitForward_endpoint hfirstSecond)
      (triangle.thirdFirst.reverse.unitForward_endpoint hfirstThird)
      (dist_pos.mpr hfirstSecond) (dist_pos.mpr hfirstThird)
      hfirstSecondBound hfirstThirdBound hperimeter hfirstWeak
  have hsecondPerimeter :
      dist second first + dist second third + dist first third ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    simpa only [dist_comm first second, add_comm, add_left_comm, add_assoc]
      using hperimeter
  obtain ⟨atSecond, hsecondDirection, hsecondThirdDirection⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature
      triangle.firstSecond.reverse.unitForward triangle.secondThird.unitForward
      (triangle.firstSecond.reverse.unitForward_norm hfirstSecond.symm)
      (triangle.secondThird.unitForward_norm hsecondThird)
      (triangle.firstSecond.reverse.unitForward_endpoint hfirstSecond.symm)
      (triangle.secondThird.unitForward_endpoint hsecondThird)
      (dist_pos.mpr hfirstSecond.symm) (dist_pos.mpr hsecondThird)
      (by simpa only [dist_comm] using hfirstSecondBound)
      hsecondThirdBound hsecondPerimeter hsecondWeak
  refine ⟨{
    atFirst := ?_
    atSecond := ?_ }⟩
  · simpa only [hfirstDirection, hfirstThirdDirection] using
      atFirst.toScalarIntrinsic
  · simpa only [hsecondDirection, hsecondThirdDirection,
      dist_comm first second, dist_comm first third] using
      atSecond.toScalarIntrinsic

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_catCradleComparisonSequence_of_weak
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature fixed actual : ℝ}
    (hcurvature : 0 < curvature)
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (hvalueBound :
      initial.value < Real.pi / Real.sqrt curvature)
    (hfirstWeak : ∀ index,
      let state :=
        CatCradleActualState.sequence hfixed hactual initial index
      let step := state.nextStep hfixed hactual
      dist step.middle state.firstPoint ≤
        modelHingeDistance curvature
          (dist state.vertex step.middle)
          (dist state.vertex state.firstPoint)
          step.straight.firstMiddle.unitForward
          state.firstEdge.unitForward)
    (hsecondWeak : ∀ index,
      let state :=
        CatCradleActualState.sequence hfixed hactual initial index
      let step := state.nextStep hfixed hactual
      dist state.vertex state.firstPoint ≤
        modelHingeDistance curvature
          (dist step.middle state.vertex)
          (dist step.middle state.firstPoint)
          step.straight.firstMiddle.reverse.unitForward
          step.cross.unitForward) :
    Nonempty (CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial) := by
  let states :=
    CatCradleActualState.sequence hfixed hactual initial
  have hvaluesAntitone :
      Antitone (fun index => (states index).value) :=
    CatCradleActualState.sequence_value_antitone hfixed hactual initial
  refine ⟨{
    comparisons := fun index => Classical.choice ?_ }⟩
  let state := states index
  let step := state.nextStep hfixed hactual
  let triangle := step.transitionTriangle
  have hstateValue : state.value ≤ initial.value :=
    hvaluesAntitone (Nat.zero_le index)
  have hfirstSecond : state.vertex ≠ step.middle :=
    step.straight.first_ne_middle
  have hfirstThird : state.vertex ≠ state.firstPoint :=
    state.first_ne
  have hsecondThird : step.middle ≠ state.firstPoint := by
    apply dist_pos.mp
    exact hfixed.trans step.cross_gt_fixed
  have hfirstDistance :
      dist state.vertex step.middle = state.value - 2 * fixed :=
    step.firstDistance_eq_value_sub_two_fixed
  have hcrossDistance :
      dist step.middle state.firstPoint = step.toState.value - fixed :=
    step.crossDistance_eq_next_value_sub_fixed
  have hfirstRadiusBound :
      dist state.vertex step.middle <
        Real.pi / Real.sqrt curvature := by
    rw [hfirstDistance]
    linarith
  have hthirdRadiusBound :
      dist state.vertex state.firstPoint <
        Real.pi / Real.sqrt curvature := by
    rw [state.first_length]
    have hactualLe := initial.actual_le_value
    linarith
  have hsecondThirdBound :
      dist step.middle state.firstPoint <
        Real.pi / Real.sqrt curvature := by
    rw [hcrossDistance]
    have hnextValue := step.toState_value_le
    linarith
  have hperimeter :
      dist state.vertex step.middle +
          dist state.vertex state.firstPoint +
            dist step.middle state.firstPoint ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hnextValue := step.toState_value_le
    rw [hfirstDistance, state.first_length, hcrossDistance]
    linarith
  have hfirstWeakIndex := hfirstWeak index
  have hsecondWeakIndex := hsecondWeak index
  have hthirdDirection :
      state.firstEdge.reverse.reverse.unitForward =
        state.firstEdge.unitForward := rfl
  simpa only [states, state, step, triangle,
    CatCradleActualState.Step.transitionTriangle, hthirdDirection] using
    exists_bidirectionalIntrinsicSphericalTriangle_of_distance_le
      (I := I) hdim hcurvature triangle
      hfirstSecond hfirstThird hsecondThird
      hfirstRadiusBound hthirdRadiusBound hsecondThirdBound
      hperimeter hfirstWeakIndex hsecondWeakIndex

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem ShortArmCatCradleSetup.exists_comparisonSequence_of_no_smaller
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample)
    (hshort :
      dist counterexample.vertex counterexample.firstPoint <
        dist counterexample.vertex counterexample.lastPoint / 5)
    (harmBound :
      dist counterexample.vertex counterexample.lastPoint +
          dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature)
    (hnoSmaller : ∀ smaller : ℝ,
      smaller < (4 / 5 : ℝ) * perimeter →
        smaller ∉ positiveHingeCounterexamplePerimeters
          (I := I) (M := M) curvature) :
    Nonempty (CatCradleComparisonSequence
      (I := I) curvature setup.fixed
      (dist counterexample.firstPoint counterexample.lastPoint)
      setup.fixed_positive setup.two_fixed_lt_actual setup.initial) := by
  have hvalueBound :
      setup.initial.value < Real.pi / Real.sqrt curvature :=
    setup.initial_value_le_arm_sum.trans_lt harmBound
  apply exists_catCradleComparisonSequence_of_weak
    (I := I) hdim hcurvature hvalueBound
  · intro index
    let state := CatCradleActualState.sequence setup.fixed_positive
      setup.two_fixed_lt_actual setup.initial index
    let step := state.nextStep setup.fixed_positive setup.two_fixed_lt_actual
    change dist step.middle state.firstPoint ≤
      modelHingeDistance curvature
        (dist state.vertex step.middle)
        (dist state.vertex state.firstPoint)
        step.straight.firstMiddle.unitForward
        state.firstEdge.unitForward
    let transitionPerimeter :=
      dist state.vertex step.middle +
          dist state.vertex state.firstPoint +
        dist step.middle state.firstPoint
    have htransitionLt :
        transitionPerimeter < (4 / 5 : ℝ) * perimeter := by
      exact setup.transition_perimeter_lt_shrink hshort index
    have hnot := hnoSmaller transitionPerimeter htransitionLt
    apply weakHingeDistance_of_not_counterexample
      (I := I) state.vertex step.middle state.firstPoint
      step.straight.firstMiddle.unitForward state.firstEdge.unitForward
      (step.straight.firstMiddle.unitForward_norm
        step.straight.first_ne_middle)
      (state.firstEdge.unitForward_norm state.first_ne)
      (step.straight.firstMiddle.unitForward_endpoint
        step.straight.first_ne_middle)
      (state.firstEdge.unitForward_endpoint state.first_ne)
      (dist_pos.mpr step.straight.first_ne_middle)
      (dist_pos.mpr state.first_ne)
      (by rfl) hnot
  · intro index
    let state := CatCradleActualState.sequence setup.fixed_positive
      setup.two_fixed_lt_actual setup.initial index
    let step := state.nextStep setup.fixed_positive setup.two_fixed_lt_actual
    change dist state.vertex state.firstPoint ≤
      modelHingeDistance curvature
        (dist step.middle state.vertex)
        (dist step.middle state.firstPoint)
        step.straight.firstMiddle.reverse.unitForward
        step.cross.unitForward
    let transitionPerimeter :=
      dist state.vertex step.middle +
          dist state.vertex state.firstPoint +
        dist step.middle state.firstPoint
    have htransitionLt :
        transitionPerimeter < (4 / 5 : ℝ) * perimeter := by
      exact setup.transition_perimeter_lt_shrink hshort index
    have hnot := hnoSmaller transitionPerimeter htransitionLt
    apply weakHingeDistance_of_not_counterexample
      (I := I) step.middle state.vertex state.firstPoint
      step.straight.firstMiddle.reverse.unitForward step.cross.unitForward
      (step.straight.firstMiddle.reverse.unitForward_norm
        step.straight.first_ne_middle.symm)
      (step.cross.unitForward_norm
        (dist_pos.mp (setup.fixed_positive.trans step.cross_gt_fixed)))
      (step.straight.firstMiddle.reverse.unitForward_endpoint
        step.straight.first_ne_middle.symm)
      (step.cross.unitForward_endpoint
        (dist_pos.mp (setup.fixed_positive.trans step.cross_gt_fixed)))
      (dist_pos.mpr step.straight.first_ne_middle.symm)
      (setup.fixed_positive.trans step.cross_gt_fixed)
      (by
        dsimp only [transitionPerimeter]
        rw [dist_comm step.middle state.vertex,
          dist_comm state.vertex state.firstPoint]
        ring)
      hnot

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem ShortArmCatCradleSetup.exists_initialTransitionComparison_of_no_smaller
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter}
    (setup : ShortArmCatCradleSetup (I := I) counterexample)
    (hshort :
      dist counterexample.vertex counterexample.firstPoint <
        dist counterexample.vertex counterexample.lastPoint / 5)
    (harmBound :
      dist counterexample.vertex counterexample.lastPoint +
          dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature)
    (hnoSmaller : ∀ smaller : ℝ,
      smaller < (4 / 5 : ℝ) * perimeter →
        smaller ∉ positiveHingeCounterexamplePerimeters
          (I := I) (M := M) curvature) :
    Nonempty (BidirectionalIntrinsicSphericalTriangle curvature
      (dist counterexample.vertex setup.middle)
      (dist counterexample.vertex counterexample.firstPoint)
      (dist setup.middle counterexample.firstPoint)
      setup.straight.firstMiddle.unitForward setup.shortEdge.unitForward
      setup.straight.firstMiddle.reverse.unitForward setup.cross.unitForward) := by
  let transitionPerimeter :=
    dist counterexample.vertex setup.middle +
        dist counterexample.vertex counterexample.firstPoint +
      dist setup.middle counterexample.firstPoint
  have htransitionLt :
      transitionPerimeter < (4 / 5 : ℝ) * perimeter :=
    setup.initial_transition_perimeter_lt_shrink hshort
  have hnot := hnoSmaller transitionPerimeter htransitionLt
  have hfirstWeak :
      dist setup.middle counterexample.firstPoint ≤
        modelHingeDistance curvature
          (dist counterexample.vertex setup.middle)
          (dist counterexample.vertex counterexample.firstPoint)
          setup.straight.firstMiddle.unitForward
          setup.shortEdge.unitForward := by
    apply weakHingeDistance_of_not_counterexample
      (I := I) counterexample.vertex setup.middle counterexample.firstPoint
      setup.straight.firstMiddle.unitForward setup.shortEdge.unitForward
      (setup.straight.firstMiddle.unitForward_norm
        setup.straight.first_ne_middle)
      (setup.shortEdge.unitForward_norm
        (dist_pos.mp counterexample.first_positive))
      (setup.straight.firstMiddle.unitForward_endpoint
        setup.straight.first_ne_middle)
      (setup.shortEdge.unitForward_endpoint
        (dist_pos.mp counterexample.first_positive))
      (dist_pos.mpr setup.straight.first_ne_middle)
      counterexample.first_positive (by rfl) hnot
  have hsecondWeak :
      dist counterexample.vertex counterexample.firstPoint ≤
        modelHingeDistance curvature
          (dist setup.middle counterexample.vertex)
          (dist setup.middle counterexample.firstPoint)
          setup.straight.firstMiddle.reverse.unitForward
          setup.cross.unitForward := by
    apply weakHingeDistance_of_not_counterexample
      (I := I) setup.middle counterexample.vertex counterexample.firstPoint
      setup.straight.firstMiddle.reverse.unitForward setup.cross.unitForward
      (setup.straight.firstMiddle.reverse.unitForward_norm
        setup.straight.first_ne_middle.symm)
      (setup.cross.unitForward_norm
        (dist_pos.mp (setup.fixed_positive.trans setup.cross_gt_fixed)))
      (setup.straight.firstMiddle.reverse.unitForward_endpoint
        setup.straight.first_ne_middle.symm)
      (setup.cross.unitForward_endpoint
        (dist_pos.mp (setup.fixed_positive.trans setup.cross_gt_fixed)))
      (dist_pos.mpr setup.straight.first_ne_middle.symm)
      (setup.fixed_positive.trans setup.cross_gt_fixed)
      (by
        dsimp only [transitionPerimeter]
        rw [dist_comm setup.middle counterexample.vertex,
          dist_comm counterexample.vertex counterexample.firstPoint]
        ring)
      hnot
  have hfirstDistance :
      dist counterexample.vertex setup.middle =
        dist counterexample.vertex counterexample.lastPoint - setup.fixed := by
    rw [setup.straight.distance_add, setup.remaining_length]
    ring
  have hfirstBound :
      dist counterexample.vertex setup.middle <
        Real.pi / Real.sqrt curvature := by
    rw [hfirstDistance]
    linarith [setup.fixed_positive, counterexample.first_positive]
  have hshortBound :
      dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    linarith [counterexample.last_positive]
  have hcrossTriangle :=
    dist_triangle setup.middle counterexample.vertex counterexample.firstPoint
  have hcrossBound :
      dist setup.middle counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    rw [dist_comm setup.middle counterexample.vertex, hfirstDistance]
      at hcrossTriangle
    linarith [setup.fixed_positive]
  have hperimeter :
      dist counterexample.vertex setup.middle +
          dist counterexample.vertex counterexample.firstPoint +
            dist setup.middle counterexample.firstPoint ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    rw [dist_comm setup.middle counterexample.vertex, hfirstDistance]
      at hcrossTriangle
    linarith [setup.fixed_positive]
  let triangle := setup.transitionTriangle
  have hthirdDirection :
      setup.shortEdge.reverse.reverse.unitForward =
        setup.shortEdge.unitForward := rfl
  simpa only [triangle, ShortArmCatCradleSetup.transitionTriangle,
    hthirdDirection] using
    exists_bidirectionalIntrinsicSphericalTriangle_of_distance_le
      (I := I) hdim hcurvature triangle
      setup.straight.first_ne_middle
      (dist_pos.mp counterexample.first_positive)
      (dist_pos.mp (setup.fixed_positive.trans setup.cross_gt_fixed))
      hfirstBound hshortBound hcrossBound hperimeter hfirstWeak hsecondWeak

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem BidirectionalIntrinsicSphericalTriangle.next_chord_le
    {Vfirst Vsecond V : Type*}
    [NormedAddCommGroup Vfirst] [InnerProductSpace ℝ Vfirst]
    [NormedAddCommGroup Vsecond] [InnerProductSpace ℝ Vsecond]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature a b c d currentAngle : ℝ}
    {firstToSecond firstToThird : Vfirst}
    {secondToFirst secondToThird : Vsecond}
    (triangle : BidirectionalIntrinsicSphericalTriangle curvature
      a c d firstToSecond firstToThird secondToFirst secondToThird)
    (first orthogonal : V)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (holdBound : a + b < Real.pi / Real.sqrt curvature)
    (hcBound : c < Real.pi / Real.sqrt curvature)
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0)
    (hcurrent : currentAngle ∈ Icc (0 : ℝ) Real.pi)
    (htransition :
      InnerProductGeometry.angle firstToSecond
          triangle.atFirst.modelLastDirection ≤ currentAngle) :
    modelHingeDistance curvature b d first
        (rotateOrthonormalDirection first orthogonal
          (Real.pi - InnerProductGeometry.angle secondToFirst
            triangle.atSecond.modelLastDirection)) ≤
      modelHingeDistance curvature (a + b) c first
        (rotateOrthonormalDirection first orthogonal currentAngle) := by
  have hextension :=
    modelHingeDistance_rotate_extension_eq
      triangle.atFirst.curvature_positive ha hb holdBound
      triangle.atSecond.first_unit triangle.atSecond.modelLast_unit
      triangle.atFirst.first_unit triangle.atFirst.modelLast_unit
      triangle.atSecond.opposite_exact triangle.atFirst.opposite_exact
      hfirst horthogonal hinner
  have htransitionMem :
      InnerProductGeometry.angle firstToSecond
          triangle.atFirst.modelLastDirection ∈ Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  have hmono :=
    modelHingeDistance_rotateOrthonormalDirection_strictMonoOn
      triangle.atFirst.curvature_positive (add_pos ha hb) hc
      holdBound hcBound hfirst horthogonal hinner
  calc
    modelHingeDistance curvature b d first
        (rotateOrthonormalDirection first orthogonal
          (Real.pi - InnerProductGeometry.angle secondToFirst
            triangle.atSecond.modelLastDirection)) =
      modelHingeDistance curvature (a + b) c first
        (rotateOrthonormalDirection first orthogonal
          (InnerProductGeometry.angle firstToSecond
            triangle.atFirst.modelLastDirection)) := hextension
    _ ≤ modelHingeDistance curvature (a + b) c first
        (rotateOrthonormalDirection first orthogonal currentAngle) :=
      hmono.monotoneOn htransitionMem hcurrent htransition

namespace CatCradleComparisonSequence

omit [CompleteSpace E] [Nonempty M] in
theorem modelChord_antitone
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first orthogonal : V)
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0)
    (hvalueBound :
      sequence.values 0 < Real.pi / Real.sqrt curvature) :
    Antitone (fun index =>
      modelHingeDistance curvature fixed
        (sequence.values index - fixed) first
        (rotateOrthonormalDirection first orthogonal
          (sequence.modelAngles index))) := by
  have hvaluesAntitone : Antitone sequence.values := by
    change Antitone (fun index =>
      (CatCradleActualState.sequence hfixed hactual initial index).value)
    exact CatCradleActualState.sequence_value_antitone
      hfixed hactual initial
  apply antitone_nat_of_succ_le
  intro index
  let current := sequence.state index
  let currentStep := sequence.step index
  let currentComparison := sequence.comparison index
  have hcurrentValue :
      sequence.values index ≤ sequence.values 0 :=
    hvaluesAntitone (Nat.zero_le index)
  have hfirstDistance :
      dist current.vertex currentStep.middle =
        sequence.values index - 2 * fixed := by
    exact currentStep.firstDistance_eq_value_sub_two_fixed
  have hcrossDistance :
      dist currentStep.middle current.firstPoint =
        sequence.values (index + 1) - fixed := by
    change dist currentStep.middle current.firstPoint =
      (sequence.state (index + 1)).value - fixed
    rw [state_succ]
    exact currentStep.crossDistance_eq_next_value_sub_fixed
  have hcurrentFirst :
      dist current.vertex current.firstPoint = fixed :=
    current.first_length
  have hab :
      dist current.vertex currentStep.middle + fixed =
        sequence.values index - fixed := by
    rw [hfirstDistance]
    ring
  have ha : 0 < dist current.vertex currentStep.middle :=
    dist_pos.mpr currentStep.straight.first_ne_middle
  have hc : 0 < dist current.vertex current.firstPoint := by
    rw [hcurrentFirst]
    exact hfixed
  have habBound :
      dist current.vertex currentStep.middle + fixed <
        Real.pi / Real.sqrt curvature := by
    rw [hab]
    linarith
  have hcBound :
      dist current.vertex current.firstPoint <
        Real.pi / Real.sqrt curvature := by
    rw [hcurrentFirst]
    have hactualLe := initial.actual_le_value
    linarith
  have htransition :
      InnerProductGeometry.angle
          currentStep.straight.firstMiddle.unitForward
          currentComparison.atFirst.modelLastDirection ≤
        sequence.modelAngles index := by
    exact sequence.transitionAngle_le_modelAngle index
  have hstep := currentComparison.next_chord_le first orthogonal
    ha hfixed hc habBound hcBound hfirst horthogonal hinner
    ⟨sequence.modelAngle_nonnegative index,
      sequence.modelAngle_le_pi index⟩ htransition
  calc
    modelHingeDistance curvature fixed
        (sequence.values (index + 1) - fixed) first
        (rotateOrthonormalDirection first orthogonal
          (sequence.modelAngles (index + 1))) =
      modelHingeDistance curvature fixed
        (dist currentStep.middle current.firstPoint) first
        (rotateOrthonormalDirection first orthogonal
          (Real.pi - InnerProductGeometry.angle
            currentStep.straight.firstMiddle.reverse.unitForward
            currentComparison.atSecond.modelLastDirection)) := by
          conv_lhs =>
            rw [← hcrossDistance]
          rfl
    _ ≤ modelHingeDistance curvature
        (dist current.vertex currentStep.middle + fixed)
        (dist current.vertex current.firstPoint) first
        (rotateOrthonormalDirection first orthogonal
          (sequence.modelAngles index)) := hstep
    _ = modelHingeDistance curvature fixed
        (sequence.values index - fixed) first
        (rotateOrthonormalDirection first orthogonal
          (sequence.modelAngles index)) := by
          rw [hab, hcurrentFirst]
          exact modelHingeDistance_radius_comm curvature
            (sequence.values index - fixed) fixed first
              (rotateOrthonormalDirection first orthogonal
                (sequence.modelAngles index))

noncomputable def toSphericalCatCradleCertificate
    {curvature fixed actual : ℝ}
    {hfixed : 0 < fixed} {hactual : 2 * fixed < actual}
    {initial : CatCradleActualState (I := I) (M := M) fixed actual}
    (sequence : CatCradleComparisonSequence
      (I := I) curvature fixed actual hfixed hactual initial)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first orthogonal : V)
    (hcurvature : 0 < curvature)
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0)
    (hvalueBound :
      sequence.values 0 < Real.pi / Real.sqrt curvature) :
    SphericalCatCradleCertificate (V := V) curvature actual where
  first := first
  orthogonal := orthogonal
  fixed := fixed
  margin := actual - 2 * fixed
  values := sequence.values
  transitionAngles := sequence.transitionAngles
  modelAngles := sequence.modelAngles
  curvature_positive := hcurvature
  first_unit := hfirst
  fixed_positive := hfixed
  margin_positive := sub_pos.mpr hactual
  values_antitone := by
    change Antitone (fun index =>
      (CatCradleActualState.sequence hfixed hactual initial index).value)
    exact CatCradleActualState.sequence_value_antitone
      hfixed hactual initial
  values_lower := by
    intro index
    have hactualLe := (sequence.state index).actual_le_value
    calc
      2 * fixed + (actual - 2 * fixed) = actual := by ring
      _ ≤ sequence.values index := hactualLe
  values_zero_lt_diameter := hvalueBound
  transition_angle_nonnegative := by
    intro index
    exact InnerProductGeometry.angle_nonneg _ _
  transition_angle_le_pi := by
    intro index
    exact InnerProductGeometry.angle_le_pi _ _
  model_angle_le_pi := sequence.modelAngle_le_pi
  transition_le_model := sequence.transitionAngle_le_modelAngle
  transition_denominator_positive := by
    intro index
    let current := sequence.state index
    let currentStep := sequence.step index
    have hvaluesAntitone : Antitone sequence.values := by
      change Antitone (fun currentIndex =>
        (CatCradleActualState.sequence
          hfixed hactual initial currentIndex).value)
      exact CatCradleActualState.sequence_value_antitone
        hfixed hactual initial
    have hcurrentValue :
        sequence.values index ≤ sequence.values 0 :=
      hvaluesAntitone (Nat.zero_le index)
    have hfirstDistance :
        dist current.vertex currentStep.middle =
          sequence.values index - 2 * fixed :=
      currentStep.firstDistance_eq_value_sub_two_fixed
    have htransitionPositive :
        0 < sequence.values index - 2 * fixed := by
      rw [← hfirstDistance]
      exact dist_pos.mpr currentStep.straight.first_ne_middle
    have htransitionBound :
        sequence.values index - 2 * fixed <
          Real.pi / Real.sqrt curvature := by
      linarith
    have hfixedBound :
        fixed < Real.pi / Real.sqrt curvature := by
      have hactualLe := initial.actual_le_value
      linarith
    have hroot : 0 < Real.sqrt curvature :=
      Real.sqrt_pos.2 hcurvature
    apply mul_pos
    · apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos hroot htransitionPositive
      · simpa only [mul_comm] using
          (lt_div_iff₀ hroot).mp htransitionBound
    · apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos hroot hfixed
      · simpa only [mul_comm] using
          (lt_div_iff₀ hroot).mp hfixedBound
  transition_cosine_law := by
    intro index
    let current := sequence.state index
    let currentStep := sequence.step index
    let currentComparison := sequence.comparison index
    have hfirstDistance :
        dist current.vertex currentStep.middle =
          sequence.values index - 2 * fixed :=
      currentStep.firstDistance_eq_value_sub_two_fixed
    have hcrossDistance :
        dist currentStep.middle current.firstPoint =
          sequence.values (index + 1) - fixed := by
      change dist currentStep.middle current.firstPoint =
        (sequence.state (index + 1)).value - fixed
      rw [state_succ]
      exact currentStep.crossDistance_eq_next_value_sub_fixed
    have hcurrentFirst :
        dist current.vertex current.firstPoint = fixed :=
      current.first_length
    have hcosFirstDistance := congrArg
      (fun radius => Real.cos (Real.sqrt curvature * radius))
      hfirstDistance
    have hsinFirstDistance := congrArg
      (fun radius => Real.sin (Real.sqrt curvature * radius))
      hfirstDistance
    have hcosCurrentFirst := congrArg
      (fun radius => Real.cos (Real.sqrt curvature * radius))
      hcurrentFirst
    have hsinCurrentFirst := congrArg
      (fun radius => Real.sin (Real.sqrt curvature * radius))
      hcurrentFirst
    have htransitionAngle :
        InnerProductGeometry.angle
            currentStep.straight.firstMiddle.unitForward
            currentComparison.atFirst.modelLastDirection =
          sequence.transitionAngles index := rfl
    have hcos := modelHingeDistance_cosineLaw hcurvature
      currentComparison.atFirst.first_unit
      currentComparison.atFirst.modelLast_unit
      currentComparison.atFirst.opposite_exact
    calc
      Real.cos (Real.sqrt curvature *
          (sequence.values (index + 1) - fixed)) =
        Real.cos (Real.sqrt curvature *
          dist currentStep.middle current.firstPoint) := by
            rw [hcrossDistance]
      _ = Real.cos (Real.sqrt curvature *
              dist current.vertex currentStep.middle) *
            Real.cos (Real.sqrt curvature *
              dist current.vertex current.firstPoint) +
          Real.sin (Real.sqrt curvature *
              dist current.vertex currentStep.middle) *
            Real.sin (Real.sqrt curvature *
              dist current.vertex current.firstPoint) *
              Real.cos (InnerProductGeometry.angle
                currentStep.straight.firstMiddle.unitForward
                currentComparison.atFirst.modelLastDirection) := hcos
      _ = Real.cos (Real.sqrt curvature *
              (sequence.values index - 2 * fixed)) *
            Real.cos (Real.sqrt curvature * fixed) +
          Real.sin (Real.sqrt curvature *
              (sequence.values index - 2 * fixed)) *
            Real.sin (Real.sqrt curvature * fixed) *
              Real.cos (sequence.transitionAngles index) := by
            rw [hcosFirstDistance, hsinFirstDistance,
              hcosCurrentFirst, hsinCurrentFirst, htransitionAngle]
  model_chord_antitone :=
    sequence.modelChord_antitone first orthogonal
      hfirst horthogonal hinner hvalueBound
  actual_le_values := by
    intro index
    exact (sequence.state index).actual_le_value

end CatCradleComparisonSequence

set_option maxHeartbeats 5000000 in
omit [Nonempty M] in
theorem PositiveHingeCounterexample.exists_smaller_of_shortArm
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (hshort :
      dist counterexample.vertex counterexample.firstPoint <
        dist counterexample.vertex counterexample.lastPoint / 5)
    (harmBound :
      dist counterexample.vertex counterexample.lastPoint +
          dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature) :
    ∃ smaller ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature,
      smaller < (4 / 5 : ℝ) * perimeter := by
  by_contra hnone
  have hnoSmaller : ∀ smaller : ℝ,
      smaller < (4 / 5 : ℝ) * perimeter →
        smaller ∉ positiveHingeCounterexamplePerimeters
          (I := I) (M := M) curvature := by
    intro smaller hsmaller hmem
    exact hnone ⟨smaller, hmem, hsmaller⟩
  obtain ⟨setup⟩ := counterexample.exists_shortArmCatCradleSetup hshort
  obtain ⟨sequence⟩ :=
    setup.exists_comparisonSequence_of_no_smaller
      hdim hcurvature hshort harmBound hnoSmaller
  obtain ⟨initialComparison⟩ :=
    setup.exists_initialTransitionComparison_of_no_smaller
      hdim hcurvature hshort harmBound hnoSmaller
  obtain ⟨orthogonal, horthogonalUnit, horthogonalInner⟩ :=
    exists_unit_orthogonal (I := I) hdim counterexample.vertex
      counterexample.last counterexample.last_unit
  have hinner : inner ℝ counterexample.last orthogonal = 0 := by
    rw [real_inner_comm]
    exact horthogonalInner
  have hvalueBound :
      sequence.values 0 < Real.pi / Real.sqrt curvature := by
    change setup.initial.value < Real.pi / Real.sqrt curvature
    exact setup.initial_value_le_arm_sum.trans_lt harmBound
  let certificate :=
    sequence.toSphericalCatCradleCertificate
      counterexample.last orthogonal hcurvature counterexample.last_unit
      horthogonalUnit hinner hvalueBound
  have hcertificate := certificate.not_initial_failure
  have hnotInitial :
      ¬ modelHingeDistance curvature setup.fixed
          (setup.initial.value - setup.fixed)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            setup.initial.actualAngle) <
        dist counterexample.firstPoint counterexample.lastPoint := by
    change ¬ modelHingeDistance curvature setup.fixed
          (sequence.values 0 - setup.fixed)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            (sequence.modelAngles 0)) <
        dist counterexample.firstPoint counterexample.lastPoint at hcertificate
    simpa only [CatCradleComparisonSequence.values,
      CatCradleComparisonSequence.state,
      CatCradleActualState.sequence_zero,
      CatCradleComparisonSequence.modelAngles] using hcertificate
  have hactualLeInitial :
      dist counterexample.firstPoint counterexample.lastPoint ≤
        modelHingeDistance curvature setup.fixed
          (setup.initial.value - setup.fixed)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            setup.initial.actualAngle) :=
    le_of_not_gt hnotInitial
  have hinitialRadius :
      setup.initial.value - setup.fixed =
        dist setup.middle counterexample.firstPoint := by
    dsimp only [ShortArmCatCradleSetup.initial,
      CatCradleActualState.value]
    rw [setup.remaining_length]
    ring
  have hfirstDistance :
      dist counterexample.vertex setup.middle + setup.fixed =
        dist counterexample.vertex counterexample.lastPoint := by
    exact (congrArg
        (fun radius => dist counterexample.vertex setup.middle + radius)
        setup.remaining_length).symm.trans setup.straight.distance_add.symm
  have hfirstPositive :
      0 < dist counterexample.vertex setup.middle :=
    dist_pos.mpr setup.straight.first_ne_middle
  have hshortBound :
      dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    linarith [counterexample.last_positive]
  have hwholeBound :
      dist counterexample.vertex setup.middle + setup.fixed <
        Real.pi / Real.sqrt curvature := by
    rw [hfirstDistance]
    linarith [counterexample.first_positive]
  let currentAngle :=
    InnerProductGeometry.angle counterexample.last counterexample.first
  have htransitionAngle :
      InnerProductGeometry.angle
          setup.straight.firstMiddle.unitForward
          initialComparison.atFirst.modelLastDirection ≤
        currentAngle := by
    calc
      InnerProductGeometry.angle
          setup.straight.firstMiddle.unitForward
          initialComparison.atFirst.modelLastDirection ≤
        InnerProductGeometry.angle
          setup.straight.firstMiddle.unitForward
          setup.shortEdge.unitForward :=
        initialComparison.atFirst.included_angle_le
      _ = currentAngle := by
        dsimp only [currentAngle]
        rw [setup.long_direction, setup.short_direction]
  have hpreliminary := initialComparison.next_chord_le
    counterexample.last orthogonal hfirstPositive setup.fixed_positive
    counterexample.first_positive hwholeBound hshortBound
    counterexample.last_unit horthogonalUnit hinner
    ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ htransitionAngle
  have hsupplement :
      InnerProductGeometry.angle
            setup.straight.firstMiddle.reverse.unitForward
            setup.cross.unitForward +
          InnerProductGeometry.angle
            setup.straight.middleLast.unitForward setup.cross.unitForward =
        Real.pi := by
    exact InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi
      setup.cross.unitForward setup.straight.angle_eq_pi
  have hinitialAngle :
      setup.initial.actualAngle ≤
        Real.pi -
          InnerProductGeometry.angle
            setup.straight.firstMiddle.reverse.unitForward
            initialComparison.atSecond.modelLastDirection := by
    have hincluded := initialComparison.atSecond.included_angle_le
    dsimp only [ShortArmCatCradleSetup.initial,
      CatCradleActualState.actualAngle]
    linarith
  have hcrossBound :
      dist setup.middle counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    have htriangle :=
      dist_triangle setup.middle counterexample.vertex counterexample.firstPoint
    rw [dist_comm setup.middle counterexample.vertex] at htriangle
    have hmiddleDistance :
        dist counterexample.vertex setup.middle =
          dist counterexample.vertex counterexample.lastPoint - setup.fixed := by
      linarith [hfirstDistance]
    rw [hmiddleDistance] at htriangle
    linarith [setup.fixed_positive]
  have hfixedBound :
      setup.fixed < Real.pi / Real.sqrt curvature := by
    linarith [setup.cross_gt_fixed, hcrossBound]
  have htargetAngle :
      Real.pi -
          InnerProductGeometry.angle
            setup.straight.firstMiddle.reverse.unitForward
            initialComparison.atSecond.modelLastDirection ∈
        Icc (0 : ℝ) Real.pi := by
    constructor <;>
      linarith [InnerProductGeometry.angle_nonneg
        setup.straight.firstMiddle.reverse.unitForward
        initialComparison.atSecond.modelLastDirection,
        InnerProductGeometry.angle_le_pi
          setup.straight.firstMiddle.reverse.unitForward
          initialComparison.atSecond.modelLastDirection]
  have hinitialChordLe :
      modelHingeDistance curvature setup.fixed
          (dist setup.middle counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            setup.initial.actualAngle) ≤
        modelHingeDistance curvature setup.fixed
          (dist setup.middle counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            (Real.pi -
              InnerProductGeometry.angle
                setup.straight.firstMiddle.reverse.unitForward
                initialComparison.atSecond.modelLastDirection)) := by
    have hmono :=
      modelHingeDistance_rotateOrthonormalDirection_strictMonoOn
        hcurvature setup.fixed_positive
        (setup.fixed_positive.trans setup.cross_gt_fixed)
        hfixedBound hcrossBound counterexample.last_unit
        horthogonalUnit hinner
    exact hmono.monotoneOn
      ⟨InnerProductGeometry.angle_nonneg _ _,
        InnerProductGeometry.angle_le_pi _ _⟩
      htargetAngle hinitialAngle
  have hcurrentCanonical :
      modelHingeDistance curvature
          (dist counterexample.vertex counterexample.lastPoint)
          (dist counterexample.vertex counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            currentAngle) =
        modelHingeDistance curvature
          (dist counterexample.vertex counterexample.lastPoint)
          (dist counterexample.vertex counterexample.firstPoint)
          counterexample.last counterexample.first := by
    have hcurrentMem : currentAngle ∈ Icc (0 : ℝ) Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _,
        InnerProductGeometry.angle_le_pi _ _⟩
    apply modelHingeDistance_eq_of_angle_eq
      curvature
      (dist counterexample.vertex counterexample.lastPoint)
      (dist counterexample.vertex counterexample.firstPoint)
      counterexample.last_unit
      (rotateOrthonormalDirection_norm counterexample.last_unit
        horthogonalUnit hinner currentAngle)
      counterexample.last_unit counterexample.first_unit
    rw [angle_rotateOrthonormalDirection
      counterexample.last_unit horthogonalUnit hinner hcurrentMem]
  have hcanonicalOriginal :
      modelHingeDistance curvature
          (dist counterexample.vertex counterexample.lastPoint)
          (dist counterexample.vertex counterexample.firstPoint)
          counterexample.last counterexample.first =
        modelHingeDistance curvature
          (dist counterexample.vertex counterexample.firstPoint)
          (dist counterexample.vertex counterexample.lastPoint)
          counterexample.first counterexample.last := by
    exact (modelHingeDistance_comm curvature
      (dist counterexample.vertex counterexample.firstPoint)
      (dist counterexample.vertex counterexample.lastPoint)
      counterexample.first counterexample.last).symm
  have hinitialToOriginal :
      modelHingeDistance curvature setup.fixed
          (dist setup.middle counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            setup.initial.actualAngle) ≤
        modelHingeDistance curvature
          (dist counterexample.vertex counterexample.firstPoint)
          (dist counterexample.vertex counterexample.lastPoint)
          counterexample.first counterexample.last := by
    calc
      modelHingeDistance curvature setup.fixed
          (dist setup.middle counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            setup.initial.actualAngle) ≤
        modelHingeDistance curvature setup.fixed
          (dist setup.middle counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            (Real.pi -
              InnerProductGeometry.angle
                setup.straight.firstMiddle.reverse.unitForward
                initialComparison.atSecond.modelLastDirection)) :=
        hinitialChordLe
      _ ≤ modelHingeDistance curvature
          (dist counterexample.vertex setup.middle + setup.fixed)
          (dist counterexample.vertex counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            currentAngle) := hpreliminary
      _ = modelHingeDistance curvature
          (dist counterexample.vertex counterexample.lastPoint)
          (dist counterexample.vertex counterexample.firstPoint)
          counterexample.last
          (rotateOrthonormalDirection counterexample.last orthogonal
            currentAngle) := by rw [hfirstDistance]
      _ = modelHingeDistance curvature
          (dist counterexample.vertex counterexample.lastPoint)
          (dist counterexample.vertex counterexample.firstPoint)
          counterexample.last counterexample.first := hcurrentCanonical
      _ = modelHingeDistance curvature
          (dist counterexample.vertex counterexample.firstPoint)
          (dist counterexample.vertex counterexample.lastPoint)
          counterexample.first counterexample.last := hcanonicalOriginal
  rw [hinitialRadius] at hactualLeInitial
  linarith [counterexample.violates, hactualLeInitial, hinitialToOriginal]

set_option maxHeartbeats 5000000 in
omit [Nonempty M] in
theorem PositiveHingeCounterexample.split_smaller_or_remainder
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature originalPerimeter currentPerimeter : ℝ}
    (hcurvature : 0 < curvature)
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature currentPerimeter)
    (hcurrentOriginal : currentPerimeter ≤ originalPerimeter)
    {middle : M}
    (straight : StraightMinimizingGeodesicEdgePair
      (I := I) counterexample.vertex middle counterexample.firstPoint)
    (middleLast : CoherentMinimizingGeodesicEdge
      (I := I) middle counterexample.lastPoint)
    (hfirstDirection :
      counterexample.first = straight.firstMiddle.unitForward)
    (hmiddleLast : middle ≠ counterexample.lastPoint)
    (hwholeBound :
      dist counterexample.vertex middle +
          dist middle counterexample.firstPoint <
        Real.pi / Real.sqrt curvature)
    (hlastBound :
      dist counterexample.vertex counterexample.lastPoint <
        Real.pi / Real.sqrt curvature)
    (hmiddleLastBound :
      dist middle counterexample.lastPoint <
        Real.pi / Real.sqrt curvature)
    (hperimeterBound :
      dist counterexample.vertex counterexample.firstPoint +
          dist counterexample.vertex counterexample.lastPoint +
        dist counterexample.firstPoint counterexample.lastPoint <
          2 * (Real.pi / Real.sqrt curvature))
    (hleftShort :
      dist middle counterexample.vertex <
        dist middle counterexample.lastPoint / 5)
    (hleftArm :
      dist middle counterexample.lastPoint +
          dist middle counterexample.vertex <
        Real.pi / Real.sqrt curvature)
    (hrightShort :
      dist counterexample.vertex middle <
        dist counterexample.vertex counterexample.lastPoint / 5)
    (hrightArm :
      dist counterexample.vertex counterexample.lastPoint +
          dist counterexample.vertex middle <
        Real.pi / Real.sqrt curvature) :
    (∃ smaller ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature,
      smaller < (4 / 5 : ℝ) * originalPerimeter) ∨
      modelHingeDistance curvature
          (dist middle counterexample.firstPoint)
          (dist middle counterexample.lastPoint)
          straight.middleLast.unitForward middleLast.unitForward <
        dist counterexample.firstPoint counterexample.lastPoint := by
  have hsplit := alexandrovSplit_has_smaller_failure
    (I := I) hdim hcurvature straight middleLast
    counterexample.first counterexample.last
    counterexample.first_unit counterexample.last_unit
    counterexample.first_endpoint counterexample.last_endpoint
    hfirstDirection
    (dist_pos.mp counterexample.last_positive)
    hmiddleLast hwholeBound hlastBound hmiddleLastBound
    hperimeterBound counterexample.violates
  rcases hsplit with hleft | hright | hroot
  · let leftPerimeter :=
      dist middle counterexample.vertex +
        dist middle counterexample.lastPoint +
          dist counterexample.vertex counterexample.lastPoint
    let left : PositiveHingeCounterexample
        (I := I) (M := M) curvature leftPerimeter := {
      vertex := middle
      firstPoint := counterexample.vertex
      lastPoint := counterexample.lastPoint
      first := straight.firstMiddle.reverse.unitForward
      last := middleLast.unitForward
      first_unit :=
        straight.firstMiddle.reverse.unitForward_norm
          straight.first_ne_middle.symm
      last_unit := middleLast.unitForward_norm hmiddleLast
      first_endpoint :=
        straight.firstMiddle.reverse.unitForward_endpoint
          straight.first_ne_middle.symm
      last_endpoint := middleLast.unitForward_endpoint hmiddleLast
      first_positive := dist_pos.mpr straight.first_ne_middle.symm
      last_positive := dist_pos.mpr hmiddleLast
      perimeter_eq := rfl
      violates := hleft }
    obtain ⟨smaller, hsmaller, hsmallerLt⟩ :=
      left.exists_smaller_of_shortArm hdim hcurvature
        hleftShort hleftArm
    have hleftPerimeter : leftPerimeter ≤ currentPerimeter := by
      have htriangle :=
        dist_triangle middle counterexample.firstPoint counterexample.lastPoint
      have hdistance :
          dist middle counterexample.vertex +
              dist middle counterexample.firstPoint =
            dist counterexample.vertex counterexample.firstPoint := by
        rw [dist_comm middle counterexample.vertex]
        exact straight.distance_add.symm
      dsimp only [leftPerimeter]
      have hperimeter := counterexample.perimeter_eq
      linarith
    exact Or.inl ⟨smaller, hsmaller, by
      nlinarith [hsmallerLt, hleftPerimeter, hcurrentOriginal]⟩
  · exact Or.inr hright
  · let rootPerimeter :=
      dist counterexample.vertex middle +
        dist counterexample.vertex counterexample.lastPoint +
          dist middle counterexample.lastPoint
    let root : PositiveHingeCounterexample
        (I := I) (M := M) curvature rootPerimeter := {
      vertex := counterexample.vertex
      firstPoint := middle
      lastPoint := counterexample.lastPoint
      first := counterexample.first
      last := counterexample.last
      first_unit := counterexample.first_unit
      last_unit := counterexample.last_unit
      first_endpoint := by
        rw [hfirstDirection]
        exact straight.firstMiddle.unitForward_endpoint
          straight.first_ne_middle
      last_endpoint := counterexample.last_endpoint
      first_positive := dist_pos.mpr straight.first_ne_middle
      last_positive := counterexample.last_positive
      perimeter_eq := rfl
      violates := hroot }
    obtain ⟨smaller, hsmaller, hsmallerLt⟩ :=
      root.exists_smaller_of_shortArm hdim hcurvature
        hrightShort hrightArm
    have hrootPerimeter : rootPerimeter ≤ currentPerimeter := by
      have htriangle :=
        dist_triangle middle counterexample.firstPoint counterexample.lastPoint
      have hdistance :
          dist counterexample.vertex middle +
              dist middle counterexample.firstPoint =
            dist counterexample.vertex counterexample.firstPoint :=
        straight.distance_add.symm
      dsimp only [rootPerimeter]
      have hperimeter := counterexample.perimeter_eq
      linarith
    exact Or.inl ⟨smaller, hsmaller, by
      nlinarith [hsmallerLt, hrootPerimeter, hcurrentOriginal]⟩

structure SideFailureState
    (curvature originalPerimeter : ℝ) (firstPoint lastPoint : M) where
  vertex : M
  firstEdge : CoherentMinimizingGeodesicEdge (I := I) vertex firstPoint
  lastEdge : CoherentMinimizingGeodesicEdge (I := I) vertex lastPoint
  first_ne : vertex ≠ firstPoint
  last_ne : vertex ≠ lastPoint
  failure :
    modelHingeDistance curvature
        (dist vertex firstPoint) (dist vertex lastPoint)
        firstEdge.unitForward lastEdge.unitForward <
      dist firstPoint lastPoint
  perimeter_le :
    dist vertex firstPoint + dist vertex lastPoint +
        dist firstPoint lastPoint ≤
      originalPerimeter

namespace SideFailureState

noncomputable def perimeter
    {curvature originalPerimeter : ℝ} {firstPoint lastPoint : M}
    (state : SideFailureState (I := I) curvature originalPerimeter
      firstPoint lastPoint) : ℝ :=
  dist state.vertex firstPoint + dist state.vertex lastPoint +
    dist firstPoint lastPoint

noncomputable def toCounterexample
    {curvature originalPerimeter : ℝ} {firstPoint lastPoint : M}
    (state : SideFailureState (I := I) curvature originalPerimeter
      firstPoint lastPoint) :
    PositiveHingeCounterexample (I := I) (M := M)
      curvature state.perimeter where
  vertex := state.vertex
  firstPoint := firstPoint
  lastPoint := lastPoint
  first := state.firstEdge.unitForward
  last := state.lastEdge.unitForward
  first_unit := state.firstEdge.unitForward_norm state.first_ne
  last_unit := state.lastEdge.unitForward_norm state.last_ne
  first_endpoint := state.firstEdge.unitForward_endpoint state.first_ne
  last_endpoint := state.lastEdge.unitForward_endpoint state.last_ne
  first_positive := dist_pos.mpr state.first_ne
  last_positive := dist_pos.mpr state.last_ne
  perimeter_eq := rfl
  violates := state.failure

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem perimeter_le_original
    {curvature originalPerimeter : ℝ} {firstPoint lastPoint : M}
    (state : SideFailureState (I := I) curvature originalPerimeter
      firstPoint lastPoint) :
    state.perimeter ≤ originalPerimeter :=
  state.perimeter_le

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def remainder
    {curvature originalPerimeter : ℝ} {firstPoint lastPoint : M}
    (state : SideFailureState (I := I) curvature originalPerimeter
      firstPoint lastPoint)
    {middle : M}
    (straight : StraightMinimizingGeodesicEdgePair
      (I := I) state.vertex middle firstPoint)
    (middleLast : CoherentMinimizingGeodesicEdge (I := I) middle lastPoint)
    (hmiddleLast : middle ≠ lastPoint)
    (hfailure :
      modelHingeDistance curvature
          (dist middle firstPoint) (dist middle lastPoint)
          straight.middleLast.unitForward middleLast.unitForward <
        dist firstPoint lastPoint) :
    SideFailureState (I := I) curvature originalPerimeter
      firstPoint lastPoint where
  vertex := middle
  firstEdge := straight.middleLast
  lastEdge := middleLast
  first_ne := straight.middle_ne_last
  last_ne := hmiddleLast
  failure := hfailure
  perimeter_le := by
    have htriangle := dist_triangle middle state.vertex lastPoint
    have hdistance :
        dist state.vertex middle + dist middle firstPoint =
          dist state.vertex firstPoint :=
      straight.distance_add.symm
    have hreverse :
        dist middle state.vertex = dist state.vertex middle :=
      dist_comm _ _
    linarith [state.perimeter_le]

end SideFailureState

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem PositiveHingeCounterexample.exists_sideFailureState
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter) :
    Nonempty (SideFailureState (I := I) curvature perimeter
      counterexample.firstPoint counterexample.lastPoint) := by
  obtain ⟨firstEdge, _, hfirstDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.firstPoint
      counterexample.first counterexample.first_unit
      counterexample.first_endpoint counterexample.first_positive
  obtain ⟨lastEdge, _, hlastDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.lastPoint
      counterexample.last counterexample.last_unit
      counterexample.last_endpoint counterexample.last_positive
  refine ⟨{
    vertex := counterexample.vertex
    firstEdge := firstEdge
    lastEdge := lastEdge
    first_ne := dist_pos.mp counterexample.first_positive
    last_ne := dist_pos.mp counterexample.last_positive
    failure := ?_
    perimeter_le := ?_ }⟩
  · simpa only [hfirstDirection, hlastDirection] using counterexample.violates
  · rw [← counterexample.perimeter_eq]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_subdivision_count
    {length margin : ℝ} (hlength : 0 < length) (hmargin : 0 < margin) :
    ∃ count : ℕ, 0 < count ∧
      length / count < margin / 5 := by
  obtain ⟨count, hcountLarge⟩ :=
    exists_nat_gt (5 * length / margin)
  have hcountReal : (0 : ℝ) < count := by
    have hthreshold : 0 < 5 * length / margin := by positivity
    exact hthreshold.trans hcountLarge
  have hcount : 0 < count := by
    exact_mod_cast hcountReal
  refine ⟨count, hcount, ?_⟩
  have hscaled :
      5 * length < (count : ℝ) * margin :=
    (div_lt_iff₀ hmargin).mp hcountLarge
  apply (div_lt_iff₀ hcountReal).2
  nlinarith

structure SideSubdivisionState
    {curvature originalPerimeter : ℝ}
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature originalPerimeter)
    (originalEdge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint)
    (count index remaining : ℕ) where
  failureState : SideFailureState (I := I) curvature originalPerimeter
    counterexample.firstPoint counterexample.lastPoint
  count_eq : index + remaining = count
  vertex_eq :
    failureState.vertex =
      geodesic (I := I) (M := M) counterexample.vertex originalEdge.forward
        ((index : ℝ) / count)
  remaining_length :
    dist failureState.vertex counterexample.firstPoint =
      (remaining : ℝ) / count *
        dist counterexample.vertex counterexample.firstPoint
  tail_curve : ∀ parameter,
    geodesic (I := I) (M := M)
        failureState.vertex failureState.firstEdge.forward parameter =
      geodesic (I := I) (M := M)
        counterexample.vertex originalEdge.forward
        (((index : ℝ) + remaining * parameter) / count)

namespace SideSubdivisionState

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem PositiveHingeCounterexample.exists_sideSubdivisionState
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (count : ℕ) (hcount : 0 < count) :
    ∃ (originalEdge : CoherentMinimizingGeodesicEdge
        (I := I) counterexample.vertex counterexample.firstPoint),
      Nonempty (SideSubdivisionState (I := I) counterexample
        originalEdge count 0 count) := by
  obtain ⟨firstEdge, hfirstForward, hfirstDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.firstPoint
      counterexample.first counterexample.first_unit
      counterexample.first_endpoint counterexample.first_positive
  obtain ⟨lastEdge, _, hlastDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.lastPoint
      counterexample.last counterexample.last_unit
      counterexample.last_endpoint counterexample.last_positive
  let failureState : SideFailureState (I := I) curvature perimeter
      counterexample.firstPoint counterexample.lastPoint := {
    vertex := counterexample.vertex
    firstEdge := firstEdge
    lastEdge := lastEdge
    first_ne := dist_pos.mp counterexample.first_positive
    last_ne := dist_pos.mp counterexample.last_positive
    failure := by
      simpa only [hfirstDirection, hlastDirection] using counterexample.violates
    perimeter_le := by rw [← counterexample.perimeter_eq] }
  refine ⟨firstEdge, ⟨{
    failureState := failureState
    count_eq := by simp
    vertex_eq := ?_
    remaining_length := ?_
    tail_curve := ?_ }⟩⟩
  · dsimp only [failureState]
    simp only [Nat.cast_zero, zero_div, geodesic,
      globalGeodesicOrbit_initial]
  · dsimp only [failureState]
    rw [div_self (show (count : ℝ) ≠ 0 by exact_mod_cast hcount.ne'),
      one_mul]
  · intro parameter
    dsimp only [failureState]
    have hparameter :
        (((0 : ℕ) : ℝ) + count * parameter) / count = parameter := by
      norm_num
      field_simp [show (count : ℝ) ≠ 0 by exact_mod_cast hcount.ne']
    rw [hparameter]

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem PositiveHingeCounterexample.exists_sideSubdivisionState_of_originalEdge
    {curvature perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (originalEdge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint)
    (hfirstDirection : originalEdge.unitForward = counterexample.first)
    (count : ℕ) (hcount : 0 < count) :
    Nonempty (SideSubdivisionState (I := I) counterexample
      originalEdge count 0 count) := by
  obtain ⟨lastEdge, _, hlastDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.lastPoint
      counterexample.last counterexample.last_unit
      counterexample.last_endpoint counterexample.last_positive
  let failureState : SideFailureState (I := I) curvature perimeter
      counterexample.firstPoint counterexample.lastPoint := {
    vertex := counterexample.vertex
    firstEdge := originalEdge
    lastEdge := lastEdge
    first_ne := dist_pos.mp counterexample.first_positive
    last_ne := dist_pos.mp counterexample.last_positive
    failure := by
      simpa only [hfirstDirection, hlastDirection] using counterexample.violates
    perimeter_le := by rw [← counterexample.perimeter_eq] }
  refine ⟨{
    failureState := failureState
    count_eq := by simp
    vertex_eq := ?_
    remaining_length := ?_
    tail_curve := ?_ }⟩
  · dsimp only [failureState]
    simp only [Nat.cast_zero, zero_div, geodesic,
      globalGeodesicOrbit_initial]
  · dsimp only [failureState]
    rw [div_self (show (count : ℝ) ≠ 0 by exact_mod_cast hcount.ne'),
      one_mul]
  · intro parameter
    dsimp only [failureState]
    have hparameter :
        (((0 : ℕ) : ℝ) + count * parameter) / count = parameter := by
      norm_num
      field_simp [show (count : ℝ) ≠ 0 by exact_mod_cast hcount.ne']
    rw [hparameter]

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def remainder
    {curvature originalPerimeter : ℝ}
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature originalPerimeter}
    {originalEdge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint}
    {count index remaining : ℕ}
    (subdivision : SideSubdivisionState (I := I) counterexample
      originalEdge count index (remaining + 1))
    {middle : M}
    (straight : StraightMinimizingGeodesicEdgePair
      (I := I) subdivision.failureState.vertex middle
        counterexample.firstPoint)
    (middleLast : CoherentMinimizingGeodesicEdge
      (I := I) middle counterexample.lastPoint)
    (hmiddleLast : middle ≠ counterexample.lastPoint)
    (hfailure :
      modelHingeDistance curvature
          (dist middle counterexample.firstPoint)
          (dist middle counterexample.lastPoint)
          straight.middleLast.unitForward middleLast.unitForward <
        dist counterexample.firstPoint counterexample.lastPoint)
    (hmiddle :
      middle =
        geodesic (I := I) (M := M)
          subdivision.failureState.vertex
          subdivision.failureState.firstEdge.forward
          (1 / ((remaining + 1 : ℕ) : ℝ)))
    (hremaining :
      dist middle counterexample.firstPoint =
        (1 - 1 / ((remaining + 1 : ℕ) : ℝ)) *
          dist subdivision.failureState.vertex counterexample.firstPoint)
    (htail : ∀ parameter,
      geodesic (I := I) (M := M) middle
          straight.middleLast.forward parameter =
        geodesic (I := I) (M := M)
          subdivision.failureState.vertex
          subdivision.failureState.firstEdge.forward
          (1 / ((remaining + 1 : ℕ) : ℝ) +
            (1 - 1 / ((remaining + 1 : ℕ) : ℝ)) * parameter)) :
    SideSubdivisionState (I := I) counterexample originalEdge
      count (index + 1) remaining where
  failureState := subdivision.failureState.remainder
    straight middleLast hmiddleLast hfailure
  count_eq := by
    calc
      (index + 1) + remaining = index + (remaining + 1) := by omega
      _ = count := subdivision.count_eq
  vertex_eq := by
    change middle =
      geodesic (I := I) (M := M) counterexample.vertex
        originalEdge.forward (((index + 1 : ℕ) : ℝ) / count)
    calc
      middle =
          geodesic (I := I) (M := M)
            subdivision.failureState.vertex
            subdivision.failureState.firstEdge.forward
            (1 / ((remaining + 1 : ℕ) : ℝ)) := hmiddle
      _ = geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward
          (((index : ℝ) +
              (remaining + 1 : ℕ) *
                (1 / ((remaining + 1 : ℕ) : ℝ))) / count) :=
        subdivision.tail_curve _
      _ = geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward (((index + 1 : ℕ) : ℝ) / count) := by
        congr 2
        have hremainingPos : (0 : ℝ) < remaining + 1 := by positivity
        norm_num [Nat.cast_add, Nat.cast_one]
        field_simp
  remaining_length := by
    change dist middle counterexample.firstPoint =
      (remaining : ℝ) / count *
        dist counterexample.vertex counterexample.firstPoint
    rw [hremaining, subdivision.remaining_length]
    have hremainingPos : (0 : ℝ) < remaining + 1 := by positivity
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  tail_curve := by
    intro parameter
    change
      geodesic (I := I) (M := M) middle
          straight.middleLast.forward parameter =
        geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward
          ((((index + 1 : ℕ) : ℝ) + remaining * parameter) / count)
    calc
      geodesic (I := I) (M := M) middle
          straight.middleLast.forward parameter =
        geodesic (I := I) (M := M)
          subdivision.failureState.vertex
          subdivision.failureState.firstEdge.forward
          (1 / ((remaining + 1 : ℕ) : ℝ) +
            (1 - 1 / ((remaining + 1 : ℕ) : ℝ)) * parameter) :=
        htail parameter
      _ = geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward
          (((index : ℝ) + (remaining + 1 : ℕ) *
            (1 / ((remaining + 1 : ℕ) : ℝ) +
              (1 - 1 / ((remaining + 1 : ℕ) : ℝ)) * parameter)) /
            count) := subdivision.tail_curve _
      _ = geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward
          ((((index + 1 : ℕ) : ℝ) + remaining * parameter) / count) := by
        congr 2
        have hremainingPos : (0 : ℝ) < remaining + 1 := by positivity
        norm_num [Nat.cast_add, Nat.cast_one]
        field_simp
        ring

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_smaller_of_one_remaining
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature originalPerimeter margin : ℝ}
    (hcurvature : 0 < curvature)
    (hmargin : 0 < margin)
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature originalPerimeter}
    {originalEdge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint}
    {count index : ℕ}
    (subdivision : SideSubdivisionState (I := I) counterexample
      originalEdge count index 1)
    (hmesh :
      dist counterexample.vertex counterexample.firstPoint / count <
        margin / 5)
    (hcross : ∀ time ∈ Icc (0 : ℝ) 1,
      margin ≤ dist
          (geodesic (I := I) (M := M)
            counterexample.vertex originalEdge.forward time)
          counterexample.lastPoint ∧
        dist
            (geodesic (I := I) (M := M)
              counterexample.vertex originalEdge.forward time)
            counterexample.lastPoint +
          margin ≤ Real.pi / Real.sqrt curvature) :
    ∃ smaller ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature,
      smaller < (4 / 5 : ℝ) * originalPerimeter := by
  have hcountPos : 0 < count := by
    rw [← subdivision.count_eq]
    omega
  have hindexLt : index < count := by
    rw [← subdivision.count_eq]
    omega
  have htime :
      (index : ℝ) / count ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (show (0 : ℝ) < count by positivity)).2
      exact_mod_cast hindexLt.le
  have hcurrent := hcross ((index : ℝ) / count) htime
  rw [← subdivision.vertex_eq] at hcurrent
  have hfirstLength :
      dist subdivision.failureState.vertex counterexample.firstPoint =
        dist counterexample.vertex counterexample.firstPoint / count := by
    rw [subdivision.remaining_length]
    norm_num
    rw [div_eq_mul_inv]
    ring
  have hshort :
      dist subdivision.failureState.vertex counterexample.firstPoint <
        dist subdivision.failureState.vertex counterexample.lastPoint / 5 := by
    rw [hfirstLength]
    nlinarith [hcurrent.1]
  have harm :
      dist subdivision.failureState.vertex counterexample.lastPoint +
          dist subdivision.failureState.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    rw [hfirstLength]
    have hstepMargin : dist counterexample.vertex
        counterexample.firstPoint / count < margin := by
      nlinarith
    linarith [hcurrent.2]
  obtain ⟨smaller, hsmaller, hsmallerLt⟩ :=
    subdivision.failureState.toCounterexample.exists_smaller_of_shortArm
      hdim hcurvature hshort harm
  refine ⟨smaller, hsmaller, ?_⟩
  have hperimeter :=
    subdivision.failureState.perimeter_le_original
  nlinarith

set_option maxHeartbeats 5000000 in
omit [Nonempty M] in
theorem exists_smaller_or_next
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature originalPerimeter margin : ℝ}
    (hcurvature : 0 < curvature)
    (hmargin : 0 < margin)
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature originalPerimeter}
    {originalEdge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint}
    {count index remaining : ℕ}
    (subdivision : SideSubdivisionState (I := I) counterexample
      originalEdge count index (remaining + 2))
    (hfirstBound :
      dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature)
    (hperimeter :
      originalPerimeter < 2 * (Real.pi / Real.sqrt curvature))
    (hmesh :
      dist counterexample.vertex counterexample.firstPoint / count <
        margin / 5)
    (hcross : ∀ time ∈ Icc (0 : ℝ) 1,
      margin ≤ dist
          (geodesic (I := I) (M := M)
            counterexample.vertex originalEdge.forward time)
          counterexample.lastPoint ∧
        dist
            (geodesic (I := I) (M := M)
              counterexample.vertex originalEdge.forward time)
            counterexample.lastPoint +
          margin ≤ Real.pi / Real.sqrt curvature) :
    (∃ smaller ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature,
      smaller < (4 / 5 : ℝ) * originalPerimeter) ∨
      Nonempty (SideSubdivisionState (I := I) counterexample
        originalEdge count (index + 1) (remaining + 1)) := by
  let slots : ℕ := remaining + 2
  let time : ℝ := 1 / slots
  have hslotsNat : 2 ≤ slots := by
    dsimp only [slots]
    omega
  have hslotsPos : (0 : ℝ) < slots := by positivity
  have htimePos : 0 < time := by
    dsimp only [time]
    positivity
  have htimeLt : time < 1 := by
    dsimp only [time]
    apply (div_lt_one hslotsPos).2
    exact_mod_cast (show 1 < slots by omega)
  obtain ⟨middle, straight, hmiddle, hfirstDistance, hremaining,
      hfirstDirection, htail⟩ :=
    subdivision.failureState.firstEdge.exists_straightSplit
      subdivision.failureState.first_ne htimePos htimeLt
  obtain ⟨middleLast⟩ :=
    exists_coherentMinimizingGeodesicEdge
      (I := I) middle counterexample.lastPoint
  have hcountPos : 0 < count := by
    rw [← subdivision.count_eq]
    omega
  have hindexLt : index < count := by
    rw [← subdivision.count_eq]
    omega
  have hnextLt : index + 1 < count := by
    rw [← subdivision.count_eq]
    omega
  have hcurrentTime :
      (index : ℝ) / count ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (show (0 : ℝ) < count by positivity)).2
      exact_mod_cast hindexLt.le
  have hnextTime :
      ((index + 1 : ℕ) : ℝ) / count ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (show (0 : ℝ) < count by positivity)).2
      exact_mod_cast hnextLt.le
  have hmiddlePoint :
      middle =
        geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward (((index + 1 : ℕ) : ℝ) / count) := by
    calc
      middle =
          geodesic (I := I) (M := M)
            subdivision.failureState.vertex
            subdivision.failureState.firstEdge.forward time := hmiddle
      _ = geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward
          (((index : ℝ) + (remaining + 2 : ℕ) * time) / count) := by
        simpa only [slots] using subdivision.tail_curve time
      _ = geodesic (I := I) (M := M) counterexample.vertex
          originalEdge.forward (((index + 1 : ℕ) : ℝ) / count) := by
        congr 2
        dsimp only [time, slots]
        norm_num [Nat.cast_add, Nat.cast_one]
        field_simp
  have hcurrentCross := hcross ((index : ℝ) / count) hcurrentTime
  rw [← subdivision.vertex_eq] at hcurrentCross
  have hmiddleCross := hcross
    (((index + 1 : ℕ) : ℝ) / count) hnextTime
  rw [← hmiddlePoint] at hmiddleCross
  have hmiddleLast : middle ≠ counterexample.lastPoint := by
    exact dist_pos.mp (hmargin.trans_le hmiddleCross.1)
  have hstep :
      dist subdivision.failureState.vertex middle =
        dist counterexample.vertex counterexample.firstPoint / count := by
    rw [hfirstDistance, subdivision.remaining_length]
    dsimp only [time, slots]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp
  have hstepMargin :
      dist subdivision.failureState.vertex middle < margin := by
    rw [hstep]
    nlinarith
  have hwholeLe :
      dist subdivision.failureState.vertex counterexample.firstPoint ≤
        dist counterexample.vertex counterexample.firstPoint := by
    rw [subdivision.remaining_length]
    have hslotsLe : remaining + 2 ≤ count := by
      rw [← subdivision.count_eq]
      omega
    have hratio :
        ((remaining + 2 : ℕ) : ℝ) / count ≤ 1 := by
      apply (div_le_one (show (0 : ℝ) < count by positivity)).2
      exact_mod_cast hslotsLe
    exact mul_le_of_le_one_left dist_nonneg hratio
  have hwholeBound :
      dist subdivision.failureState.vertex middle +
          dist middle counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    rw [← straight.distance_add]
    exact hwholeLe.trans_lt hfirstBound
  have hlastBound :
      dist subdivision.failureState.vertex counterexample.lastPoint <
        Real.pi / Real.sqrt curvature := by
    linarith [hcurrentCross.2]
  have hmiddleLastBound :
      dist middle counterexample.lastPoint <
        Real.pi / Real.sqrt curvature := by
    linarith [hmiddleCross.2]
  have hcurrentPerimeter :
      subdivision.failureState.perimeter <
        2 * (Real.pi / Real.sqrt curvature) :=
    subdivision.failureState.perimeter_le_original.trans_lt hperimeter
  have hleftShort :
      dist middle subdivision.failureState.vertex <
        dist middle counterexample.lastPoint / 5 := by
    rw [dist_comm middle subdivision.failureState.vertex, hstep]
    nlinarith [hmiddleCross.1]
  have hleftArm :
      dist middle counterexample.lastPoint +
          dist middle subdivision.failureState.vertex <
        Real.pi / Real.sqrt curvature := by
    rw [dist_comm middle subdivision.failureState.vertex]
    linarith [hmiddleCross.2, hstepMargin]
  have hrightShort :
      dist subdivision.failureState.vertex middle <
        dist subdivision.failureState.vertex counterexample.lastPoint / 5 := by
    rw [hstep]
    nlinarith [hcurrentCross.1]
  have hrightArm :
      dist subdivision.failureState.vertex counterexample.lastPoint +
          dist subdivision.failureState.vertex middle <
        Real.pi / Real.sqrt curvature := by
    linarith [hcurrentCross.2, hstepMargin]
  have hresult :=
    subdivision.failureState.toCounterexample.split_smaller_or_remainder
      hdim hcurvature subdivision.failureState.perimeter_le_original
      straight middleLast hfirstDirection.symm hmiddleLast
      hwholeBound hlastBound hmiddleLastBound hcurrentPerimeter
      hleftShort hleftArm hrightShort hrightArm
  rcases hresult with hsmaller | hfailure
  · exact Or.inl hsmaller
  · exact Or.inr ⟨remainder subdivision straight middleLast hmiddleLast
      hfailure hmiddle hremaining htail⟩

set_option maxHeartbeats 5000000 in
omit [Nonempty M] in
theorem exists_smaller_of_subdivision
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature originalPerimeter margin : ℝ}
    (hcurvature : 0 < curvature)
    (hmargin : 0 < margin)
    {counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature originalPerimeter}
    {originalEdge : CoherentMinimizingGeodesicEdge
      (I := I) counterexample.vertex counterexample.firstPoint}
    {count index remaining : ℕ}
    (subdivision : SideSubdivisionState (I := I) counterexample
      originalEdge count index remaining)
    (hfirstBound :
      dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature)
    (hperimeter :
      originalPerimeter < 2 * (Real.pi / Real.sqrt curvature))
    (hmesh :
      dist counterexample.vertex counterexample.firstPoint / count <
        margin / 5)
    (hcross : ∀ time ∈ Icc (0 : ℝ) 1,
      margin ≤ dist
          (geodesic (I := I) (M := M)
            counterexample.vertex originalEdge.forward time)
          counterexample.lastPoint ∧
        dist
            (geodesic (I := I) (M := M)
              counterexample.vertex originalEdge.forward time)
            counterexample.lastPoint +
          margin ≤ Real.pi / Real.sqrt curvature) :
    ∃ smaller ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature,
      smaller < (4 / 5 : ℝ) * originalPerimeter := by
  induction remaining using Nat.strong_induction_on generalizing index with
  | ind remaining inductionHypothesis =>
      cases remaining with
      | zero =>
          exfalso
          apply subdivision.failureState.first_ne
          apply dist_eq_zero.mp
          rw [subdivision.remaining_length]
          norm_num
      | succ predecessor =>
          cases predecessor with
          | zero =>
              exact exists_smaller_of_one_remaining hdim hcurvature hmargin
                subdivision hmesh hcross
          | succ remaining =>
              have hstep := exists_smaller_or_next hdim hcurvature hmargin
                subdivision hfirstBound hperimeter hmesh hcross
              rcases hstep with hsmaller | hnext
              · exact hsmaller
              · obtain ⟨next⟩ := hnext
                exact inductionHypothesis (remaining + 1) (by omega)
                  next

end SideSubdivisionState

set_option maxHeartbeats 5000000 in
omit [Nonempty M] in
theorem PositiveHingeCounterexample.exists_smaller_of_perimeter_lt_two_modelDiameter
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature perimeter : ℝ}
    (hcurvature : 0 < curvature)
    (counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter)
    (hfirstBound :
      dist counterexample.vertex counterexample.firstPoint ≤
        Real.pi / Real.sqrt curvature)
    (hlastBound :
      dist counterexample.vertex counterexample.lastPoint ≤
        Real.pi / Real.sqrt curvature)
    (hperimeter :
      perimeter < 2 * (Real.pi / Real.sqrt curvature)) :
    ∃ smaller ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature,
      smaller < (4 / 5 : ℝ) * perimeter := by
  obtain ⟨originalEdge, _, hfirstDirection⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_unit_endpoint
      (I := I) counterexample.vertex counterexample.firstPoint
      counterexample.first counterexample.first_unit
      counterexample.first_endpoint counterexample.first_positive
  obtain ⟨margin, hmargin, hcross⟩ :=
    counterexample.exists_uniform_side_margin hcurvature originalEdge
      hfirstBound hlastBound hperimeter
  obtain ⟨count, hcount, hmesh⟩ :=
    exists_subdivision_count counterexample.first_positive hmargin
  obtain ⟨subdivision⟩ :=
    SideSubdivisionState.PositiveHingeCounterexample.exists_sideSubdivisionState_of_originalEdge
      counterexample originalEdge hfirstDirection count hcount
  have hfirstStrict :
      dist counterexample.vertex counterexample.firstPoint <
        Real.pi / Real.sqrt curvature := by
    have htriangle :=
      dist_triangle counterexample.vertex counterexample.lastPoint
        counterexample.firstPoint
    have hperimeterEq := counterexample.perimeter_eq
    rw [dist_comm counterexample.lastPoint counterexample.firstPoint] at htriangle
    linarith
  exact subdivision.exists_smaller_of_subdivision hdim hcurvature hmargin
    hfirstStrict hperimeter hmesh hcross

set_option maxHeartbeats 3000000 in
omit [Nonempty M] in
theorem PositiveHingeCounterexample.lowerCurvatureLocalRadius_le_perimeter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (counterexample : PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter) :
    lowerCurvatureLocalRadius curvature ≤ perimeter := by
  by_contra hbound
  have hperimeterBound :
      perimeter < lowerCurvatureLocalRadius curvature := lt_of_not_ge hbound
  have hfirstLt :
      dist counterexample.vertex counterexample.firstPoint < perimeter := by
    calc
      dist counterexample.vertex counterexample.firstPoint <
          dist counterexample.vertex counterexample.firstPoint +
              dist counterexample.vertex counterexample.lastPoint +
                dist counterexample.firstPoint counterexample.lastPoint := by
        nlinarith [counterexample.last_positive,
          dist_nonneg (x := counterexample.firstPoint)
            (y := counterexample.lastPoint)]
      _ = perimeter := counterexample.perimeter_eq.symm
  have hlastLt :
      dist counterexample.vertex counterexample.lastPoint < perimeter := by
    calc
      dist counterexample.vertex counterexample.lastPoint <
          dist counterexample.vertex counterexample.firstPoint +
              dist counterexample.vertex counterexample.lastPoint +
                dist counterexample.firstPoint counterexample.lastPoint := by
        nlinarith [counterexample.first_positive,
          dist_nonneg (x := counterexample.firstPoint)
            (y := counterexample.lastPoint)]
      _ = perimeter := counterexample.perimeter_eq.symm
  have hlocal :=
    localWeakHingeDistanceInequality_of_lowerCurvature
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional
      counterexample.vertex counterexample.first counterexample.last
      (dist counterexample.vertex counterexample.firstPoint)
      (dist counterexample.vertex counterexample.lastPoint)
      counterexample.first_unit counterexample.last_unit
      counterexample.first_positive counterexample.last_positive
      (hfirstLt.trans hperimeterBound) (hlastLt.trans hperimeterBound)
  rw [counterexample.first_endpoint, counterexample.last_endpoint] at hlocal
  exact (not_lt_of_ge hlocal) counterexample.violates

set_option maxHeartbeats 5000000 in
theorem no_positiveHingeCounterexample_of_lowerCurvature_perimeter_lt_two_modelDiameter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature perimeter : ℝ} (hcurvature : 0 < curvature)
    (hcurvatureLe :
      curvature ≤ pinchingConstant (I := I) hdim cov htor)
    (counterexample : PositiveHingeCounterexample (I := I) (M := M)
      curvature perimeter)
    (hperimeter :
      perimeter < 2 * (Real.pi / Real.sqrt curvature)) :
    False := by
  let diameter := Real.pi / Real.sqrt curvature
  let localRadius := lowerCurvatureLocalRadius curvature
  let bad : Set ℝ := {value |
    value ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature ∧
      value < 2 * diameter}
  have hsectional :
      ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
        curvature ≤ sectionalCurvature (I := I) cov htor frame := by
    intro frame
    exact hcurvatureLe.trans
      (pinchingConstant_le_sectionalCurvature (I := I) hdim cov htor frame)
  have hlocalRadius : 0 < localRadius := by
    dsimp only [localRadius]
    exact lowerCurvatureLocalRadius_pos hcurvature
  have hlower : ∀ value ∈ bad, localRadius ≤ value := by
    intro value hvalue
    obtain ⟨current⟩ := hvalue.1
    exact current.lowerCurvatureLocalRadius_le_perimeter
      hdim cov htor hmet hpinch hcurvature hsectional
  have hshrink : ∀ value ∈ bad, ∃ smaller ∈ bad,
      smaller < (4 / 5 : ℝ) * value := by
    intro value hvalue
    obtain ⟨current⟩ := hvalue.1
    have hfirstBound :
        dist current.vertex current.firstPoint ≤ diameter := by
      dsimp only [diameter]
      exact dist_le_modelDiameter
        (I := I) (M := M) hdim cov htor hmet hcurvature hsectional _ _
    have hlastBound :
        dist current.vertex current.lastPoint ≤ diameter := by
      dsimp only [diameter]
      exact dist_le_modelDiameter
        (I := I) (M := M) hdim cov htor hmet hcurvature hsectional _ _
    obtain ⟨smaller, hsmaller, hsmallerLt⟩ :=
      current.exists_smaller_of_perimeter_lt_two_modelDiameter
        hdim hcurvature hfirstBound hlastBound hvalue.2
    refine ⟨smaller, ⟨hsmaller, ?_⟩, hsmallerLt⟩
    have hvalueBound : value < 2 * diameter := hvalue.2
    have hvaluePositive : 0 < value := by
      rw [current.perimeter_eq]
      nlinarith [current.first_positive, current.last_positive,
        dist_nonneg (x := current.firstPoint) (y := current.lastPoint)]
    exact hsmallerLt.trans
      ((show (4 / 5 : ℝ) * value < value by nlinarith).trans hvalueBound)
  have hbad : bad = ∅ := by
    exact no_set_of_uniform_lower_bound_of_shrink bad hlocalRadius
      (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1) hlower hshrink
  have hmembership : perimeter ∈ bad := by
    refine ⟨⟨counterexample⟩, ?_⟩
    simpa only [diameter] using hperimeter
  rw [hbad] at hmembership
  exact hmembership

set_option maxHeartbeats 3000000 in
theorem globalWeakHingeDistance_of_lowerCurvature_perimeter_lt_two_modelDiameter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hcurvatureLe :
      curvature ≤ pinchingConstant (I := I) hdim cov htor)
    (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex firstPoint) • first) = firstPoint)
    (hlastEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex lastPoint) • last) = lastPoint)
    (hfirstPositive : 0 < dist vertex firstPoint)
    (hlastPositive : 0 < dist vertex lastPoint)
    (hperimeter :
      dist vertex firstPoint + dist vertex lastPoint +
          dist firstPoint lastPoint <
        2 * (Real.pi / Real.sqrt curvature)) :
    dist firstPoint lastPoint ≤
      modelHingeDistance curvature
        (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  by_contra hcomparison
  let perimeter :=
    dist vertex firstPoint + dist vertex lastPoint +
      dist firstPoint lastPoint
  let counterexample : PositiveHingeCounterexample
      (I := I) (M := M) curvature perimeter := {
    vertex := vertex
    firstPoint := firstPoint
    lastPoint := lastPoint
    first := first
    last := last
    first_unit := hfirstUnit
    last_unit := hlastUnit
    first_endpoint := hfirstEndpoint
    last_endpoint := hlastEndpoint
    first_positive := hfirstPositive
    last_positive := hlastPositive
    perimeter_eq := rfl
    violates := lt_of_not_ge hcomparison }
  exact
    no_positiveHingeCounterexample_of_lowerCurvature_perimeter_lt_two_modelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hcurvatureLe
      counterexample (by simpa only [perimeter] using hperimeter)

set_option maxHeartbeats 4000000 in
theorem globalWeakHingeDistance_of_lowerCurvature_perimeter_le_two_modelDiameter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hcurvatureLt :
      curvature < pinchingConstant (I := I) hdim cov htor)
    (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex firstPoint) • first) = firstPoint)
    (hlastEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex lastPoint) • last) = lastPoint)
    (hfirstPositive : 0 < dist vertex firstPoint)
    (hlastPositive : 0 < dist vertex lastPoint)
    (hperimeter :
      dist vertex firstPoint + dist vertex lastPoint +
          dist firstPoint lastPoint ≤
        2 * (Real.pi / Real.sqrt curvature)) :
    dist firstPoint lastPoint ≤
      modelHingeDistance curvature
        (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  let approximation : ℕ → ℝ := fun index =>
    curvature * (1 - 1 / ((index : ℝ) + 1))
  have hreciprocal :
      Tendsto (fun index : ℕ => (1 : ℝ) / ((index : ℝ) + 1))
        atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have happTendsto : Tendsto approximation atTop (𝓝 curvature) := by
    have hcurvatureConstant :
        Tendsto (fun _index : ℕ => curvature) atTop (𝓝 curvature) :=
      tendsto_const_nhds
    have hone :
        Tendsto (fun _index : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hlimit := hcurvatureConstant.mul (hone.sub hreciprocal)
    simpa only [approximation, sub_zero, mul_one] using hlimit
  have hcomparison : ∀ᶠ index in atTop,
      dist firstPoint lastPoint ≤
        modelHingeDistance (approximation index)
          (dist vertex firstPoint) (dist vertex lastPoint) first last := by
    filter_upwards [eventually_ge_atTop 1] with index hindex
    have hdenominator : (1 : ℝ) < (index : ℝ) + 1 := by
      exact_mod_cast (show 1 < index + 1 by omega)
    have hdenominatorPositive : 0 < (index : ℝ) + 1 :=
      zero_lt_one.trans hdenominator
    have hreciprocalPositive :
        0 < (1 : ℝ) / ((index : ℝ) + 1) := by positivity
    have hreciprocalLt :
        (1 : ℝ) / ((index : ℝ) + 1) < 1 :=
      (div_lt_one hdenominatorPositive).2 hdenominator
    have happPositive : 0 < approximation index := by
      dsimp only [approximation]
      exact mul_pos hcurvature (sub_pos.mpr hreciprocalLt)
    have happLt : approximation index < curvature := by
      dsimp only [approximation]
      nlinarith
    have hsqrtLt :
        Real.sqrt (approximation index) < Real.sqrt curvature :=
      (Real.sqrt_lt_sqrt_iff happPositive.le).2 happLt
    have hdiameterLt :
        Real.pi / Real.sqrt curvature <
          Real.pi / Real.sqrt (approximation index) :=
      div_lt_div_of_pos_left Real.pi_pos
        (Real.sqrt_pos.2 happPositive) hsqrtLt
    have hperimeterStrict :
        dist vertex firstPoint + dist vertex lastPoint +
            dist firstPoint lastPoint <
          2 * (Real.pi / Real.sqrt (approximation index)) :=
      hperimeter.trans_lt
        (mul_lt_mul_of_pos_left hdiameterLt (by norm_num))
    exact
      globalWeakHingeDistance_of_lowerCurvature_perimeter_lt_two_modelDiameter
        (I := I) (M := M) hdim cov htor hmet hpinch happPositive
        (happLt.le.trans hcurvatureLt.le)
        vertex firstPoint lastPoint first last hfirstUnit hlastUnit
        hfirstEndpoint hlastEndpoint hfirstPositive hlastPositive
        hperimeterStrict
  have hmodelTendsto :
      Tendsto (fun index =>
        modelHingeDistance (approximation index)
          (dist vertex firstPoint) (dist vertex lastPoint) first last)
        atTop
        (𝓝 (modelHingeDistance curvature
          (dist vertex firstPoint) (dist vertex lastPoint) first last)) :=
    (modelHingeDistance_continuousAt_curvature hcurvature
      (dist vertex firstPoint) (dist vertex lastPoint) first last).tendsto.comp
        happTendsto
  exact ge_of_tendsto hmodelTendsto hcomparison

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem intrinsicAlexandrovInteriorDistance_le
    {curvature : ℝ} {p q x y : M}
    (alpha : IntrinsicSphericalComparisonTriangle (I := I)
      curvature q p y)
    (beta : IntrinsicSphericalComparisonTriangle (I := I)
      curvature q x y)
    (gamma : IntrinsicSphericalComparisonTriangle (I := I)
      curvature p q y)
    (delta : ExactSphericalSideTriangle (I := I) curvature p x y)
    (straight : StraightMinimizingGeodesicEdgePair (I := I) p q x)
    (qY : CoherentMinimizingGeodesicEdge (I := I) q y)
    (hpY : p ≠ y) (hqY : q ≠ y)
    (halphaFirst : alpha.firstDirection =
      straight.firstMiddle.reverse.unitForward)
    (halphaThird : alpha.thirdDirection = qY.unitForward)
    (hbetaFirst : beta.firstDirection =
      straight.middleLast.unitForward)
    (hbetaThird : beta.thirdDirection = qY.unitForward)
    (hpxBound : dist p q + dist q x <
      Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature) :
    modelHingeDistance curvature (dist p q) (dist p y)
        delta.firstDirection delta.modelThirdDirection ≤
      dist q y := by
  have hangleSum :
      InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
          InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
        Real.pi := by
    calc
      InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
            InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
          InnerProductGeometry.angle alpha.firstDirection alpha.thirdDirection +
            InnerProductGeometry.angle beta.firstDirection beta.thirdDirection :=
        add_le_add alpha.included_angle_le beta.included_angle_le
      _ = InnerProductGeometry.angle straight.firstMiddle.reverse.unitForward
            qY.unitForward +
          InnerProductGeometry.angle straight.middleLast.unitForward
            qY.unitForward := by
        rw [halphaFirst, halphaThird, hbetaFirst, hbetaThird]
      _ = Real.pi :=
        InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi
          qY.unitForward straight.angle_eq_pi
  have hsnap :
      InnerProductGeometry.angle delta.firstDirection
          delta.modelThirdDirection ≤
        InnerProductGeometry.angle gamma.firstDirection
          gamma.modelThirdDirection := by
    apply modelHingeDistance_snap_angle_le alpha.curvature_positive
      (dist_pos.mpr straight.first_ne_middle)
      (dist_pos.mpr straight.middle_ne_last)
      (dist_pos.mpr hpY)
      (dist_pos.mpr hqY)
      hpxBound hpyBound hqyBound
      alpha.first_unit alpha.modelThird_unit beta.first_unit
        beta.modelThird_unit gamma.first_unit gamma.modelThird_unit
          delta.first_unit delta.modelThird_unit
    · simpa only [dist_comm q p] using alpha.opposite_exact
    · exact gamma.opposite_exact
    · exact beta.opposite_exact
    · rw [← straight.distance_add]
      exact delta.opposite_exact
    · exact hangleSum
  have hpqBound : dist p q < Real.pi / Real.sqrt curvature := by
    linarith [dist_pos.mpr straight.middle_ne_last]
  calc
    modelHingeDistance curvature (dist p q) (dist p y)
        delta.firstDirection delta.modelThirdDirection ≤
      modelHingeDistance curvature (dist p q) (dist p y)
        gamma.firstDirection gamma.modelThirdDirection :=
      modelHingeDistance_le_of_directionAngle_le
        delta.curvature_positive
        (dist_pos.mpr straight.first_ne_middle) (dist_pos.mpr hpY)
        hpqBound hpyBound
        delta.firstDirection delta.modelThirdDirection
        gamma.firstDirection gamma.modelThirdDirection
        delta.first_unit delta.modelThird_unit
        gamma.first_unit gamma.modelThird_unit hsnap
    _ = dist q y := gamma.opposite_exact

set_option maxHeartbeats 6000000 in
theorem exists_modelThirdDirection_with_interiorDistance_le_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hcurvatureLt :
      curvature < pinchingConstant (I := I) hdim cov htor)
    {p q x y : M}
    (straight : StraightMinimizingGeodesicEdgePair (I := I) p q x)
    (qY : CoherentMinimizingGeodesicEdge (I := I) q y)
    (bigFirst pYDirection : TangentSpace I p)
    (hbigFirstUnit : ‖bigFirst‖ = 1)
    (hpYUnit : ‖pYDirection‖ = 1)
    (hbigFirstEndpoint : expMap (I := I) (M := M) p
      ((dist p x) • bigFirst) = x)
    (hpYEndpoint : expMap (I := I) (M := M) p
      ((dist p y) • pYDirection) = y)
    (hbigFirst : bigFirst = straight.firstMiddle.unitForward)
    (hpY : p ≠ y) (hqY : q ≠ y)
    (hpxBound : dist p q + dist q x <
      Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature)
    (hfullPerimeter : dist p x + dist p y + dist x y ≤
      2 * (Real.pi / Real.sqrt curvature)) :
    ∃ modelThirdDirection : TangentSpace I p,
      ‖modelThirdDirection‖ = 1 ∧
      modelHingeDistance curvature (dist p x) (dist p y)
          bigFirst modelThirdDirection = dist x y ∧
      modelHingeDistance curvature (dist p q) (dist p y)
          bigFirst modelThirdDirection ≤ dist q y := by
  have hpqBound : dist p q < Real.pi / Real.sqrt curvature := by
    linarith [dist_pos.mpr straight.middle_ne_last]
  have hqxBound : dist q x < Real.pi / Real.sqrt curvature := by
    linarith [dist_pos.mpr straight.first_ne_middle]
  have halphaPerimeter :
      dist q p + dist q y + dist p y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hqyTriangle : dist q y ≤ dist q x + dist x y :=
      dist_triangle q x y
    have hsub :
        dist q p + dist q y + dist p y ≤
          dist p x + dist p y + dist x y := by
      rw [dist_comm q p, straight.distance_add]
      linarith
    exact hsub.trans hfullPerimeter
  have hbetaPerimeter :
      dist q x + dist q y + dist x y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hqyTriangle : dist q y ≤ dist q p + dist p y :=
      dist_triangle q p y
    have hsub :
        dist q x + dist q y + dist x y ≤
          dist p x + dist p y + dist x y := by
      rw [dist_comm q p] at hqyTriangle
      rw [straight.distance_add]
      linarith
    exact hsub.trans hfullPerimeter
  have hgammaPerimeter :
      dist p q + dist p y + dist q y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hqyTriangle : dist q y ≤ dist q x + dist x y :=
      dist_triangle q x y
    have hsub :
        dist p q + dist p y + dist q y ≤
          dist p x + dist p y + dist x y := by
      rw [straight.distance_add]
      linarith
    exact hsub.trans hfullPerimeter
  have halpha :=
    globalWeakHingeDistance_of_lowerCurvature_perimeter_le_two_modelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hcurvatureLt
      q p y straight.firstMiddle.reverse.unitForward qY.unitForward
      (straight.firstMiddle.reverse.unitForward_norm
        straight.first_ne_middle.symm)
      (qY.unitForward_norm hqY)
      (straight.firstMiddle.reverse.unitForward_endpoint
        straight.first_ne_middle.symm)
      (qY.unitForward_endpoint hqY)
      (dist_pos.mpr straight.first_ne_middle.symm)
      (dist_pos.mpr hqY) halphaPerimeter
  have hbeta :=
    globalWeakHingeDistance_of_lowerCurvature_perimeter_le_two_modelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hcurvatureLt
      q x y straight.middleLast.unitForward qY.unitForward
      (straight.middleLast.unitForward_norm straight.middle_ne_last)
      (qY.unitForward_norm hqY)
      (straight.middleLast.unitForward_endpoint straight.middle_ne_last)
      (qY.unitForward_endpoint hqY)
      (dist_pos.mpr straight.middle_ne_last)
      (dist_pos.mpr hqY) hbetaPerimeter
  have hpqEndpoint : expMap (I := I) (M := M) p
      ((dist p q) • bigFirst) = q := by
    rw [hbigFirst]
    exact straight.firstMiddle.unitForward_endpoint straight.first_ne_middle
  have hgamma :=
    globalWeakHingeDistance_of_lowerCurvature_perimeter_le_two_modelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hcurvatureLt
      p q y bigFirst pYDirection hbigFirstUnit hpYUnit hpqEndpoint
      hpYEndpoint (dist_pos.mpr straight.first_ne_middle)
      (dist_pos.mpr hpY) hgammaPerimeter
  obtain ⟨alpha, halphaFirst, halphaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature
      straight.firstMiddle.reverse.unitForward qY.unitForward
      (straight.firstMiddle.reverse.unitForward_norm
        straight.first_ne_middle.symm)
      (qY.unitForward_norm hqY)
      (straight.firstMiddle.reverse.unitForward_endpoint
        straight.first_ne_middle.symm)
      (qY.unitForward_endpoint hqY)
      (dist_pos.mpr straight.first_ne_middle.symm)
      (dist_pos.mpr hqY)
      (by simpa only [dist_comm q p] using hpqBound)
      hqyBound halphaPerimeter halpha
  obtain ⟨beta, hbetaFirst, hbetaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature
      straight.middleLast.unitForward qY.unitForward
      (straight.middleLast.unitForward_norm straight.middle_ne_last)
      (qY.unitForward_norm hqY)
      (straight.middleLast.unitForward_endpoint straight.middle_ne_last)
      (qY.unitForward_endpoint hqY)
      (dist_pos.mpr straight.middle_ne_last)
      (dist_pos.mpr hqY)
      hqxBound hqyBound hbetaPerimeter hbeta
  obtain ⟨gamma, _, _⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature bigFirst pYDirection
      hbigFirstUnit hpYUnit hpqEndpoint hpYEndpoint
      (dist_pos.mpr straight.first_ne_middle)
      (dist_pos.mpr hpY)
      hpqBound hpyBound hgammaPerimeter hgamma
  obtain ⟨delta, hdeltaFirst⟩ :=
    exists_exactSphericalSideTriangle_of_direction_of_perimeter
      (I := I) hdim hcurvature bigFirst hbigFirstUnit hbigFirstEndpoint
      (by rw [straight.distance_add]; exact hpxBound.le)
      hpyBound.le hfullPerimeter
  have hinterior :=
    intrinsicAlexandrovInteriorDistance_le
      (I := I) alpha beta gamma delta straight qY hpY hqY
      halphaFirst halphaThird hbetaFirst hbetaThird
      hpxBound hpyBound hqyBound
  refine ⟨delta.modelThirdDirection, delta.modelThird_unit, ?_, ?_⟩
  · simpa only [hdeltaFirst] using delta.opposite_exact
  · simpa only [hdeltaFirst] using hinterior

set_option maxHeartbeats 6000000 in
theorem triangle_perimeter_le_two_pinchingModelDiameter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p x y : M) :
    dist p x + dist p y + dist x y ≤
      2 * (Real.pi /
        Real.sqrt (pinchingConstant (I := I) hdim cov htor)) := by
  by_contra hperimeterBound
  let pinching := pinchingConstant (I := I) hdim cov htor
  let perimeter := dist p x + dist p y + dist x y
  let diameter := perimeter / 2
  let curvature := (Real.pi / diameter) ^ 2
  have hpinching : 0 < pinching := by
    dsimp only [pinching]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hperimeter :
      2 * (Real.pi / Real.sqrt pinching) < perimeter := by
    dsimp only [perimeter, pinching]
    exact lt_of_not_ge hperimeterBound
  have hdiameter :
      Real.pi / Real.sqrt pinching < diameter := by
    dsimp only [diameter]
    linarith
  have hdiameterPositive : 0 < diameter :=
    (div_pos Real.pi_pos (Real.sqrt_pos.2 hpinching)).trans hdiameter
  have hquotientPositive : 0 < Real.pi / diameter :=
    div_pos Real.pi_pos hdiameterPositive
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    positivity
  have hsqrtCurvature :
      Real.sqrt curvature = Real.pi / diameter := by
    dsimp only [curvature]
    exact Real.sqrt_sq hquotientPositive.le
  have hmodelDiameter :
      Real.pi / Real.sqrt curvature = diameter := by
    rw [hsqrtCurvature]
    field_simp [Real.pi_ne_zero, hdiameterPositive.ne']
  have hcurvatureLt : curvature < pinching := by
    have hsqrtPinching : 0 < Real.sqrt pinching :=
      Real.sqrt_pos.2 hpinching
    have hquotientLt :
        Real.pi / diameter < Real.sqrt pinching := by
      apply (div_lt_iff₀ hdiameterPositive).2
      have hscaled :=
        (div_lt_iff₀ hsqrtPinching).mp hdiameter
      nlinarith
    dsimp only [curvature]
    nlinarith [Real.sq_sqrt hpinching.le]
  have hpxPinching :
      dist p x ≤ Real.pi / Real.sqrt pinching := by
    dsimp only [pinching]
    exact dist_le_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch p x
  have hpyPinching :
      dist p y ≤ Real.pi / Real.sqrt pinching := by
    dsimp only [pinching]
    exact dist_le_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch p y
  have hxyPinching :
      dist x y ≤ Real.pi / Real.sqrt pinching := by
    dsimp only [pinching]
    exact dist_le_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch x y
  have hpx : p ≠ x := by
    intro heq
    subst x
    dsimp only [perimeter] at hperimeter
    simp only [dist_self, zero_add] at hperimeter
    linarith [hpyPinching]
  have hpy : p ≠ y := by
    intro heq
    subst y
    dsimp only [perimeter] at hperimeter
    simp only [dist_self, add_zero, dist_comm x p] at hperimeter
    linarith [hpxPinching]
  have hxy : x ≠ y := by
    intro heq
    subst y
    dsimp only [perimeter] at hperimeter
    simp only [dist_self, add_zero] at hperimeter
    linarith [hpxPinching]
  have hpxBound : dist p x < diameter :=
    hpxPinching.trans_lt hdiameter
  have hpyBound : dist p y < diameter :=
    hpyPinching.trans_lt hdiameter
  have hxyBound : dist x y < diameter :=
    hxyPinching.trans_lt hdiameter
  have hperimeterDiameter : perimeter = 2 * diameter := by
    dsimp only [diameter]
    ring
  have hpyStrictTriangle : dist p y < dist p x + dist x y := by
    have htriangle := dist_triangle p x y
    rcases htriangle.eq_or_lt with heq | hlt
    · have hperimeterIdentity := hperimeterDiameter
      dsimp only [perimeter] at hperimeterIdentity
      exfalso
      linarith
    · exact hlt
  have hxyStrictTriangle : dist x y < dist p x + dist p y := by
    have htriangle : dist x y ≤ dist x p + dist p y :=
      dist_triangle x p y
    rw [dist_comm x p] at htriangle
    rcases htriangle.eq_or_lt with heq | hlt
    · have hperimeterIdentity := hperimeterDiameter
      dsimp only [perimeter] at hperimeterIdentity
      exfalso
      linarith
    · exact hlt
  let splitRadius := diameter - dist p y
  have hsplitRadiusPositive : 0 < splitRadius := by
    dsimp only [splitRadius]
    exact sub_pos.mpr hpyBound
  have hsplitRadiusLt : splitRadius < dist p x := by
    dsimp only [splitRadius]
    have hperimeterIdentity := hperimeterDiameter
    dsimp only [perimeter] at hperimeterIdentity
    linarith
  let pXEdge := Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I) p x)
  let pYEdge := Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I) p y)
  let splitTime := splitRadius / dist p x
  have hsplitTimePositive : 0 < splitTime :=
    div_pos hsplitRadiusPositive (dist_pos.mpr hpx)
  have hsplitTimeLt : splitTime < 1 :=
    (div_lt_one (dist_pos.mpr hpx)).2 hsplitRadiusLt
  obtain ⟨q, straight, _, hpqDistance, _, hfirstDirection, _⟩ :=
    pXEdge.exists_straightSplit hpx hsplitTimePositive hsplitTimeLt
  have hpqDistance' : dist p q = splitRadius := by
    rw [hpqDistance]
    dsimp only [splitTime]
    field_simp [(dist_pos.mpr hpx).ne']
  have hqY : q ≠ y := by
    intro heq
    subst y
    have hpxEq : dist p x =
        dist p q + dist q x := straight.distance_add
    have hperimeterEq := hperimeterDiameter
    dsimp only [perimeter] at hperimeterEq
    rw [dist_comm x q] at hperimeterEq
    linarith
  let qYEdge := Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I) q y)
  have hqxModelBound :
      dist p q + dist q x < Real.pi / Real.sqrt curvature := by
    rw [← straight.distance_add, hmodelDiameter]
    exact hpxBound
  have hpyModelBound :
      dist p y < Real.pi / Real.sqrt curvature := by
    rw [hmodelDiameter]
    exact hpyBound
  have hqyPinching :
      dist q y ≤ Real.pi / Real.sqrt pinching := by
    dsimp only [pinching]
    exact dist_le_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch q y
  have hqyModelBound :
      dist q y < Real.pi / Real.sqrt curvature := by
    rw [hmodelDiameter]
    exact hqyPinching.trans_lt hdiameter
  have hfullPerimeter :
      dist p x + dist p y + dist x y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    rw [hmodelDiameter]
    have hperimeterIdentity := hperimeterDiameter
    dsimp only [perimeter] at hperimeterIdentity
    exact hperimeterIdentity.le
  obtain ⟨modelY, hmodelYUnit, hmodelExact, hinterior⟩ :=
    exists_modelThirdDirection_with_interiorDistance_le_of_lowerCurvature
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hcurvatureLt
      straight qYEdge pXEdge.unitForward pYEdge.unitForward
      (pXEdge.unitForward_norm hpx) (pYEdge.unitForward_norm hpy)
      (pXEdge.unitForward_endpoint hpx)
      (pYEdge.unitForward_endpoint hpy)
      hfirstDirection.symm hpy hqY
      hqxModelBound hpyModelBound hqyModelBound hfullPerimeter
  have hmodelInterior :
      modelHingeDistance curvature splitRadius (dist p y)
          pXEdge.unitForward modelY =
        Real.pi / Real.sqrt curvature := by
    have hsplitRadiusModel :
        splitRadius =
          Real.pi / Real.sqrt curvature - dist p y := by
      dsimp only [splitRadius]
      rw [hmodelDiameter]
    rw [hsplitRadiusModel]
    apply
      modelHingeDistance_complementRadius_eq_modelDiameter_of_perimeter_eq
        hcurvature pXEdge.unitForward modelY
        (pXEdge.unitForward_norm hpx) hmodelYUnit
        (dist_pos.mpr hpx) (dist_pos.mpr hpy)
    · rw [hmodelDiameter]
      exact hpxBound
    · rw [hmodelDiameter]
      exact hpyBound
    · rw [hmodelDiameter, ← hperimeterDiameter]
    · exact hmodelExact
  have hdiameterLeQY :
      Real.pi / Real.sqrt curvature ≤ dist q y := by
    rw [← hmodelInterior, ← hpqDistance']
    exact hinterior
  rw [hmodelDiameter] at hdiameterLeQY
  exact (not_lt_of_ge hqyPinching)
    (hdiameter.trans_le hdiameterLeQY)

set_option maxHeartbeats 4000000 in
theorem globalWeakHingeDistance
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex firstPoint) • first) = firstPoint)
    (hlastEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex lastPoint) • last) = lastPoint)
    (hfirstPositive : 0 < dist vertex firstPoint)
    (hlastPositive : 0 < dist vertex lastPoint) :
    dist firstPoint lastPoint ≤
      modelHingeDistance (pinchingConstant (I := I) hdim cov htor)
        (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let approximation : ℕ → ℝ := fun index =>
    curvature * (1 - 1 / ((index : ℝ) + 1))
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hperimeter :
      dist vertex firstPoint + dist vertex lastPoint +
          dist firstPoint lastPoint ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    dsimp only [curvature]
    exact triangle_perimeter_le_two_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch
      vertex firstPoint lastPoint
  have hreciprocal :
      Tendsto (fun index : ℕ => (1 : ℝ) / ((index : ℝ) + 1))
        atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have happTendsto : Tendsto approximation atTop (𝓝 curvature) := by
    have hcurvatureConstant :
        Tendsto (fun _index : ℕ => curvature) atTop (𝓝 curvature) :=
      tendsto_const_nhds
    have hone :
        Tendsto (fun _index : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hlimit := hcurvatureConstant.mul (hone.sub hreciprocal)
    simpa only [approximation, sub_zero, mul_one] using hlimit
  have hcomparison : ∀ᶠ index in atTop,
      dist firstPoint lastPoint ≤
        modelHingeDistance (approximation index)
          (dist vertex firstPoint) (dist vertex lastPoint) first last := by
    filter_upwards [eventually_ge_atTop 1] with index hindex
    have hdenominator : (1 : ℝ) < (index : ℝ) + 1 := by
      exact_mod_cast (show 1 < index + 1 by omega)
    have hdenominatorPositive : 0 < (index : ℝ) + 1 :=
      zero_lt_one.trans hdenominator
    have hreciprocalPositive :
        0 < (1 : ℝ) / ((index : ℝ) + 1) := by
      positivity
    have hreciprocalLt :
        (1 : ℝ) / ((index : ℝ) + 1) < 1 :=
      (div_lt_one hdenominatorPositive).2 hdenominator
    have happPositive : 0 < approximation index := by
      dsimp only [approximation]
      exact mul_pos hcurvature (sub_pos.mpr hreciprocalLt)
    have happLt : approximation index < curvature := by
      dsimp only [approximation]
      nlinarith
    have hsqrtLt :
        Real.sqrt (approximation index) < Real.sqrt curvature :=
      (Real.sqrt_lt_sqrt_iff happPositive.le).2 happLt
    have hdiameterLt :
        Real.pi / Real.sqrt curvature <
          Real.pi / Real.sqrt (approximation index) :=
      div_lt_div_of_pos_left Real.pi_pos
        (Real.sqrt_pos.2 happPositive) hsqrtLt
    have hperimeterStrict :
        dist vertex firstPoint + dist vertex lastPoint +
            dist firstPoint lastPoint <
          2 * (Real.pi / Real.sqrt (approximation index)) :=
      hperimeter.trans_lt
        (mul_lt_mul_of_pos_left hdiameterLt (by norm_num))
    exact
      globalWeakHingeDistance_of_lowerCurvature_perimeter_lt_two_modelDiameter
        (I := I) (M := M) hdim cov htor hmet hpinch happPositive happLt.le
        vertex firstPoint lastPoint first last hfirstUnit hlastUnit
        hfirstEndpoint hlastEndpoint hfirstPositive hlastPositive
        hperimeterStrict
  have hmodelTendsto :
      Tendsto (fun index =>
        modelHingeDistance (approximation index)
          (dist vertex firstPoint) (dist vertex lastPoint) first last)
        atTop
        (𝓝 (modelHingeDistance curvature
          (dist vertex firstPoint) (dist vertex lastPoint) first last)) :=
    (modelHingeDistance_continuousAt_curvature hcurvature
      (dist vertex firstPoint) (dist vertex lastPoint) first last).tendsto.comp
        happTendsto
  exact ge_of_tendsto hmodelTendsto hcomparison

set_option maxHeartbeats 4000000 in
theorem globalWeakHingeComparison
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    GlobalWeakHingeComparison (I := I) (M := M)
      (pinchingConstant (I := I) hdim cov htor) := by
  intro vertex firstPoint lastPoint first last hfirstUnit hlastUnit
    hfirstEndpoint hlastEndpoint
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hfirstBound :
      dist vertex firstPoint ≤ Real.pi / Real.sqrt curvature := by
    dsimp only [curvature]
    exact dist_le_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch vertex firstPoint
  have hlastBound :
      dist vertex lastPoint ≤ Real.pi / Real.sqrt curvature := by
    dsimp only [curvature]
    exact dist_le_pinchingModelDiameter
      (I := I) (M := M) hdim cov htor hmet hpinch vertex lastPoint
  by_cases hfirstZero : dist vertex firstPoint = 0
  · have hfirstPoint : firstPoint = vertex := by
      apply dist_eq_zero.mp
      simpa only [dist_comm] using hfirstZero
    subst firstPoint
    rw [dist_self]
    exact
      (modelHingeDistance_zero_left first last hcurvature hlastUnit
        dist_nonneg hlastBound).ge
  by_cases hlastZero : dist vertex lastPoint = 0
  · have hlastPoint : lastPoint = vertex := by
      apply dist_eq_zero.mp
      simpa only [dist_comm] using hlastZero
    subst lastPoint
    rw [dist_self, dist_comm]
    exact
      (modelHingeDistance_zero_right first last hcurvature hfirstUnit
        dist_nonneg hfirstBound).ge
  have hfirstPositive : 0 < dist vertex firstPoint :=
    lt_of_le_of_ne dist_nonneg (Ne.symm hfirstZero)
  have hlastPositive : 0 < dist vertex lastPoint :=
    lt_of_le_of_ne dist_nonneg (Ne.symm hlastZero)
  dsimp only [curvature] at hcurvature ⊢
  exact globalWeakHingeDistance
    (I := I) (M := M) hdim cov htor hmet hpinch
    vertex firstPoint lastPoint first last hfirstUnit hlastUnit
    hfirstEndpoint hlastEndpoint hfirstPositive hlastPositive

set_option maxHeartbeats 3000000 in
theorem strictUnitHingeDistance_of_radii_lt_pi_div_two
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstNeLast : first ≠ last) (hfirstNeNegLast : first ≠ -last)
    (hfirstEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex firstPoint) • first) = firstPoint)
    (hlastEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex lastPoint) • last) = lastPoint)
    (hfirstPositive : 0 < dist vertex firstPoint)
    (hlastPositive : 0 < dist vertex lastPoint)
    (hfirstBound : dist vertex firstPoint < Real.pi / 2)
    (hlastBound : dist vertex lastPoint < Real.pi / 2) :
    dist firstPoint lastPoint <
      modelHingeDistance 1
        (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  have hstrict :=
    localStrictHingeDistanceInequality
      (I := I) (N := M) hdim cov htor hmet hpinch vertex first last
      (dist vertex firstPoint) (dist vertex lastPoint)
      hfirstUnit hlastUnit hfirstNeLast hfirstNeNegLast
      hfirstPositive hlastPositive hfirstBound hlastBound
  simpa only [hfirstEndpoint, hlastEndpoint] using hstrict

set_option maxHeartbeats 5000000 in
theorem no_positiveHingeCounterexample_of_perimeter_lt_two_modelDiameter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {perimeter : ℝ}
    (counterexample : PositiveHingeCounterexample (I := I) (M := M)
      (pinchingConstant (I := I) hdim cov htor) perimeter)
    (hperimeter :
      perimeter <
        2 * (Real.pi /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor))) :
    False := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let diameter := Real.pi / Real.sqrt curvature
  let localRadius := Real.pi / 2 / Real.sqrt curvature
  let bad : Set ℝ := {value |
    value ∈ positiveHingeCounterexamplePerimeters
        (I := I) (M := M) curvature ∧
      value < 2 * diameter}
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hdiameter : 0 < diameter := by
    dsimp only [diameter]
    positivity
  have hlocalRadius : 0 < localRadius := by
    dsimp only [localRadius]
    positivity
  have hlower : ∀ value ∈ bad, localRadius ≤ value := by
    intro value hvalue
    obtain ⟨current⟩ := hvalue.1
    exact current.localRadius_le_perimeter hdim cov htor hmet hpinch
  have hshrink : ∀ value ∈ bad, ∃ smaller ∈ bad,
      smaller < (4 / 5 : ℝ) * value := by
    intro value hvalue
    obtain ⟨current⟩ := hvalue.1
    have hfirstBound :
        dist current.vertex current.firstPoint ≤ diameter := by
      dsimp only [diameter, curvature]
      exact dist_le_pinchingModelDiameter
        (I := I) (M := M) hdim cov htor hmet hpinch _ _
    have hlastBound :
        dist current.vertex current.lastPoint ≤ diameter := by
      dsimp only [diameter, curvature]
      exact dist_le_pinchingModelDiameter
        (I := I) (M := M) hdim cov htor hmet hpinch _ _
    obtain ⟨smaller, hsmaller, hsmallerLt⟩ :=
      current.exists_smaller_of_perimeter_lt_two_modelDiameter
        hdim hcurvature hfirstBound hlastBound hvalue.2
    refine ⟨smaller, ⟨hsmaller, ?_⟩, hsmallerLt⟩
    have hvalueBound : value < 2 * diameter := hvalue.2
    nlinarith
  have hbad : bad = ∅ := by
    exact no_set_of_uniform_lower_bound_of_shrink bad hlocalRadius
      (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1) hlower hshrink
  have hmembership : perimeter ∈ bad := by
    refine ⟨⟨counterexample⟩, ?_⟩
    simpa only [diameter, curvature] using hperimeter
  rw [hbad] at hmembership
  exact hmembership

set_option maxHeartbeats 3000000 in
theorem globalWeakHingeDistance_of_perimeter_lt_two_modelDiameter
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex firstPoint) • first) = firstPoint)
    (hlastEndpoint : expMap (I := I) (M := M) vertex
      ((dist vertex lastPoint) • last) = lastPoint)
    (hfirstPositive : 0 < dist vertex firstPoint)
    (hlastPositive : 0 < dist vertex lastPoint)
    (hperimeter :
      dist vertex firstPoint + dist vertex lastPoint +
          dist firstPoint lastPoint <
        2 * (Real.pi /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor))) :
    dist firstPoint lastPoint ≤
      modelHingeDistance (pinchingConstant (I := I) hdim cov htor)
        (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  by_contra hcomparison
  let perimeter :=
    dist vertex firstPoint + dist vertex lastPoint +
      dist firstPoint lastPoint
  let counterexample : PositiveHingeCounterexample
      (I := I) (M := M)
      (pinchingConstant (I := I) hdim cov htor) perimeter := {
    vertex := vertex
    firstPoint := firstPoint
    lastPoint := lastPoint
    first := first
    last := last
    first_unit := hfirstUnit
    last_unit := hlastUnit
    first_endpoint := hfirstEndpoint
    last_endpoint := hlastEndpoint
    first_positive := hfirstPositive
    last_positive := hlastPositive
    perimeter_eq := rfl
    violates := lt_of_not_ge hcomparison }
  exact no_positiveHingeCounterexample_of_perimeter_lt_two_modelDiameter
    hdim cov htor hmet hpinch counterexample (by
      simpa only [perimeter] using hperimeter)

end Submission.SphereTheorem
