import Submission.SphereTheorem.CutLocus

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Interval Manifold Topology
open Bundle Set CovariantDerivative Metric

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

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [T2Space M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_diameter_pair :
    ∃ pair : M × M, ∀ other : M × M,
      dist other.1 other.2 ≤ dist pair.1 pair.2 := by
  let distance : M × M → ℝ := fun pair => dist pair.1 pair.2
  have hdistance : Continuous distance := continuous_fst.dist continuous_snd
  obtain ⟨pair, _, hpair⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (M × M)).Nonempty)
    hdistance.continuousOn
  exact ⟨pair, fun other => hpair (Set.mem_univ other)⟩

noncomputable def diameterPair : M × M :=
  Classical.choose (exists_diameter_pair (M := M))

noncomputable def manifoldDiameter : ℝ :=
  dist (diameterPair (M := M)).1 (diameterPair (M := M)).2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [T2Space M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem dist_le_manifoldDiameter (p q : M) :
    dist p q ≤ manifoldDiameter (M := M) :=
  Classical.choose_spec (exists_diameter_pair (M := M)) (p, q)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [T2Space M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem manifoldDiameter_nonneg : 0 ≤ manifoldDiameter (M := M) :=
  dist_nonneg

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [T2Space M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem manifoldDiameter_attained :
    ∃ p q : M, dist p q = manifoldDiameter (M := M) :=
  ⟨(diameterPair (M := M)).1, (diameterPair (M := M)).2, rfl⟩

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem cutTimeSet_bddAbove_by_diameter
    (p : M) (velocity : TangentSpace I p) :
    BddAbove (cutTimeSet (I := I) (M := M) p velocity) := by
  refine ⟨manifoldDiameter (M := M), ?_⟩
  intro time htime
  rw [← htime.2 time ⟨htime.1, le_rfl⟩]
  exact dist_le_manifoldDiameter (M := M) p
    (geodesic (I := I) (M := M) p velocity time)

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem cutTime_nonneg (p : M) (velocity : TangentSpace I p) :
    0 ≤ cutTime (I := I) (M := M) p velocity := by
  unfold cutTime
  apply le_csSup (cutTimeSet_bddAbove_by_diameter
    (I := I) (M := M) p velocity)
  exact radialMinimizesTo_zero (I := I) (M := M) p velocity

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem cutTime_le_manifoldDiameter
    (p : M) (velocity : TangentSpace I p) :
    cutTime (I := I) (M := M) p velocity ≤ manifoldDiameter (M := M) := by
  unfold cutTime
  apply csSup_le (cutTimeSet_nonempty (I := I) (M := M) p velocity)
  intro time htime
  rw [← htime.2 time ⟨htime.1, le_rfl⟩]
  exact dist_le_manifoldDiameter (M := M) p
    (geodesic (I := I) (M := M) p velocity time)

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalInjectivityRadius_le_manifoldDiameter
    (hdim : 2 ≤ Module.finrank ℝ E) :
    globalInjectivityRadius (I := I) (M := M) ≤ manifoldDiameter (M := M) := by
  let frame : OrthonormalTwoFrame (I := I) (M := M) :=
    Classical.choice (orthonormalTwoFrame_nonempty (I := I) (M := M) hdim)
  let p := frame.1.1
  let velocity := frame.1.2.1
  have hvelocity : ‖velocity‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, frame.2.1, Real.sqrt_one]
  have hbdd : BddBelow {radius | ∃ point : M,
      ∃ tangent : TangentSpace I point,
        ‖tangent‖ = 1 ∧
          radius = cutTime (I := I) (M := M) point tangent} := by
    refine ⟨0, ?_⟩
    rintro radius ⟨point, tangent, _, rfl⟩
    exact cutTime_nonneg (I := I) (M := M) point tangent
  have hmember : cutTime (I := I) (M := M) p velocity ∈
      {radius | ∃ point : M, ∃ tangent : TangentSpace I point,
        ‖tangent‖ = 1 ∧
          radius = cutTime (I := I) (M := M) point tangent} :=
    ⟨p, velocity, hvelocity, rfl⟩
  exact (csInf_le hbdd hmember).trans
    (cutTime_le_manifoldDiameter (I := I) (M := M) p velocity)

theorem scaled_pi_div_two_lt_manifoldDiameter_of_no_short_loop
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hnoShortLoop : HasNoClosedGeodesicLoopBelowPi (I := I) (M := M)) :
    Real.pi /
        (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) <
      manifoldDiameter (M := M) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 1 < curvature :=
    one_lt_pinchingConstant (I := I) hdim cov htor hpinch
  have hsqrt : 1 < Real.sqrt curvature := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [one_pow] using hcurvature
  have hdenominator : 0 < 2 * Real.sqrt curvature := by positivity
  have hscaled : Real.pi / (2 * Real.sqrt curvature) < Real.pi / 2 := by
    apply (div_lt_div_iff_of_pos_left Real.pi_pos hdenominator (by norm_num)).2
    nlinarith
  exact hscaled.trans_le
    ((pi_div_two_le_globalInjectivityRadius_of_no_short_loop
      (I := I) (M := M) hdim cov htor hmet hpinch hnoShortLoop).trans
        (globalInjectivityRadius_le_manifoldDiameter
          (I := I) (M := M) hdim))

theorem exists_diameter_pair_with_scaled_threshold_of_no_short_loop
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hnoShortLoop : HasNoClosedGeodesicLoopBelowPi (I := I) (M := M)) :
    ∃ p q : M,
      dist p q = manifoldDiameter (M := M) ∧
        Real.pi /
            (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) <
          dist p q := by
  obtain ⟨p, q, hpq⟩ := manifoldDiameter_attained (M := M)
  exact ⟨p, q, hpq,
    (scaled_pi_div_two_lt_manifoldDiameter_of_no_short_loop
      (I := I) (M := M) hdim cov htor hmet hpinch hnoShortLoop).trans_eq
        hpq.symm⟩

noncomputable def MinimizingDirectionTo (pole point : M)
    (direction : TangentSpace I point) : Prop :=
  ‖direction‖ = 1 ∧
    expMap (I := I) (M := M) point ((dist point pole) • direction) = pole

noncomputable def IsCriticalPointForDistance (pole point : M) : Prop :=
  ∀ tangent : TangentSpace I point, ∃ direction : TangentSpace I point,
    MinimizingDirectionTo (I := I) pole point direction ∧
      0 ≤ inner ℝ direction tangent

noncomputable def IsStrictlyDecreasingDirection (pole point : M)
    (tangent : TangentSpace I point) : Prop :=
  ∀ direction : TangentSpace I point,
    MinimizingDirectionTo (I := I) pole point direction →
      inner ℝ direction tangent < 0

omit [CompleteSpace E] [Nonempty M] in
theorem minimizingDirectionTo_nonempty {pole point : M}
    (hpoint : point ≠ pole) :
    ∃ direction : TangentSpace I point,
      MinimizingDirectionTo (I := I) pole point direction := by
  exact exists_unit_expMap_vector (I := I) point pole hpoint

set_option maxHeartbeats 7000000 in
theorem not_isCriticalPointForDistance_of_globalHingeComparison
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (p q point : M)
    (hdiameter : ∀ first last : M, dist first last ≤ dist p q)
    (hthreshold : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) < dist p q)
    (hpointP : point ≠ p) (hpointQ : point ≠ q)
    (hcomparison : ∀ first last : TangentSpace I point,
      MinimizingDirectionTo (I := I) p point first →
      MinimizingDirectionTo (I := I) q point last →
      dist p q ≤ modelHingeDistance
        (pinchingConstant (I := I) hdim cov htor)
        (dist point p) (dist point q) first last) :
    ¬IsCriticalPointForDistance (I := I) p point := by
  intro hcritical
  obtain ⟨last, hlast⟩ := minimizingDirectionTo_nonempty (I := I) hpointQ
  obtain ⟨first, hfirst, hinner⟩ := hcritical last
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hmodel := modelHingeDistance_lt_radius_of_inner_nonneg_of_threshold hcurvature
    (dist_pos.mpr hpointP) (dist_pos.mpr hpointQ)
    (hdiameter point p) (hdiameter point q) hthreshold
    hfirst.1 hlast.1 hinner
  exact (not_lt_of_ge (hcomparison first last hfirst hlast)) hmodel

set_option maxHeartbeats 7000000 in
theorem not_isCriticalPointForDistance_of_localHingeBounds
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q point : M)
    (hdiameter : ∀ first last : M, dist first last ≤ dist p q)
    (hthreshold : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) < dist p q)
    (hpointP : point ≠ p) (hpointQ : point ≠ q)
    (hpointPBound : dist point p < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hpointQBound : dist point q < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ¬IsCriticalPointForDistance (I := I) p point := by
  apply not_isCriticalPointForDistance_of_globalHingeComparison
    (I := I) hdim cov htor hpinch p q point hdiameter hthreshold
      hpointP hpointQ
  intro first last hfirst hlast
  have hlocal := localWeakHingeDistanceInequality hdim cov htor hmet hpinch
    point first last (dist point p) (dist point q) hfirst.1 hlast.1
      (dist_pos.mpr hpointP) (dist_pos.mpr hpointQ) hpointPBound hpointQBound
  simpa only [hfirst.2, hlast.2] using hlocal

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem not_isCriticalPointForDistance_iff {pole point : M} :
    ¬IsCriticalPointForDistance (I := I) pole point ↔
      ∃ tangent : TangentSpace I point,
        IsStrictlyDecreasingDirection (I := I) pole point tangent := by
  constructor
  · intro hcritical
    rw [IsCriticalPointForDistance] at hcritical
    push Not at hcritical
    obtain ⟨tangent, htangent⟩ := hcritical
    refine ⟨tangent, ?_⟩
    intro direction hdirection
    exact htangent direction hdirection
  · rintro ⟨tangent, htangent⟩ hcritical
    obtain ⟨direction, hdirection, hinner⟩ := hcritical tangent
    exact (not_lt_of_ge hinner) (htangent direction hdirection)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem minimizingDirectionTo_isCompact (pole point : M) :
    IsCompact {direction : TangentSpace I point |
      MinimizingDirectionTo (I := I) pole point direction} := by
  letI : FiniteDimensional ℝ (TangentSpace I point) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I point).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I point).injective
  have hendpoint : Continuous (fun direction : TangentSpace I point =>
      expMap (I := I) (M := M) point ((dist point pole) • direction)) :=
    (expMapFiber_contMDiff_two (I := I) (M := M) point).continuous.comp
      (continuous_const.smul continuous_id)
  have hclosed : IsClosed {direction : TangentSpace I point |
      expMap (I := I) (M := M) point
        ((dist point pole) • direction) = pole} :=
    isClosed_eq hendpoint continuous_const
  have heq : {direction : TangentSpace I point |
      MinimizingDirectionTo (I := I) pole point direction} =
      Metric.sphere 0 1 ∩ {direction : TangentSpace I point |
        expMap (I := I) (M := M) point
          ((dist point pole) • direction) = pole} := by
    ext direction
    simp only [MinimizingDirectionTo, Set.mem_setOf_eq, Set.mem_inter_iff,
      Metric.mem_sphere, dist_zero_right]
  rw [heq]
  exact (isCompact_sphere (0 : TangentSpace I point) 1).inter_right hclosed

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem isOpen_strictlyDecreasingDirectionSet (pole point : M) :
    IsOpen {tangent : TangentSpace I point |
      IsStrictlyDecreasingDirection (I := I) pole point tangent} := by
  rw [isOpen_iff_mem_nhds]
  intro tangent htangent
  let directions : Set (TangentSpace I point) :=
    {direction | MinimizingDirectionTo (I := I) pole point direction}
  let negativePairs : Set
      (TangentSpace I point × TangentSpace I point) :=
    {pair | inner ℝ pair.1 pair.2 < 0}
  have hdirections : IsCompact directions :=
    minimizingDirectionTo_isCompact (I := I) pole point
  have hnegativePairs : IsOpen negativePairs := by
    exact isOpen_lt (continuous_fst.inner continuous_snd) continuous_const
  have hproduct : directions ×ˢ ({tangent} : Set (TangentSpace I point)) ⊆
      negativePairs := by
    rintro ⟨direction, other⟩ ⟨hdirection, rfl⟩
    exact htangent direction hdirection
  obtain ⟨directionNeighborhood, tangentNeighborhood,
      hdirectionOpen, htangentOpen, hdirectionSubset, htangentMem,
      hproductSubset⟩ := generalized_tube_lemma hdirections isCompact_singleton
        hnegativePairs hproduct
  apply Filter.mem_of_superset (htangentOpen.mem_nhds (htangentMem rfl))
  intro other hother direction hdirection
  change direction ∈ directions at hdirection
  have hpair : (direction, other) ∈
      directionNeighborhood ×ˢ tangentNeighborhood :=
    ⟨hdirectionSubset hdirection, hother⟩
  exact hproductSubset hpair

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem strictlyDecreasingDirectionSet_nonempty_of_not_critical
    {pole point : M}
    (hcritical : ¬IsCriticalPointForDistance (I := I) pole point) :
    {tangent : TangentSpace I point |
      IsStrictlyDecreasingDirection (I := I) pole point tangent}.Nonempty := by
  obtain ⟨tangent, htangent⟩ :=
    not_isCriticalPointForDistance_iff (I := I) (pole := pole) (point := point) |>.mp
      hcritical
  exact ⟨tangent, htangent⟩

noncomputable def MinimizingDirectionStateTo (pole : M) (state : TangentBundle I M) : Prop :=
  MinimizingDirectionTo (I := I) pole state.1 state.2

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem minimizingDirectionStateTo_isCompact (pole : M) :
    IsCompact {state : TangentBundle I M |
      MinimizingDirectionStateTo (I := I) pole state} := by
  have hbase : Continuous (fun state : TangentBundle I M => state.1) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hdistance : Continuous (fun state : TangentBundle I M =>
      dist state.1 pole) := hbase.dist continuous_const
  have hscaled : Continuous (fun state : TangentBundle I M =>
      Submission.GeodesicFlow.fiberScale I (dist state.1 pole) state) :=
    (Submission.GeodesicFlow.fiberScale_joint_continuous I).comp
      (hdistance.prodMk continuous_id)
  have hendpoint : Continuous (fun state : TangentBundle I M =>
      totalExpMap (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I (dist state.1 pole) state)) :=
    (totalExpMap_contMDiff_two (I := I) (M := M)).continuous.comp hscaled
  have hclosed : IsClosed {state : TangentBundle I M |
      totalExpMap (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I (dist state.1 pole) state) =
          pole} :=
    isClosed_eq hendpoint continuous_const
  have heq : {state : TangentBundle I M |
      MinimizingDirectionStateTo (I := I) pole state} =
      unitTangentStateSet (I := I) (M := M) ∩
        {state : TangentBundle I M |
          totalExpMap (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I (dist state.1 pole) state) =
              pole} := by
    ext state
    rfl
  rw [heq]
  exact (unitTangentStateSet_isCompact (I := I) (M := M)).inter_right hclosed

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_smooth_local_strictlyDecreasingField
    (pole point : M) (tangent : TangentSpace I point)
    (htangent : IsStrictlyDecreasingDirection (I := I) pole point tangent) :
    ∃ field : (y : M) → TangentSpace I y,
      CMDiff ∞ (T% field) ∧ field point = tangent ∧
        ∀ᶠ y in 𝓝 point,
          IsStrictlyDecreasingDirection (I := I) pole y (field y) := by
  obtain ⟨field, hfieldSmooth, hfieldPoint⟩ :=
    exists_smooth_vectorField_extension (I := I) point tangent
  letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    isContinuousRiemannianBundle_of_contMDiff
  have hbase : Continuous (fun state : TangentBundle I M => state.1) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hfieldTotal : Continuous (fun state : TangentBundle I M =>
      (⟨state.1, field state.1⟩ : TangentBundle I M)) :=
    hfieldSmooth.continuous.comp hbase
  have hinner : Continuous (fun state : TangentBundle I M =>
      inner ℝ state.2 (field state.1)) :=
    (continuous_id : Continuous
      (fun state : TangentBundle I M => state)).inner_bundle hfieldTotal
  let directionStates : Set (TangentBundle I M) :=
    {state | MinimizingDirectionStateTo (I := I) pole state}
  let badStates : Set (TangentBundle I M) :=
    directionStates ∩ {state | 0 ≤ inner ℝ state.2 (field state.1)}
  have hdirectionStates : IsCompact directionStates :=
    minimizingDirectionStateTo_isCompact (I := I) pole
  have hbadStates : IsCompact badStates :=
    hdirectionStates.inter_right (isClosed_le continuous_const hinner)
  let badBases : Set M := (fun state : TangentBundle I M => state.1) '' badStates
  have hbadBasesClosed : IsClosed badBases := (hbadStates.image hbase).isClosed
  have hpoint : point ∉ badBases := by
    rintro ⟨state, hstate, hstateBase⟩
    rcases state with ⟨base, direction⟩
    change base = point at hstateBase
    subst base
    change MinimizingDirectionTo (I := I) pole point direction ∧
      0 ≤ inner ℝ direction (field point) at hstate
    exact (not_lt_of_ge hstate.2) (by
      rw [hfieldPoint]
      exact htangent direction hstate.1)
  refine ⟨field, hfieldSmooth, hfieldPoint, ?_⟩
  filter_upwards [hbadBasesClosed.isOpen_compl.mem_nhds hpoint] with y hy
  intro direction hdirection
  by_contra hinnerNeg
  have hinnerNonneg : 0 ≤ inner ℝ direction (field y) :=
    le_of_not_gt hinnerNeg
  let state : TangentBundle I M := ⟨y, direction⟩
  have hstateBad : state ∈ badStates := by
    exact ⟨hdirection, hinnerNonneg⟩
  exact hy ⟨state, hstateBad, rfl⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_smooth_local_strictlyDecreasingField_of_not_critical
    {pole point : M}
    (hcritical : ¬IsCriticalPointForDistance (I := I) pole point) :
    ∃ field : (y : M) → TangentSpace I y,
      CMDiff ∞ (T% field) ∧
        ∀ᶠ y in 𝓝 point,
          IsStrictlyDecreasingDirection (I := I) pole y (field y) := by
  obtain ⟨tangent, htangent⟩ :=
    not_isCriticalPointForDistance_iff (I := I) (pole := pole) (point := point) |>.mp
      hcritical
  obtain ⟨field, hfieldSmooth, _, hfield⟩ :=
    exists_smooth_local_strictlyDecreasingField
      (I := I) pole point tangent htangent
  exact ⟨field, hfieldSmooth, hfield⟩

structure LocalStrictlyDecreasingFieldData (pole point : M) where
  field : (y : M) → TangentSpace I y
  neighborhood : Set M
  field_smooth : CMDiff ∞ (T% field)
  neighborhood_open : IsOpen neighborhood
  point_mem : point ∈ neighborhood
  decreases : ∀ y ∈ neighborhood,
    IsStrictlyDecreasingDirection (I := I) pole y (field y)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_localStrictlyDecreasingFieldData_of_not_critical
    {pole point : M}
    (hcritical : ¬IsCriticalPointForDistance (I := I) pole point) :
    Nonempty (LocalStrictlyDecreasingFieldData (I := I) pole point) := by
  obtain ⟨field, hfieldSmooth, hfield⟩ :=
    exists_smooth_local_strictlyDecreasingField_of_not_critical
      (I := I) hcritical
  obtain ⟨neighborhood, hsubset, hopen, hpoint⟩ :=
    _root_.mem_nhds_iff.mp hfield
  exact ⟨⟨field, neighborhood, hfieldSmooth, hopen, hpoint,
    fun y hy => hsubset hy⟩⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_finite_localStrictlyDecreasingFieldCover
    (pole : M) (compactSet : Set M) (hcompact : IsCompact compactSet)
    (hcritical : ∀ point ∈ compactSet,
      ¬IsCriticalPointForDistance (I := I) pole point) :
    ∃ data : ∀ center : ↥compactSet,
        LocalStrictlyDecreasingFieldData (I := I) pole center,
      ∃ centers : Finset ↥compactSet,
        compactSet ⊆ ⋃ center ∈ centers, (data center).neighborhood := by
  classical
  have hdata : ∀ center : ↥compactSet,
      Nonempty (LocalStrictlyDecreasingFieldData (I := I) pole center) := by
    intro center
    exact exists_localStrictlyDecreasingFieldData_of_not_critical
      (I := I) (hcritical center center.2)
  let data : ∀ center : ↥compactSet,
      LocalStrictlyDecreasingFieldData (I := I) pole center :=
    fun center => Classical.choice (hdata center)
  have hcover : compactSet ⊆ ⋃ center : ↥compactSet,
      (data center).neighborhood := by
    intro point hpoint
    apply Set.mem_iUnion.mpr
    exact ⟨⟨point, hpoint⟩, (data ⟨point, hpoint⟩).point_mem⟩
  obtain ⟨centers, hcenters⟩ := hcompact.elim_finite_subcover
    (fun center : ↥compactSet => (data center).neighborhood)
    (fun center => (data center).neighborhood_open) hcover
  exact ⟨data, centers, hcenters⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_smooth_strictlyDecreasingFieldOn
    (pole : M) (closedSet : Set M) (hclosed : IsClosed closedSet)
    (hcritical : ∀ point ∈ closedSet,
      ¬IsCriticalPointForDistance (I := I) pole point) :
    ∃ field : (y : M) → TangentSpace I y,
      CMDiff ∞ (T% field) ∧ ∀ y ∈ closedSet,
        IsStrictlyDecreasingDirection (I := I) pole y (field y) := by
  classical
  let target : (y : M) → Set (TangentSpace I y) := fun y =>
    if y ∈ closedSet then
      {tangent | IsStrictlyDecreasingDirection (I := I) pole y tangent}
    else Set.univ
  have hconvex : ∀ y, Convex ℝ (target y) := by
    intro y
    by_cases hy : y ∈ closedSet
    · simp only [target, hy, if_pos]
      rw [convex_iff_add_mem]
      intro first hfirst second hsecond firstWeight secondWeight hfirstWeight
        hsecondWeight hweight direction hdirection
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hfirstInner := hfirst direction hdirection
      have hsecondInner := hsecond direction hdirection
      have hfirstTerm : firstWeight * inner ℝ direction first ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfirstWeight hfirstInner.le
      have hsecondTerm : secondWeight * inner ℝ direction second ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsecondWeight hsecondInner.le
      have hweightPos : 0 < firstWeight ∨ 0 < secondWeight := by
        rcases hfirstWeight.eq_or_lt with hfirstZero | hfirstPos
        · right
          linarith
        · exact Or.inl hfirstPos
      rcases hweightPos with hfirstPos | hsecondPos
      · have hfirstStrict : firstWeight * inner ℝ direction first < 0 :=
          mul_neg_of_pos_of_neg hfirstPos hfirstInner
        linarith
      · have hsecondStrict : secondWeight * inner ℝ direction second < 0 :=
          mul_neg_of_pos_of_neg hsecondPos hsecondInner
        linarith
    · simp only [target, hy, if_false]
      exact convex_univ
  have hlocal : ∀ point : M, ∃ neighborhood ∈ 𝓝 point,
      ∃ localField : (y : M) → TangentSpace I y,
        CMDiff[neighborhood] ∞ (T% localField) ∧
          ∀ y ∈ neighborhood, localField y ∈ target y := by
    intro point
    by_cases hpoint : point ∈ closedSet
    · let data := Classical.choice
        (exists_localStrictlyDecreasingFieldData_of_not_critical
          (I := I) (hcritical point hpoint))
      refine ⟨data.neighborhood,
        data.neighborhood_open.mem_nhds data.point_mem,
        data.field, data.field_smooth.contMDiffOn, ?_⟩
      intro y hy
      by_cases hyClosed : y ∈ closedSet
      · simp only [target, hyClosed, if_pos, Set.mem_setOf_eq]
        exact data.decreases y hy
      · simp only [target, hyClosed, if_false, Set.mem_univ]
    · refine ⟨closedSetᶜ, hclosed.isOpen_compl.mem_nhds hpoint,
        fun _ => 0, ?_, ?_⟩
      · exact (Bundle.contMDiff_zeroSection ℝ
          (TangentSpace I : M → Type _)).contMDiffOn
      · intro y hy
        have hyClosed : y ∉ closedSet := hy
        simp only [target, hyClosed, if_false, Set.mem_univ]
  obtain ⟨globalField, hglobalField⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local I
      (TangentSpace I) target hconvex hlocal
  refine ⟨globalField, globalField.contMDiff, ?_⟩
  intro y hy
  have hmem := hglobalField y
  simpa only [target, hy, if_pos, Set.mem_setOf_eq] using hmem

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_uniform_strict_decrease
    (pole : M) (compactSet : Set M) (hcompact : IsCompact compactSet)
    (field : (y : M) → TangentSpace I y)
    (hfield : Continuous (T% field))
    (hdecrease : ∀ y ∈ compactSet,
      IsStrictlyDecreasingDirection (I := I) pole y (field y)) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ y ∈ compactSet, ∀ direction : TangentSpace I y,
        MinimizingDirectionTo (I := I) pole y direction →
          inner ℝ direction (field y) ≤ -epsilon := by
  letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    isContinuousRiemannianBundle_of_contMDiff
  have hbase : Continuous (fun state : TangentBundle I M => state.1) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hfieldTotal : Continuous (fun state : TangentBundle I M =>
      (⟨state.1, field state.1⟩ : TangentBundle I M)) :=
    hfield.comp hbase
  let innerValue : TangentBundle I M → ℝ := fun state =>
    inner ℝ state.2 (field state.1)
  have hinner : Continuous innerValue :=
    (continuous_id : Continuous
      (fun state : TangentBundle I M => state)).inner_bundle hfieldTotal
  let directionStates : Set (TangentBundle I M) :=
    {state | MinimizingDirectionStateTo (I := I) pole state} ∩
      (fun state : TangentBundle I M => state.1) ⁻¹' compactSet
  have hdirectionStates : IsCompact directionStates :=
    (minimizingDirectionStateTo_isCompact (I := I) pole).inter_right
      (hcompact.isClosed.preimage hbase)
  by_cases hstates : directionStates.Nonempty
  · obtain ⟨maximum, hmaximum, hmaximal⟩ :=
      hdirectionStates.exists_isMaxOn hstates hinner.continuousOn
    have hmaximumNeg : innerValue maximum < 0 := by
      exact hdecrease maximum.1 hmaximum.2 maximum.2 hmaximum.1
    let epsilon := -innerValue maximum / 2
    refine ⟨epsilon, by dsimp only [epsilon]; linarith, ?_⟩
    intro y hy direction hdirection
    let state : TangentBundle I M := ⟨y, direction⟩
    have hstate : state ∈ directionStates := ⟨hdirection, hy⟩
    have hbound := hmaximal hstate
    change innerValue state ≤ innerValue maximum at hbound
    change innerValue state ≤ -epsilon
    dsimp only [epsilon]
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy direction hdirection
    exfalso
    apply hstates
    exact ⟨⟨y, direction⟩, hdirection, hy⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_smooth_uniformlyDecreasingFieldOn
    (pole : M) (compactSet : Set M) (hcompact : IsCompact compactSet)
    (hcritical : ∀ point ∈ compactSet,
      ¬IsCriticalPointForDistance (I := I) pole point) :
    ∃ field : (y : M) → TangentSpace I y, ∃ epsilon : ℝ,
      CMDiff ∞ (T% field) ∧ 0 < epsilon ∧
        ∀ y ∈ compactSet, ∀ direction : TangentSpace I y,
          MinimizingDirectionTo (I := I) pole y direction →
            inner ℝ direction (field y) ≤ -epsilon := by
  obtain ⟨field, hfieldSmooth, hdecrease⟩ :=
    exists_smooth_strictlyDecreasingFieldOn
      (I := I) pole compactSet hcompact.isClosed hcritical
  obtain ⟨epsilon, hepsilon, huniform⟩ :=
    exists_uniform_strict_decrease
      (I := I) pole compactSet hcompact field hfieldSmooth.continuous hdecrease
  exact ⟨field, epsilon, hfieldSmooth, hepsilon, huniform⟩

set_option maxHeartbeats 4000000 in
omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_uniform_localIntegralCurves_near
    (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (point : M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ initial ∈ neighborhood,
        ∃ curve : ℝ → M, curve 0 = initial ∧
          IsMIntegralCurveOn curve field (Ioo (-epsilon) epsilon) := by
  letI : ContinuousSMul ℝ E := IsBoundedSMul.continuousSMul
  have hfieldAt : CMDiffAt 1 (T% field) point := hfield.contMDiffAt
  rw [contMDiffAt_iff] at hfieldAt
  obtain ⟨_, hcoordinateField⟩ := hfieldAt
  have hcoordinateFieldAt :=
    (hcoordinateField.contDiffAt
      (range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := I) (x := point)))).snd
  obtain ⟨epsilon, hepsilon, a, radius, lipschitzBound, derivativeBound,
      hradius, hpicardFamily⟩ :=
    IsPicardLindelof.of_contDiffAt_one hcoordinateFieldAt
  let hpicard := hpicardFamily (0 : ℝ)
  let center := extChartAt I point point
  have hcenterInterior : center ∈ interior (extChartAt I point).target :=
    (I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint
  obtain ⟨targetRadius, htargetRadius, htargetBall⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hcenterInterior)
  let targetNN : NNReal := ⟨targetRadius / 2, (half_pos htargetRadius).le⟩
  have hradiusLeA : radius ≤ a := by
    rw [← NNReal.coe_le_coe]
    apply sub_nonneg.mp
    have hmul := hpicard.mul_max_le
    simp only [add_sub_cancel_left, sub_sub_cancel, max_self] at hmul
    exact (mul_nonneg lipschitzBound.2 hepsilon.le).trans hmul
  let localRadius : NNReal := min radius targetNN
  have hlocalRadius : 0 < localRadius := by
    apply lt_min hradius
    exact_mod_cast half_pos htargetRadius
  let initialRadius : NNReal := localRadius / 2
  have hinitialRadius : initialRadius < localRadius := by
    exact half_lt_self hlocalRadius
  have hlocalRadiusA : localRadius ≤ a :=
    (min_le_left radius targetNN).trans hradiusLeA
  obtain ⟨localTime, hlocalTime, hlocalPicard⟩ :=
    hpicard.exists_shrink_radius hepsilon hlocalRadiusA hinitialRadius
  let neighborhood : Set M :=
    (extChartAt I point).source ∩
      (extChartAt I point) ⁻¹' Metric.ball center initialRadius
  have hneighborhoodOpen : IsOpen neighborhood :=
    isOpen_extChartAt_preimage' point isOpen_ball
  have hpointNeighborhood : point ∈ neighborhood := by
    refine ⟨mem_extChartAt_source point, ?_⟩
    exact Metric.mem_ball_self (by exact_mod_cast (half_pos hlocalRadius))
  refine ⟨neighborhood, hneighborhoodOpen, hpointNeighborhood,
    localTime, hlocalTime, ?_⟩
  intro initial hinitial
  have hinitialSource : initial ∈ (extChartAt I point).source := hinitial.1
  have hinitialClosed : extChartAt I point initial ∈
      Metric.closedBall center initialRadius :=
    Metric.ball_subset_closedBall hinitial.2
  obtain ⟨coordinateCurve, hcoordinateCurve⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hlocalPicard hinitialClosed
  let curve : ℝ → M := (extChartAt I point).symm ∘ coordinateCurve.compProj
  have hzeroClosed : (0 : ℝ) ∈ Icc (-localTime) localTime :=
    ⟨by linarith [hlocalTime], by linarith [hlocalTime]⟩
  have hcoordinateZero : coordinateCurve.compProj 0 = extChartAt I point initial := by
    rw [ODE.FunSpace.compProj_of_mem (α := coordinateCurve)
      (by simpa only [zero_sub, zero_add] using hzeroClosed)]
    have hfixed :=
      (ODE.FunSpace.isFixedPt_next_iff hlocalPicard hinitialClosed).mp
        hcoordinateCurve
      (⟨0, by simpa only [zero_sub, zero_add] using hzeroClosed⟩ :
        Icc (0 - localTime) (0 + localTime))
    simpa only [ODE.picard_apply, intervalIntegral.integral_same, add_zero] using hfixed
  have hcurveZero : curve 0 = initial := by
    dsimp only [curve, Function.comp_apply]
    rw [hcoordinateZero]
    exact (extChartAt I point).left_inv hinitialSource
  refine ⟨curve, hcurveZero, ?_⟩
  intro time htime
  have htimeClosed : time ∈ Icc (-localTime) localTime :=
    Ioo_subset_Icc_self htime
  have hcoordinateMem : coordinateCurve.compProj time ∈
      Metric.closedBall center localRadius :=
    coordinateCurve.compProj_mem_closedBall hlocalPicard.mul_max_le
  have hlocalTargetNN : localRadius ≤ targetNN := min_le_right radius targetNN
  have hcoordinateTarget : coordinateCurve.compProj time ∈
      interior (extChartAt I point).target := by
    apply htargetBall
    rw [Metric.mem_ball]
    have hclosed := Metric.mem_closedBall.mp hcoordinateMem
    calc
      dist (coordinateCurve.compProj time) center ≤ localRadius := hclosed
      _ ≤ targetRadius / 2 := by exact_mod_cast hlocalTargetNN
      _ < targetRadius := half_lt_self htargetRadius
  let current : M := (extChartAt I point).symm (coordinateCurve.compProj time)
  have hpicardDerivative := ODE.hasDerivWithinAt_picard_Icc
      (t₀ := (0 : ℝ)) ⟨by linarith [hlocalTime], by linarith [hlocalTime]⟩
      hlocalPicard.continuousOn_uncurry
      coordinateCurve.continuous_compProj.continuousOn
      (fun _ _ => coordinateCurve.compProj_mem_closedBall
        hlocalPicard.mul_max_le)
      (extChartAt I point initial) (by
        simpa only [zero_sub, zero_add] using htimeClosed)
  have hcoordinateDerivative := (HasDerivWithinAt.congr_of_mem
      (f₁ := coordinateCurve.compProj) hpicardDerivative
      (fun currentTime hcurrentTime => by
        rw [ODE.FunSpace.compProj_of_mem hcurrentTime]
        exact (ODE.FunSpace.isFixedPt_next_iff hlocalPicard hinitialClosed).mp
          hcoordinateCurve ⟨currentTime, hcurrentTime⟩)
      (by simpa only [zero_sub, zero_add] using htimeClosed)).hasDerivAt
      (Icc_mem_nhds (by simpa only [zero_sub] using htime.1)
        (by simpa only [zero_add] using htime.2))
  change HasDerivAt coordinateCurve.compProj
    (tangentCoordChange I current point current (field current)) time at hcoordinateDerivative
  have hpointSource : current ∈ (extChartAt I point).source :=
    (extChartAt I point).map_target (interior_subset hcoordinateTarget)
  have hcurrentSource : current ∈ (extChartAt I current).source :=
    mem_extChartAt_source current
  have hcoordinateContinuous : ContinuousAt coordinateCurve.compProj time :=
    hcoordinateDerivative.continuousAt
  have hfinal : HasDerivAt
    ((extChartAt I current ∘ (extChartAt I point).symm) ∘
      coordinateCurve.compProj) (field current) time := by
    set_option backward.isDefEq.respectTransparency false in
      rw [← tangentCoordChange_self (I := I) (x := current) (z := current)
        (v := field current) hcurrentSource,
        ← tangentCoordChange_comp (x := point)
          ⟨⟨hcurrentSource, hpointSource⟩, hcurrentSource⟩]
    apply HasFDerivAt.comp_hasDerivAt _ _ hcoordinateDerivative
    apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
      _root_.mem_nhds_iff.mpr ⟨interior (extChartAt I point).target,
        subset_trans interior_subset (extChartAt_target_subset_range ..),
        isOpen_interior, hcoordinateTarget⟩
    rw [← (extChartAt I point).right_inv (interior_subset hcoordinateTarget)]
    exact hasFDerivWithinAt_tangentCoordChange ⟨hpointSource, hcurrentSource⟩
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' (interior_subset hcoordinateTarget)).comp
      hcoordinateContinuous, ?_⟩
  simp only [mfld_simps, curve,
    Function.comp_apply]
  change HasFDerivWithinAt
    ((extChartAt I current ∘ (extChartAt I point).symm) ∘
      coordinateCurve.compProj)
    (ContinuousLinearMap.toSpanSingleton ℝ (field current)) univ time
  exact hfinal.hasFDerivAt.hasFDerivWithinAt

set_option maxHeartbeats 5000000 in
omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_globalIntegralCurve_of_compact
    (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (point : M) :
    ∃ curve : ℝ → M, curve 0 = point ∧ IsMIntegralCurve curve field := by
  choose neighborhoods hneighborhoodsOpen hpointMem durations hdurations
      hlocalCurves using fun current =>
    exists_uniform_localIntegralCurves_near
      (I := I) field hfield current
  have hcover : (Set.univ : Set M) ⊆ ⋃ current, neighborhoods current := by
    intro current _
    exact Set.mem_iUnion.mpr ⟨current, hpointMem current⟩
  obtain ⟨centers, hfiniteCover⟩ :=
    isCompact_univ.elim_finite_subcover neighborhoods hneighborhoodsOpen hcover
  have hcenters : centers.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨current⟩ := (inferInstance : Nonempty M)
    have hmem := hfiniteCover (Set.mem_univ current)
    simp [hempty] at hmem
  obtain ⟨minimumCenter, hminimumCenter, hminimum⟩ :=
    centers.exists_min_image durations hcenters
  let uniformTime := durations minimumCenter
  have huniformTime : 0 < uniformTime := hdurations minimumCenter
  have hlocalUniform : ∀ initial : M, ∃ curve : ℝ → M,
      curve 0 = initial ∧
        IsMIntegralCurveOn curve field (Ioo (-uniformTime) uniformTime) := by
    intro initial
    have hinitialCover := hfiniteCover (Set.mem_univ initial)
    simp only [Set.mem_iUnion] at hinitialCover
    obtain ⟨center, hcenterMem, hinitial⟩ := hinitialCover
    obtain ⟨curve, hcurveZero, hcurve⟩ :=
      hlocalCurves center initial hinitial
    refine ⟨curve, hcurveZero, hcurve.mono ?_⟩
    exact Ioo_subset_Ioo (neg_le_neg (hminimum center hcenterMem))
      (hminimum center hcenterMem)
  exact exists_isMIntegralCurve_of_isMIntegralCurveOn hfield huniformTime
    hlocalUniform point

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def compactFieldFlow
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (initial : M) (time : ℝ) : M :=
  Classical.choose (exists_globalIntegralCurve_of_compact
    (I := I) field hfield initial) time

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_zero
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (initial : M) :
    compactFieldFlow (I := I) field hfield initial 0 = initial :=
  (Classical.choose_spec (exists_globalIntegralCurve_of_compact
    (I := I) field hfield initial)).1

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_isMIntegralCurve
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (initial : M) :
    IsMIntegralCurve (compactFieldFlow (I := I) field hfield initial) field :=
  (Classical.choose_spec (exists_globalIntegralCurve_of_compact
    (I := I) field hfield initial)).2

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_add
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (initial : M) (first second : ℝ) :
    compactFieldFlow (I := I) field hfield initial (first + second) =
      compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield initial second) first := by
  let shifted := compactFieldFlow (I := I) field hfield initial ∘ (· + second)
  let restarted := compactFieldFlow (I := I) field hfield
    (compactFieldFlow (I := I) field hfield initial second)
  have hshifted : IsMIntegralCurve shifted field :=
    (compactFieldFlow_isMIntegralCurve
      (I := I) field hfield initial).comp_add second
  have hrestarted : IsMIntegralCurve restarted field :=
    compactFieldFlow_isMIntegralCurve (I := I) field hfield _
  have hzero : shifted 0 = restarted 0 := by
    simp only [shifted, restarted, Function.comp_apply, zero_add,
      compactFieldFlow_zero]
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    hfield hshifted hrestarted hzero
  exact congrFun heq first

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_neg
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (initial : M) (time : ℝ) :
    compactFieldFlow (I := I) field hfield
      (compactFieldFlow (I := I) field hfield initial time) (-time) = initial := by
  rw [← compactFieldFlow_add]
  simpa only [neg_add_cancel] using compactFieldFlow_zero
    (I := I) field hfield initial

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_time_bijective
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (time : ℝ) :
    Function.Bijective (fun initial =>
      compactFieldFlow (I := I) field hfield initial time) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun final => compactFieldFlow (I := I) field hfield final (-time), ?_, ?_⟩
  · intro initial
    exact compactFieldFlow_neg (I := I) field hfield initial time
  · intro final
    simpa only [neg_neg] using compactFieldFlow_neg
      (I := I) field hfield final (-time)

set_option maxHeartbeats 5000000 in
omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_continuousAt_zero
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (point : M) :
    ContinuousAt (fun state : M × ℝ =>
      compactFieldFlow (I := I) field hfield state.1 state.2) (point, 0) := by
  letI : ContinuousSMul ℝ E := IsBoundedSMul.continuousSMul
  have hfieldAt : CMDiffAt 1 (T% field) point := hfield.contMDiffAt
  rw [contMDiffAt_iff] at hfieldAt
  obtain ⟨_, hcoordinateField⟩ := hfieldAt
  have hcoordinateFieldAt :=
    (hcoordinateField.contDiffAt
      (range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := I) (x := point)))).snd
  obtain ⟨epsilon, hepsilon, radius, initialRadius, lipschitzBound,
      derivativeBound, hinitialRadius, hpicardFamily⟩ :=
    IsPicardLindelof.of_contDiffAt_one hcoordinateFieldAt
  let hpicard := hpicardFamily (0 : ℝ)
  let center := extChartAt I point point
  obtain ⟨coordinateFlow, hcoordinateFlow, hcoordinateFlowContinuous⟩ :=
    hpicard.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hcenterInitial : center ∈ Metric.closedBall center initialRadius :=
    Metric.mem_closedBall_self hinitialRadius.le
  have hzeroTime : (0 : ℝ) ∈ Icc (-epsilon) epsilon :=
    ⟨by linarith [hepsilon], by linarith [hepsilon]⟩
  have hdomainMem : Metric.closedBall center initialRadius ×ˢ Icc (-epsilon) epsilon ∈
      𝓝 (center, (0 : ℝ)) := by
    rw [nhds_prod_eq, Filter.prod_mem_prod_iff]
    exact ⟨Metric.closedBall_mem_nhds center (by exact_mod_cast hinitialRadius),
      Icc_mem_nhds (by linarith [hepsilon]) (by linarith [hepsilon])⟩
  have hcoordinateFlowCenter : coordinateFlow (center, 0) = center :=
    (hcoordinateFlow center hcenterInitial).1
  have hcenterInterior : center ∈ interior (extChartAt I point).target :=
    (I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint
  have hcoordinateFlowContinuousAt : ContinuousAt coordinateFlow (center, 0) :=
    (hcoordinateFlowContinuous (center, 0) ⟨hcenterInitial,
      by simpa only [zero_sub, zero_add] using hzeroTime⟩).continuousAt
      (by simpa only [zero_sub, zero_add, center] using hdomainMem)
  have htargetPreimage : coordinateFlow ⁻¹' interior (extChartAt I point).target ∈
      𝓝 (center, (0 : ℝ)) := by
    apply hcoordinateFlowContinuousAt.preimage_mem_nhds
    apply isOpen_interior.mem_nhds
    simpa only [hcoordinateFlowCenter] using hcenterInterior
  rw [nhds_prod_eq, Filter.mem_prod_iff] at htargetPreimage
  obtain ⟨initialSet, hinitialSet, timeSet, htimeSet, htargetProduct⟩ :=
    htargetPreimage
  obtain ⟨initialBound, hinitialBound, hinitialBall⟩ :=
    Metric.mem_nhds_iff.mp hinitialSet
  obtain ⟨timeBound, htimeBound, htimeBall⟩ :=
    Metric.mem_nhds_iff.mp htimeSet
  let localInitialRadius := min initialBound (initialRadius : ℝ) / 2
  let localTime := min timeBound epsilon / 2
  have hlocalInitialRadius : 0 < localInitialRadius := by
    rw [show localInitialRadius = min initialBound (initialRadius : ℝ) / 2 from rfl]
    positivity
  have hlocalTime : 0 < localTime := by
    dsimp only [localTime]
    positivity
  let rawFlow : M × ℝ → M := fun state =>
    (extChartAt I point).symm (coordinateFlow (extChartAt I point state.1, state.2))
  have hrawFlowContinuous : ContinuousAt rawFlow (point, 0) := by
    have hfirst : ContinuousAt
        (fun state : M × ℝ => extChartAt I point state.1) (point, 0) := by
      exact @ContinuousAt.comp (M × ℝ) M E _ _ _
        (fun state => state.1) (point, 0) (extChartAt I point)
        (continuousAt_extChartAt' (mem_extChartAt_source point))
        continuousAt_fst
    have hinput : ContinuousAt
        (fun state : M × ℝ => (extChartAt I point state.1, state.2)) (point, 0) :=
      hfirst.prodMk continuousAt_snd
    have hcoordinate : ContinuousAt
        (fun state : M × ℝ => coordinateFlow
          (extChartAt I point state.1, state.2)) (point, 0) := by
      exact @ContinuousAt.comp (M × ℝ) (E × ℝ) E _ _ _
        (fun state => (extChartAt I point state.1, state.2)) (point, 0)
        coordinateFlow hcoordinateFlowContinuousAt hinput
    exact @ContinuousAt.comp (M × ℝ) E M _ _ _
      (fun state => coordinateFlow (extChartAt I point state.1, state.2))
      (point, 0) (extChartAt I point).symm
      (by simpa only [hcoordinateFlowCenter, center] using
        continuousAt_extChartAt_symm'' (interior_subset hcenterInterior))
      hcoordinate
  apply hrawFlowContinuous.congr_of_eventuallyEq
  have hsourceNeighborhood : (extChartAt I point).source ∈ 𝓝 point :=
    extChartAt_source_mem_nhds point
  have hinitialNeighborhood :
      (extChartAt I point) ⁻¹' Metric.ball center localInitialRadius ∈ 𝓝 point := by
    apply (continuousAt_extChartAt' (mem_extChartAt_source point)).preimage_mem_nhds
    exact Metric.ball_mem_nhds center hlocalInitialRadius
  have htimeNeighborhood : Ioo (-localTime) localTime ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hlocalTime]) (by linarith [hlocalTime])
  rw [nhds_prod_eq]
  change {state : M × ℝ |
    compactFieldFlow (I := I) field hfield state.1 state.2 = rawFlow state} ∈
      𝓝 point ×ˢ 𝓝 (0 : ℝ)
  rw [Filter.mem_prod_iff]
  refine ⟨(extChartAt I point).source ∩
      (extChartAt I point) ⁻¹' Metric.ball center localInitialRadius,
    Filter.inter_mem hsourceNeighborhood hinitialNeighborhood,
    Ioo (-localTime) localTime, htimeNeighborhood, ?_⟩
  rintro ⟨initial, time⟩ ⟨⟨hinitialSource, hinitialLocal⟩, htimeLocal⟩
  have hinitialOriginal : extChartAt I point initial ∈
      Metric.closedBall center initialRadius := by
    apply Metric.mem_closedBall.mpr
    have hlocalDistance := Metric.mem_ball.mp hinitialLocal
    dsimp only [localInitialRadius] at hlocalDistance
    refine (calc
      dist (extChartAt I point initial) center <
          min initialBound (initialRadius : ℝ) / 2 := hlocalDistance
      _ ≤ initialRadius := by
        have := min_le_right initialBound (initialRadius : ℝ)
        nlinarith [show (0 : ℝ) ≤ initialRadius by positivity]).le
  let localCurve : ℝ → M := fun current =>
    (extChartAt I point).symm
      (coordinateFlow (extChartAt I point initial, current))
  have hlocalCurveZero : localCurve 0 = initial := by
    dsimp only [localCurve]
    rw [(hcoordinateFlow (extChartAt I point initial) hinitialOriginal).1]
    exact (extChartAt I point).left_inv hinitialSource
  have hlocalCurveIntegral : IsMIntegralCurveOn localCurve field
      (Ioo (-localTime) localTime) := by
    intro current hcurrent
    have hcurrentOriginal : current ∈ Icc (-epsilon) epsilon := by
      constructor
      · have hcurrentLower := hcurrent.1
        dsimp only [localTime] at hcurrentLower
        have hbound := min_le_right timeBound epsilon
        linarith
      · have hcurrentUpper := hcurrent.2
        dsimp only [localTime] at hcurrentUpper
        have hbound := min_le_right timeBound epsilon
        linarith
    have hinitialSetMem : extChartAt I point initial ∈ initialSet := by
      apply hinitialBall
      have hdistance : dist _ center < min initialBound (initialRadius : ℝ) / 2 :=
        Metric.mem_ball.mp hinitialLocal
      exact hdistance.trans_le (by
        have := min_le_left initialBound (initialRadius : ℝ)
        linarith [hinitialBound])
    have hcurrentSetMem : current ∈ timeSet := by
      apply htimeBall
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |current| < localTime := by
        rw [abs_lt]
        exact hcurrent
      dsimp only [localTime] at habs
      simpa only [sub_zero] using habs.trans_le (by
        have := min_le_left timeBound epsilon
        linarith [htimeBound])
    have hcoordinateTarget : coordinateFlow
        (extChartAt I point initial, current) ∈
        interior (extChartAt I point).target :=
      htargetProduct ⟨hinitialSetMem, hcurrentSetMem⟩
    let currentPoint : M := (extChartAt I point).symm
      (coordinateFlow (extChartAt I point initial, current))
    have hcoordinateDerivative :=
      ((hcoordinateFlow (extChartAt I point initial) hinitialOriginal).2 current
        (by simpa only [zero_sub, zero_add] using hcurrentOriginal)).hasDerivAt
          (Icc_mem_nhds (by
            have hbound := min_le_right timeBound epsilon
            dsimp only [localTime] at hcurrent
            linarith [hcurrent.1]) (by
            have hbound := min_le_right timeBound epsilon
            dsimp only [localTime] at hcurrent
            linarith [hcurrent.2]))
    change HasDerivAt
      (fun time => coordinateFlow (extChartAt I point initial, time))
      (tangentCoordChange I currentPoint point currentPoint (field currentPoint))
      current at hcoordinateDerivative
    have hpointSource : currentPoint ∈ (extChartAt I point).source :=
      (extChartAt I point).map_target (interior_subset hcoordinateTarget)
    have hcurrentSource : currentPoint ∈ (extChartAt I currentPoint).source :=
      mem_extChartAt_source currentPoint
    have hcoordinateContinuous : ContinuousAt
        (fun time => coordinateFlow (extChartAt I point initial, time)) current :=
      hcoordinateDerivative.continuousAt
    have hfinal : HasDerivAt
        ((extChartAt I currentPoint ∘ (extChartAt I point).symm) ∘
          fun time => coordinateFlow (extChartAt I point initial, time))
        (field currentPoint) current := by
      set_option backward.isDefEq.respectTransparency false in
        rw [← tangentCoordChange_self (I := I) (x := currentPoint)
            (z := currentPoint) (v := field currentPoint) hcurrentSource,
          ← tangentCoordChange_comp (x := point)
            ⟨⟨hcurrentSource, hpointSource⟩, hcurrentSource⟩]
      apply HasFDerivAt.comp_hasDerivAt _ _ hcoordinateDerivative
      apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
        _root_.mem_nhds_iff.mpr ⟨interior (extChartAt I point).target,
          subset_trans interior_subset (extChartAt_target_subset_range ..),
          isOpen_interior, hcoordinateTarget⟩
      rw [← (extChartAt I point).right_inv (interior_subset hcoordinateTarget)]
      exact hasFDerivWithinAt_tangentCoordChange ⟨hpointSource, hcurrentSource⟩
    apply HasMFDerivAt.hasMFDerivWithinAt
    refine ⟨@ContinuousAt.comp ℝ E M _ _ _
      (fun time => coordinateFlow (extChartAt I point initial, time)) current
      (extChartAt I point).symm
      (continuousAt_extChartAt_symm'' (interior_subset hcoordinateTarget))
      hcoordinateContinuous, ?_⟩
    simp only [mfld_simps, localCurve, Function.comp_apply]
    change HasFDerivWithinAt
      ((extChartAt I currentPoint ∘ (extChartAt I point).symm) ∘
        fun time => coordinateFlow (extChartAt I point initial, time))
      (ContinuousLinearMap.toSpanSingleton ℝ (field currentPoint)) univ current
    exact hfinal.hasFDerivAt.hasFDerivWithinAt
  have hglobalIntegral :=
    (compactFieldFlow_isMIntegralCurve (I := I) field hfield initial).isMIntegralCurveOn
      (Ioo (-localTime) localTime)
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-localTime) localTime by
      exact ⟨by linarith [hlocalTime], by linarith [hlocalTime]⟩)
    hfield hglobalIntegral hlocalCurveIntegral (by
      rw [compactFieldFlow_zero]
      exact hlocalCurveZero.symm)
  simpa only [rawFlow, localCurve, Prod.fst, Prod.snd, Set.mem_setOf_eq] using heq htimeLocal
set_option maxHeartbeats 6000000 in
omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_compactFieldFlow_continuousOn_near_zero
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (point : M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      ∃ localTime : ℝ, 0 < localTime ∧
        ContinuousOn (fun state : M × ℝ =>
          compactFieldFlow (I := I) field hfield state.1 state.2)
          (neighborhood ×ˢ Ioo (-localTime) localTime) := by
  letI : ContinuousSMul ℝ E := IsBoundedSMul.continuousSMul
  have hfieldAt : CMDiffAt 1 (T% field) point := hfield.contMDiffAt
  rw [contMDiffAt_iff] at hfieldAt
  obtain ⟨_, hcoordinateField⟩ := hfieldAt
  have hcoordinateFieldAt :=
    (hcoordinateField.contDiffAt
      (range_mem_nhds_isInteriorPoint
        (BoundarylessManifold.isInteriorPoint (I := I) (x := point)))).snd
  obtain ⟨epsilon, hepsilon, radius, initialRadius, lipschitzBound,
      derivativeBound, hinitialRadius, hpicardFamily⟩ :=
    IsPicardLindelof.of_contDiffAt_one hcoordinateFieldAt
  let hpicard := hpicardFamily (0 : ℝ)
  let center := extChartAt I point point
  obtain ⟨coordinateFlow, hcoordinateFlow, hcoordinateFlowContinuous⟩ :=
    hpicard.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hcenterInitial : center ∈ Metric.closedBall center initialRadius :=
    Metric.mem_closedBall_self hinitialRadius.le
  have hzeroTime : (0 : ℝ) ∈ Icc (-epsilon) epsilon :=
    ⟨by linarith [hepsilon], by linarith [hepsilon]⟩
  have hdomainMem : Metric.closedBall center initialRadius ×ˢ Icc (-epsilon) epsilon ∈
      𝓝 (center, (0 : ℝ)) := by
    rw [nhds_prod_eq, Filter.prod_mem_prod_iff]
    exact ⟨Metric.closedBall_mem_nhds center (by exact_mod_cast hinitialRadius),
      Icc_mem_nhds (by linarith [hepsilon]) (by linarith [hepsilon])⟩
  have hcoordinateFlowCenter : coordinateFlow (center, 0) = center :=
    (hcoordinateFlow center hcenterInitial).1
  have hcenterInterior : center ∈ interior (extChartAt I point).target :=
    (I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint
  have hcoordinateFlowContinuousAt : ContinuousAt coordinateFlow (center, 0) :=
    (hcoordinateFlowContinuous (center, 0) ⟨hcenterInitial,
      by simpa only [zero_sub, zero_add] using hzeroTime⟩).continuousAt
      (by simpa only [zero_sub, zero_add, center] using hdomainMem)
  have htargetPreimage : coordinateFlow ⁻¹' interior (extChartAt I point).target ∈
      𝓝 (center, (0 : ℝ)) := by
    apply hcoordinateFlowContinuousAt.preimage_mem_nhds
    apply isOpen_interior.mem_nhds
    simpa only [hcoordinateFlowCenter] using hcenterInterior
  rw [nhds_prod_eq, Filter.mem_prod_iff] at htargetPreimage
  obtain ⟨initialSet, hinitialSet, timeSet, htimeSet, htargetProduct⟩ :=
    htargetPreimage
  obtain ⟨initialBound, hinitialBound, hinitialBall⟩ :=
    Metric.mem_nhds_iff.mp hinitialSet
  obtain ⟨timeBound, htimeBound, htimeBall⟩ :=
    Metric.mem_nhds_iff.mp htimeSet
  let localInitialRadius := min initialBound (initialRadius : ℝ) / 2
  let localTime := min timeBound epsilon / 2
  have hlocalInitialRadius : 0 < localInitialRadius := by
    rw [show localInitialRadius = min initialBound (initialRadius : ℝ) / 2 from rfl]
    positivity
  have hlocalTime : 0 < localTime := by
    dsimp only [localTime]
    positivity
  let rawFlow : M × ℝ → M := fun state =>
    (extChartAt I point).symm (coordinateFlow (extChartAt I point state.1, state.2))
  let neighborhood : Set M := (extChartAt I point).source ∩
    (extChartAt I point) ⁻¹' Metric.ball center localInitialRadius
  have hneighborhoodOpen : IsOpen neighborhood :=
    isOpen_extChartAt_preimage' point isOpen_ball
  have hpointNeighborhood : point ∈ neighborhood := by
    refine ⟨mem_extChartAt_source point, ?_⟩
    exact Metric.mem_ball_self hlocalInitialRadius
  have hflowEq : Set.EqOn (fun state : M × ℝ =>
      compactFieldFlow (I := I) field hfield state.1 state.2) rawFlow
      (neighborhood ×ˢ Ioo (-localTime) localTime) := by
    rintro ⟨initial, time⟩ ⟨⟨hinitialSource, hinitialLocal⟩, htimeLocal⟩
    have hinitialOriginal : extChartAt I point initial ∈
        Metric.closedBall center initialRadius := by
      apply Metric.mem_closedBall.mpr
      have hlocalDistance := Metric.mem_ball.mp hinitialLocal
      dsimp only [localInitialRadius] at hlocalDistance
      refine (calc
        dist (extChartAt I point initial) center <
            min initialBound (initialRadius : ℝ) / 2 := hlocalDistance
        _ ≤ initialRadius := by
          have := min_le_right initialBound (initialRadius : ℝ)
          nlinarith [show (0 : ℝ) ≤ initialRadius by positivity]).le
    let localCurve : ℝ → M := fun current =>
      (extChartAt I point).symm
        (coordinateFlow (extChartAt I point initial, current))
    have hlocalCurveZero : localCurve 0 = initial := by
      dsimp only [localCurve]
      rw [(hcoordinateFlow (extChartAt I point initial) hinitialOriginal).1]
      exact (extChartAt I point).left_inv hinitialSource
    have hlocalCurveIntegral : IsMIntegralCurveOn localCurve field
        (Ioo (-localTime) localTime) := by
      intro current hcurrent
      have hcurrentOriginal : current ∈ Icc (-epsilon) epsilon := by
        constructor
        · have hcurrentLower := hcurrent.1
          dsimp only [localTime] at hcurrentLower
          have hbound := min_le_right timeBound epsilon
          linarith
        · have hcurrentUpper := hcurrent.2
          dsimp only [localTime] at hcurrentUpper
          have hbound := min_le_right timeBound epsilon
          linarith
      have hinitialSetMem : extChartAt I point initial ∈ initialSet := by
        apply hinitialBall
        have hdistance : dist _ center < min initialBound (initialRadius : ℝ) / 2 :=
        Metric.mem_ball.mp hinitialLocal
        exact hdistance.trans_le (by
          have := min_le_left initialBound (initialRadius : ℝ)
          linarith [hinitialBound])
      have hcurrentSetMem : current ∈ timeSet := by
        apply htimeBall
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |current| < localTime := by
          rw [abs_lt]
          exact hcurrent
        dsimp only [localTime] at habs
        simpa only [sub_zero] using habs.trans_le (by
          have := min_le_left timeBound epsilon
          linarith [htimeBound])
      have hcoordinateTarget : coordinateFlow
          (extChartAt I point initial, current) ∈
          interior (extChartAt I point).target :=
        htargetProduct ⟨hinitialSetMem, hcurrentSetMem⟩
      let currentPoint : M := (extChartAt I point).symm
        (coordinateFlow (extChartAt I point initial, current))
      have hcoordinateDerivative :=
        ((hcoordinateFlow (extChartAt I point initial) hinitialOriginal).2 current
          (by simpa only [zero_sub, zero_add] using hcurrentOriginal)).hasDerivAt
            (Icc_mem_nhds (by
              have hbound := min_le_right timeBound epsilon
              dsimp only [localTime] at hcurrent
              linarith [hcurrent.1]) (by
              have hbound := min_le_right timeBound epsilon
              dsimp only [localTime] at hcurrent
              linarith [hcurrent.2]))
      change HasDerivAt
        (fun time => coordinateFlow (extChartAt I point initial, time))
        (tangentCoordChange I currentPoint point currentPoint (field currentPoint))
        current at hcoordinateDerivative
      have hpointSource : currentPoint ∈ (extChartAt I point).source :=
        (extChartAt I point).map_target (interior_subset hcoordinateTarget)
      have hcurrentSource : currentPoint ∈ (extChartAt I currentPoint).source :=
        mem_extChartAt_source currentPoint
      have hcoordinateContinuous : ContinuousAt
          (fun time => coordinateFlow (extChartAt I point initial, time)) current :=
        hcoordinateDerivative.continuousAt
      have hfinal : HasDerivAt
          ((extChartAt I currentPoint ∘ (extChartAt I point).symm) ∘
            fun time => coordinateFlow (extChartAt I point initial, time))
          (field currentPoint) current := by
        set_option backward.isDefEq.respectTransparency false in
          rw [← tangentCoordChange_self (I := I) (x := currentPoint)
              (z := currentPoint) (v := field currentPoint) hcurrentSource,
            ← tangentCoordChange_comp (x := point)
              ⟨⟨hcurrentSource, hpointSource⟩, hcurrentSource⟩]
        apply HasFDerivAt.comp_hasDerivAt _ _ hcoordinateDerivative
        apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
          _root_.mem_nhds_iff.mpr ⟨interior (extChartAt I point).target,
            subset_trans interior_subset (extChartAt_target_subset_range ..),
            isOpen_interior, hcoordinateTarget⟩
        rw [← (extChartAt I point).right_inv (interior_subset hcoordinateTarget)]
        exact hasFDerivWithinAt_tangentCoordChange ⟨hpointSource, hcurrentSource⟩
      apply HasMFDerivAt.hasMFDerivWithinAt
      refine ⟨@ContinuousAt.comp ℝ E M _ _ _
        (fun time => coordinateFlow (extChartAt I point initial, time)) current
        (extChartAt I point).symm
        (continuousAt_extChartAt_symm'' (interior_subset hcoordinateTarget))
        hcoordinateContinuous, ?_⟩
      simp only [mfld_simps, localCurve, Function.comp_apply]
      change HasFDerivWithinAt
        ((extChartAt I currentPoint ∘ (extChartAt I point).symm) ∘
          fun time => coordinateFlow (extChartAt I point initial, time))
        (ContinuousLinearMap.toSpanSingleton ℝ (field currentPoint)) univ current
      exact hfinal.hasFDerivAt.hasFDerivWithinAt
    have hglobalIntegral :=
      (compactFieldFlow_isMIntegralCurve (I := I) field hfield initial).isMIntegralCurveOn
        (Ioo (-localTime) localTime)
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show (0 : ℝ) ∈ Ioo (-localTime) localTime by
        exact ⟨by linarith [hlocalTime], by linarith [hlocalTime]⟩)
      hfield hglobalIntegral hlocalCurveIntegral (by
        rw [compactFieldFlow_zero]
        exact hlocalCurveZero.symm)
    simpa only [rawFlow, localCurve, Prod.fst, Prod.snd, Set.mem_setOf_eq] using heq htimeLocal
  let coordinateInput : M × ℝ → E × ℝ := fun state =>
    (extChartAt I point state.1, state.2)
  have hinputContinuous : ContinuousOn coordinateInput
      (neighborhood ×ˢ Ioo (-localTime) localTime) := by
    have hfirst : ContinuousOn (fun state : M × ℝ =>
        extChartAt I point state.1)
        (neighborhood ×ˢ Ioo (-localTime) localTime) := by
      apply (continuousOn_extChartAt point).comp continuousOn_fst
      intro state hstate
      exact hstate.1.1
    exact hfirst.prodMk continuousOn_snd
  have hinputMaps : Set.MapsTo coordinateInput
      (neighborhood ×ˢ Ioo (-localTime) localTime)
      (Metric.closedBall center initialRadius ×ˢ Icc (0 - epsilon) (0 + epsilon)) := by
    rintro ⟨initial, time⟩ ⟨⟨hinitialSource, hinitialLocal⟩, htimeLocal⟩
    change extChartAt I point initial ∈ Metric.ball center localInitialRadius at hinitialLocal
    constructor
    · apply Metric.mem_closedBall.mpr
      change dist (extChartAt I point initial) center ≤ (initialRadius : ℝ)
      refine ((Metric.mem_ball.mp hinitialLocal).trans_le ?_).le
      rw [show localInitialRadius = min initialBound (initialRadius : ℝ) / 2 from rfl]
      have hbound := min_le_right initialBound (initialRadius : ℝ)
      nlinarith [show (0 : ℝ) ≤ initialRadius by positivity]
    · constructor
      · have hbound := min_le_right timeBound epsilon
        dsimp only [localTime] at htimeLocal
        linarith [htimeLocal.1]
      · have hbound := min_le_right timeBound epsilon
        dsimp only [localTime] at htimeLocal
        linarith [htimeLocal.2]
  have hcoordinateMaps : Set.MapsTo (coordinateFlow ∘ coordinateInput)
      (neighborhood ×ˢ Ioo (-localTime) localTime)
      (extChartAt I point).target := by
    rintro ⟨initial, time⟩ ⟨⟨hinitialSource, hinitialLocal⟩, htimeLocal⟩
    apply interior_subset
    apply htargetProduct
    constructor
    · apply hinitialBall
      refine (show dist _ center < min initialBound (initialRadius : ℝ) / 2 from
        Metric.mem_ball.mp hinitialLocal).trans_le ?_
      have hbound := min_le_left initialBound (initialRadius : ℝ)
      nlinarith [hinitialBound]
    · apply htimeBall
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have habs : |time| < localTime := by
        rw [abs_lt]
        exact htimeLocal
      dsimp only [localTime] at habs
      exact habs.trans_le (by
        have hbound := min_le_left timeBound epsilon
        linarith [htimeBound])
  have hcoordinateContinuous : ContinuousOn (coordinateFlow ∘ coordinateInput)
      (neighborhood ×ˢ Ioo (-localTime) localTime) :=
    hcoordinateFlowContinuous.comp hinputContinuous hinputMaps
  have hrawContinuous : ContinuousOn rawFlow
      (neighborhood ×ˢ Ioo (-localTime) localTime) := by
    have hcomposition := (continuousOn_extChartAt_symm point).comp
      hcoordinateContinuous hcoordinateMaps
    simpa only [rawFlow, coordinateInput, Function.comp_def] using hcomposition
  refine ⟨neighborhood, hneighborhoodOpen, hpointNeighborhood, localTime,
    hlocalTime, ?_⟩
  exact hrawContinuous.congr hflowEq


set_option maxHeartbeats 7000000 in
omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_compactFieldFlow_continuousOn_uniform_zero
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field)) :
    ∃ uniformTime : ℝ, 0 < uniformTime ∧
      ContinuousOn (fun state : M × ℝ =>
        compactFieldFlow (I := I) field hfield state.1 state.2)
        ((Set.univ : Set M) ×ˢ Ioo (-uniformTime) uniformTime) := by
  choose neighborhoods hneighborhoodsOpen hpointMem durations hdurations
      hcontinuous using fun point =>
    exists_compactFieldFlow_continuousOn_near_zero
      (I := I) field hfield point
  have hcover : (Set.univ : Set M) ⊆ ⋃ point, neighborhoods point := by
    intro point _
    exact Set.mem_iUnion.mpr ⟨point, hpointMem point⟩
  obtain ⟨centers, hfiniteCover⟩ :=
    isCompact_univ.elim_finite_subcover neighborhoods hneighborhoodsOpen hcover
  have hcenters : centers.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨point⟩ := (inferInstance : Nonempty M)
    have hmem := hfiniteCover (Set.mem_univ point)
    simp [hempty] at hmem
  obtain ⟨minimumCenter, hminimumCenter, hminimum⟩ :=
    centers.exists_min_image durations hcenters
  let uniformTime := durations minimumCenter
  have huniformTime : 0 < uniformTime := hdurations minimumCenter
  refine ⟨uniformTime, huniformTime, ?_⟩
  intro state hstate
  have hpointCover := hfiniteCover (Set.mem_univ state.1)
  simp only [Set.mem_iUnion] at hpointCover
  obtain ⟨center, hcenterMem, hpointLocal⟩ := hpointCover
  have htimeLocal : state.2 ∈ Ioo (-durations center) (durations center) := by
    exact ⟨lt_of_le_of_lt (neg_le_neg (hminimum center hcenterMem)) hstate.2.1,
      hstate.2.2.trans_le (hminimum center hcenterMem)⟩
  have hlocalMem : state ∈ neighborhoods center ×ˢ
      Ioo (-durations center) (durations center) := ⟨hpointLocal, htimeLocal⟩
  exact ((hcontinuous center) state hlocalMem).continuousAt
    ((hneighborhoodsOpen center).prod isOpen_Ioo |>.mem_nhds hlocalMem)
    |>.continuousWithinAt
set_option maxHeartbeats 2000000 in
omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_continuous_time
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (time : ℝ) :
    Continuous (fun initial : M =>
      compactFieldFlow (I := I) field hfield initial time) := by
  obtain ⟨uniformTime, huniformTime, hcontinuous⟩ :=
    exists_compactFieldFlow_continuousOn_uniform_zero
      (I := I) field hfield
  obtain ⟨steps, hsteps⟩ := exists_nat_gt (|time| / uniformTime)
  have hstepsReal : 0 < (steps : ℝ) :=
    (div_nonneg (abs_nonneg time) huniformTime.le).trans_lt hsteps
  have hstepsPos : 0 < steps := by exact_mod_cast hstepsReal
  let smallTime := time / (steps : ℝ)
  have hsmallTime : smallTime ∈ Ioo (-uniformTime) uniformTime := by
    rw [mem_Ioo, ← abs_lt]
    dsimp only [smallTime]
    rw [abs_div, abs_of_pos hstepsReal]
    apply (div_lt_iff₀ hstepsReal).2
    have hbound := (div_lt_iff₀ huniformTime).1 hsteps
    simpa only [mul_comm] using hbound
  have hsmallContinuous : Continuous (fun initial : M =>
      compactFieldFlow (I := I) field hfield initial smallTime) := by
    rw [continuous_iff_continuousAt]
    intro initial
    have hjoint : ContinuousAt (fun state : M × ℝ =>
        compactFieldFlow (I := I) field hfield state.1 state.2)
        (initial, smallTime) :=
      (hcontinuous (initial, smallTime) ⟨mem_univ initial, hsmallTime⟩).continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ initial, hsmallTime⟩)
    have hpair : ContinuousAt (fun current : M => (current, smallTime)) initial :=
      (continuousAt_id : ContinuousAt (fun current : M => current) initial).prodMk
        continuousAt_const
    simpa only [Function.comp_def] using
      ContinuousAt.comp (f := fun current : M => (current, smallTime)) hjoint hpair
  let smallMap : M → M := fun initial =>
    compactFieldFlow (I := I) field hfield initial smallTime
  have hiterate : ∀ (count : ℕ) (initial : M),
      smallMap^[count] initial =
        compactFieldFlow (I := I) field hfield initial
          ((count : ℝ) * smallTime) := by
    intro count
    induction count with
    | zero =>
        intro initial
        simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul,
          compactFieldFlow_zero]
    | succ count hcount =>
        intro initial
        rw [Function.iterate_succ_apply', hcount]
        dsimp only [smallMap]
        rw [← compactFieldFlow_add]
        congr 1
        push_cast
        ring
  have htime : (steps : ℝ) * smallTime = time := by
    dsimp only [smallTime]
    field_simp [hstepsReal.ne']
  have hfunction : (fun initial : M =>
      compactFieldFlow (I := I) field hfield initial time) =
        smallMap^[steps] := by
    funext initial
    rw [hiterate, htime]
  rw [hfunction]
  exact hsmallContinuous.iterate steps

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_continuous
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field)) :
    Continuous (fun state : M × ℝ =>
      compactFieldFlow (I := I) field hfield state.1 state.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨point, time⟩
  obtain ⟨uniformTime, huniformTime, hcontinuous⟩ :=
    exists_compactFieldFlow_continuousOn_uniform_zero
      (I := I) field hfield
  have hzero : (0 : ℝ) ∈ Ioo (-uniformTime) uniformTime :=
    ⟨by linarith, by linarith⟩
  have hnearZero : ContinuousAt (fun state : M × ℝ =>
      compactFieldFlow (I := I) field hfield state.1 state.2) (point, 0) :=
    (hcontinuous (point, 0) ⟨mem_univ point, hzero⟩).continuousAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ point, hzero⟩)
  have hshift : ContinuousAt (fun state : M × ℝ =>
      (state.1, state.2 - time)) (point, time) :=
    continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const)
  have hnearShift : ContinuousAt (fun state : M × ℝ =>
      compactFieldFlow (I := I) field hfield state.1 (state.2 - time))
      (point, time) := by
    simpa only [Function.comp_def] using
      hnearZero.comp_of_eq hshift (by simp only [sub_self])
  have htimeContinuous := compactFieldFlow_continuous_time
    (I := I) field hfield time
  have hcomposition : ContinuousAt (fun state : M × ℝ =>
      compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield state.1 (state.2 - time)) time)
      (point, time) :=
    htimeContinuous.continuousAt.comp hnearShift
  convert hcomposition using 1
  funext state
  rw [← compactFieldFlow_add]
  congr 1
  ring

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def compactFieldFlowHomeomorph
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (time : ℝ) : M ≃ₜ M where
  toFun initial := compactFieldFlow (I := I) field hfield initial time
  invFun final := compactFieldFlow (I := I) field hfield final (-time)
  left_inv initial := compactFieldFlow_neg (I := I) field hfield initial time
  right_inv final := by
    simpa only [neg_neg] using
      compactFieldFlow_neg (I := I) field hfield final (-time)
  continuous_toFun := compactFieldFlow_continuous_time
    (I := I) field hfield time
  continuous_invFun := compactFieldFlow_continuous_time
    (I := I) field hfield (-time)
omit [CompleteSpace E] [Nonempty M] in
theorem dist_expMap_le_norm (p : M) (tangent : TangentSpace I p) :
    dist p (expMap (I := I) (M := M) p tangent) ≤ ‖tangent‖ := by
  by_cases htangent : tangent = 0
  · subst tangent
    simp only [expMap_zero, dist_self, norm_zero, le_refl]
  · have hnorm : 0 < ‖tangent‖ := norm_pos_iff.mpr htangent
    let direction : TangentSpace I p := ‖tangent‖⁻¹ • tangent
    have hdirection : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
      exact inv_mul_cancel₀ hnorm.ne'
    have hscale : ‖tangent‖ • direction = tangent := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hexp : expMap (I := I) (M := M) p tangent =
        geodesic (I := I) (M := M) p direction ‖tangent‖ := by
      calc
        expMap (I := I) (M := M) p tangent =
            expMap (I := I) (M := M) p (‖tangent‖ • direction) :=
          congrArg (expMap (I := I) (M := M) p) hscale.symm
        _ = geodesic (I := I) (M := M) p direction ‖tangent‖ :=
          expMap_smul (I := I) (M := M) p direction ‖tangent‖
    calc
      dist p (expMap (I := I) (M := M) p tangent) =
          dist p (geodesic (I := I) (M := M) p direction ‖tangent‖) := by
        rw [hexp]
      _ ≤ ‖tangent‖ := dist_geodesic_le_time
        (I := I) (M := M) p direction hdirection hnorm.le

omit [Nonempty M] in
theorem eventually_dist_expMap_inverse_lt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p q : M) (tangent : TangentSpace I p)
    (htangentEndpoint : expMap (I := I) (M := M) p tangent = q)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent))
    (htangentNorm : 0 < ‖tangent‖)
    (endpointDirection : TangentSpace I q)
    (coordinateCurve : ℝ → E)
    (hcoordinateCurveZero : coordinateCurve 0 = extChartAt I q q)
    (hcoordinateCurveDerivative : HasDerivAt coordinateCurve
      ((trivializationAt E (TangentSpace I) q) ⟨q, endpointDirection⟩).2 0)
    (hpairing : inner ℝ endpointDirection
      (htangentEndpoint ▸ curveVelocity (I := I)
        (geodesic (I := I) (M := M) p tangent) 1) < 0) :
    ∀ᶠ time in 𝓝[>] (0 : ℝ),
      dist p ((extChartAt I q).symm (coordinateCurve time)) < ‖tangent‖ := by
  obtain ⟨variation, direction, hvariationZero, hdecrease, _, hdirection,
      hendpoint⟩ :=
    exists_expMap_inverse_variation_of_hasDerivAt
      (I := I) (M := M) p q tangent htangentEndpoint hinjective
        endpointDirection coordinateCurve hcoordinateCurveZero
        hcoordinateCurveDerivative
  have hdirectionPairing : inner ℝ direction tangent =
      inner ℝ endpointDirection
        (htangentEndpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) 1) :=
    inner_direction_tangent_eq_of_expMapTangentMap_eq
      (I := I) (M := M) cov htor hmet p q tangent direction
        htangentEndpoint endpointDirection hdirection
  have hderivativeNegative :
      inner ℝ tangent direction + inner ℝ direction tangent < 0 := by
    rw [show inner ℝ tangent direction = inner ℝ direction tangent by
      exact real_inner_comm direction tangent, hdirectionPairing]
    linarith
  have hshort := hdecrease hderivativeNegative
  have hendpointRight : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      expMap (I := I) (M := M) p (variation time) =
        (extChartAt I q).symm (coordinateCurve time) :=
    hendpoint.filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  filter_upwards [hshort, hendpointRight] with time hshortTime hendpointTime
  have hnormLt : ‖variation time‖ < ‖tangent‖ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hshortTime
    exact (sq_lt_sq₀ (norm_nonneg _) htangentNorm.le).mp hshortTime
  calc
    dist p ((extChartAt I q).symm (coordinateCurve time)) =
        dist p (expMap (I := I) (M := M) p (variation time)) := by
      rw [hendpointTime]
    _ ≤ ‖variation time‖ := dist_expMap_le_norm
      (I := I) (M := M) p (variation time)
    _ < ‖tangent‖ := hnormLt

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_backward_coordinate_hasDerivAt
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (point : M) :
    HasDerivAt (fun time : ℝ =>
      extChartAt I point
        (compactFieldFlow (I := I) field hfield point (-time)))
      ((trivializationAt E (TangentSpace I) point) ⟨point, -field point⟩).2 0 := by
  have hcoordinate :=
    ((compactFieldFlow_isMIntegralCurve (I := I) field hfield point)
      |>.isMIntegralCurveAt 0 |>.eventually_hasDerivAt).self_of_nhds
  have hcoordinateZero : HasDerivAt
      ((extChartAt I point) ∘
        compactFieldFlow (I := I) field hfield point)
      (field point) 0 := by
    rw [compactFieldFlow_zero] at hcoordinate
    set_option backward.isDefEq.respectTransparency false in
      simpa only [compactFieldFlow_zero,
        tangentCoordChange_self (mem_extChartAt_source point)] using hcoordinate
  have hcoordinateNeg : HasDerivAt
      ((extChartAt I point) ∘
        compactFieldFlow (I := I) field hfield point)
      (field point) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hcoordinateZero
  have hbackward := hcoordinateNeg.scomp 0
    (hasDerivAt_neg (𝕜 := ℝ) (x := 0))
  have htrivialization :
      ((trivializationAt E (TangentSpace I) point) ⟨point, -field point⟩).2 =
        -field point := by
    change tangentCoordChange I point point point (-field point) = -field point
    exact tangentCoordChange_self (mem_extChartAt_source point)
  rw [htrivialization, ← neg_one_smul ℝ (field point)]
  apply hbackward.congr_of_eventuallyEq
  filter_upwards [] with time
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [IsManifold I ∞ M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem totalSpace_transport_snd_eq
    {first second : TangentBundle I M} (heq : first = second) :
    (congrArg Bundle.TotalSpace.proj heq) ▸ first.2 = second.2 := by
  cases heq
  rfl

omit [CompleteSpace E] [Nonempty M] in
theorem exists_reversed_minimizing_subsegment
    (pole point : M) (direction : TangentSpace I point)
    (hdirection : MinimizingDirectionTo (I := I) pole point direction)
    (delta : ℝ) (hdelta : 0 < delta)
    (hdeltaLe : delta ≤ dist point pole) :
    ∃ (base : M) (tangent : TangentSpace I base),
      ‖tangent‖ = delta ∧
      ∃ hendpoint : expMap (I := I) (M := M) base tangent = point,
        hendpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) base tangent) 1 =
            (-delta) • direction ∧
        dist base pole = dist point pole - delta := by
  let initial : TangentBundle I M := ⟨point, direction⟩
  let state := globalGeodesicOrbit (I := I) (M := M) initial delta
  let base : M := state.1
  let tangent : TangentSpace I base := (-delta) • state.2
  have hstateNorm : ‖state.2‖ = 1 := by
    exact (globalGeodesicOrbit_snd_norm
      (I := I) (M := M) initial delta).trans hdirection.1
  have htangentNorm : ‖tangent‖ = delta := by
    dsimp only [tangent]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hdelta, hstateNorm,
      mul_one]
  let reversedInitial : TangentBundle I M := ⟨base, tangent⟩
  have hreversedInitial : reversedInitial =
      Submission.GeodesicFlow.fiberScale I (-delta) state := rfl
  have hscale := globalGeodesicOrbit_scale
    (I := I) (M := M) state (-delta) 1
  have hadd := globalGeodesicOrbit_add
    (I := I) (M := M) initial delta (-delta)
  have hstateBack : globalGeodesicOrbit (I := I) (M := M) state (-delta) =
      initial := by
    rw [show state = globalGeodesicOrbit
      (I := I) (M := M) initial delta from rfl, hadd]
    simpa only [neg_add_cancel] using
      globalGeodesicOrbit_initial (I := I) (M := M) initial
  have hreversedEnd : globalGeodesicOrbit (I := I) (M := M) reversedInitial 1 =
      Submission.GeodesicFlow.fiberScale I (-delta) initial := by
    rw [hreversedInitial, hscale, one_mul, hstateBack]
  let hbaseEnd :
      (globalGeodesicOrbit (I := I) (M := M) reversedInitial 1).1 = point :=
    congrArg Bundle.TotalSpace.proj hreversedEnd
  have hendpoint : expMap (I := I) (M := M) base tangent = point := by
    change (globalGeodesicOrbit (I := I) (M := M) reversedInitial 1).1 = point
    exact hbaseEnd
  have hterminalBase : hbaseEnd ▸ curveVelocity (I := I)
      (geodesic (I := I) (M := M) base tangent) 1 =
        (-delta) • direction := by
    have hvelocity := globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) reversedInitial 1
    change hbaseEnd ▸ curveVelocity (I := I)
      (fun current =>
        (globalGeodesicOrbit (I := I) (M := M) reversedInitial current).1) 1 = _
    rw [← hvelocity]
    change hbaseEnd ▸
      (globalGeodesicOrbit (I := I) (M := M) reversedInitial 1).2 = _
    exact totalSpace_transport_snd_eq hreversedEnd
  have hterminal : hendpoint ▸ curveVelocity (I := I)
      (geodesic (I := I) (M := M) base tangent) 1 =
        (-delta) • direction := by
    rw [show hendpoint = hbaseEnd from Subsingleton.elim _ _]
    exact hterminalBase
  have hradial : RadialMinimizesTo
      (I := I) (M := M) point direction (dist point pole) := by
    apply radialMinimizesTo_of_endpointDistance
      (I := I) (M := M) (time := dist point pole)
        point direction hdirection.1 (dist_nonneg)
    rw [← expMap_smul, hdirection.2]
  have hbase : base = geodesic
      (I := I) (M := M) point direction delta := rfl
  have hpole : pole = geodesic
      (I := I) (M := M) point direction (dist point pole) := by
    rw [← expMap_smul, hdirection.2]
  have hbasePole : dist base pole = dist point pole - delta := by
    calc
      dist base pole = dist
          (geodesic (I := I) (M := M) point direction delta)
          (geodesic (I := I) (M := M) point direction (dist point pole)) := by
        exact congrArg₂ dist hbase hpole
      _ = dist point pole - delta :=
        dist_geodesic_eq_time_sub_of_radialMinimizesTo
          (I := I) (M := M) point direction hdirection.1 hradial
            hdelta.le hdeltaLe le_rfl
  exact ⟨base, tangent, htangentNorm, hendpoint, hterminal, hbasePole⟩

set_option maxHeartbeats 3000000 in
theorem eventually_dist_compactFieldFlow_neg_lt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole point : M) (hpoint : point ≠ pole)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (hdecrease : IsStrictlyDecreasingDirection
      (I := I) pole point (field point)) :
    ∀ᶠ time in 𝓝[>] (0 : ℝ),
      dist (compactFieldFlow (I := I) field hfield point (-time)) pole <
        dist point pole := by
  obtain ⟨direction, hdirection⟩ :=
    minimizingDirectionTo_nonempty (I := I) hpoint
  let delta := min (dist point pole) (Real.pi / 2) / 2
  have hdistance : 0 < dist point pole := dist_pos.mpr hpoint
  have hpiHalf : 0 < Real.pi / 2 := by positivity
  have hdelta : 0 < delta := by
    dsimp only [delta]
    positivity
  have hdeltaLe : delta ≤ dist point pole := by
    dsimp only [delta]
    nlinarith [min_le_left (dist point pole) (Real.pi / 2)]
  have hdeltaLtPi : delta < Real.pi / 2 := by
    dsimp only [delta]
    nlinarith [min_le_right (dist point pole) (Real.pi / 2)]
  obtain ⟨base, tangent, htangentNorm, hendpoint, hterminal, hbasePole⟩ :=
    exists_reversed_minimizing_subsegment
      (I := I) (M := M) pole point direction hdirection delta hdelta hdeltaLe
  let reverseDirection : TangentSpace I base := delta⁻¹ • tangent
  have hreverseDirection : ‖reverseDirection‖ = 1 := by
    dsimp only [reverseDirection]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdelta),
      htangentNorm]
    exact inv_mul_cancel₀ hdelta.ne'
  have hreverseScale : delta • reverseDirection = tangent := by
    dsimp only [reverseDirection]
    rw [smul_smul, mul_inv_cancel₀ hdelta.ne', one_smul]
  have hinjective := expMapTangentMap_injective_of_lt_pi_div_two
    (I := I) (M := M) cov htor hmet hpinch base reverseDirection
      hreverseDirection delta hdelta hdeltaLtPi
  rw [hreverseScale] at hinjective
  let coordinateCurve : ℝ → E := fun time =>
    extChartAt I point
      (compactFieldFlow (I := I) field hfield point (-time))
  have hcoordinateZero : coordinateCurve 0 = extChartAt I point point := by
    dsimp only [coordinateCurve]
    rw [neg_zero, compactFieldFlow_zero]
  have hcoordinateDerivative : HasDerivAt coordinateCurve
      ((trivializationAt E (TangentSpace I) point) ⟨point, -field point⟩).2 0 :=
    compactFieldFlow_backward_coordinate_hasDerivAt
      (I := I) field hfield point
  have hfieldDirection : inner ℝ (field point) direction < 0 := by
    rw [real_inner_comm]
    exact hdecrease direction hdirection
  have hpairing : inner ℝ (-field point)
      (hendpoint ▸ curveVelocity (I := I)
        (geodesic (I := I) (M := M) base tangent) 1) < 0 := by
    rw [hterminal, inner_smul_right, inner_neg_left]
    nlinarith
  have hshort := eventually_dist_expMap_inverse_lt
    (I := I) (M := M) cov htor hmet base point tangent hendpoint
      hinjective (by simpa only [htangentNorm] using hdelta)
      (-field point) coordinateCurve hcoordinateZero hcoordinateDerivative hpairing
  have hflowContinuous : ContinuousAt (fun time : ℝ =>
      compactFieldFlow (I := I) field hfield point (-time)) 0 := by
    have hjoint : ContinuousAt (fun state : M × ℝ =>
        compactFieldFlow (I := I) field hfield state.1 state.2) (point, 0) :=
      (compactFieldFlow_continuous (I := I) field hfield).continuousAt
    have hinput : ContinuousAt (fun time : ℝ => (point, -time)) 0 :=
      continuousAt_const.prodMk continuousAt_neg
    simpa only [Function.comp_def, neg_zero] using
      ContinuousAt.comp_of_eq (f := fun time : ℝ => (point, -time))
        hjoint hinput (by simp only [neg_zero])
  have hsource : ∀ᶠ time in 𝓝 (0 : ℝ),
      compactFieldFlow (I := I) field hfield point (-time) ∈
        (extChartAt I point).source := by
    apply hflowContinuous.preimage_mem_nhds
    exact (isOpen_extChartAt_source point).mem_nhds
      (by simpa only [neg_zero, compactFieldFlow_zero] using
        mem_extChartAt_source (I := I) point)
  have hsourceRight : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      compactFieldFlow (I := I) field hfield point (-time) ∈
        (extChartAt I point).source :=
    hsource.filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  filter_upwards [hshort, hsourceRight] with time hshortTime hsourceTime
  have hchart : (extChartAt I point).symm (coordinateCurve time) =
      compactFieldFlow (I := I) field hfield point (-time) := by
    dsimp only [coordinateCurve]
    exact (extChartAt I point).left_inv hsourceTime
  rw [hchart, htangentNorm] at hshortTime
  have htriangle := dist_triangle
    (compactFieldFlow (I := I) field hfield point (-time)) base pole
  rw [dist_comm
    (compactFieldFlow (I := I) field hfield point (-time)) base,
    hbasePole] at htriangle
  linarith
theorem strictAntiOn_Icc_of_continuous_of_right_drop
    {function : ℝ → ℝ} {lower upper : ℝ} (hlowerUpper : lower ≤ upper)
    (hcontinuous : ContinuousOn function (Icc lower upper))
    (hrightDrop : ∀ source target : ℝ,
      lower ≤ source → source < target → target ≤ upper →
        ∃ middle ∈ Ioo source target, function middle < function source) :
    StrictAntiOn function (Icc lower upper) := by
  rcases hlowerUpper.eq_or_lt with hsame | hlowerUpper
  · subst upper
    intro first hfirst last hlast hfirstLast
    simp only [Icc_self, mem_singleton_iff] at hfirst hlast
    subst first
    subst last
    exact (lt_irrefl lower hfirstLast).elim
  have hne_of_lt : ∀ source ∈ Icc lower upper, ∀ target ∈ Icc lower upper,
      source < target → function source ≠ function target := by
    intro source hsource target htarget hsourceTarget hequal
    have hintervalContinuous : ContinuousOn function (Icc source target) :=
      hcontinuous.mono (Icc_subset_Icc hsource.1 htarget.2)
    obtain ⟨minimum, hminimum, hminimal⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsourceTarget.le)
        hintervalContinuous
    by_cases hminimumTarget : minimum < target
    · obtain ⟨middle, hmiddle, hdrop⟩ :=
        hrightDrop minimum target
          (hsource.1.trans hminimum.1) hminimumTarget htarget.2
      have hmiddleInterval : middle ∈ Icc source target :=
        ⟨hminimum.1.trans hmiddle.1.le, hmiddle.2.le⟩
      exact (not_lt_of_ge (hminimal hmiddleInterval)) hdrop
    · have hminimumEq : minimum = target :=
        le_antisymm hminimum.2 (le_of_not_gt hminimumTarget)
      subst minimum
      obtain ⟨middle, hmiddle, hdrop⟩ :=
        hrightDrop source target hsource.1 hsourceTarget htarget.2
      have hmiddleInterval : middle ∈ Icc source target :=
        ⟨hmiddle.1.le, hmiddle.2.le⟩
      have hbound := hminimal hmiddleInterval
      rw [← hequal] at hbound
      exact (not_lt_of_ge hbound) hdrop
  have hinjective : Set.InjOn function (Icc lower upper) := by
    intro first hfirst last hlast hequal
    by_contra hne
    rcases lt_or_gt_of_ne hne with hfirstLast | hlastFirst
    · exact (hne_of_lt first hfirst last hlast hfirstLast) hequal
    · exact (hne_of_lt last hlast first hfirst hlastFirst) hequal.symm
  rcases hcontinuous.strictMonoOn_of_injOn_Icc'
      hlowerUpper.le hinjective with hmono | hanti
  · obtain ⟨middle, hmiddle, hdrop⟩ :=
      hrightDrop lower upper le_rfl hlowerUpper le_rfl
    have hincrease := hmono
      (left_mem_Icc.mpr hlowerUpper.le)
      ⟨hmiddle.1.le, hmiddle.2.le⟩ hmiddle.1
    exact (lt_asymm hincrease hdrop).elim
  · exact hanti
set_option maxHeartbeats 4000000 in
theorem compactFieldFlow_dist_strictAntiOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    {lower upper : ℝ} (hlowerUpper : lower ≤ upper)
    (hdecrease : ∀ time ∈ Icc lower upper,
      let point := compactFieldFlow (I := I) field hfield initial (-time)
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point)) :
    StrictAntiOn (fun time : ℝ =>
      dist (compactFieldFlow (I := I) field hfield initial (-time)) pole)
      (Icc lower upper) := by
  let distanceAlong : ℝ → ℝ := fun time =>
    dist (compactFieldFlow (I := I) field hfield initial (-time)) pole
  have hcurveContinuous : Continuous (fun time : ℝ =>
      compactFieldFlow (I := I) field hfield initial (-time)) := by
    have hinput : Continuous (fun time : ℝ => (initial, -time)) :=
      continuous_const.prodMk continuous_neg
    simpa only [Function.comp_def] using
      (compactFieldFlow_continuous (I := I) field hfield).comp hinput
  have hdistanceContinuous : Continuous distanceAlong :=
    hcurveContinuous.dist continuous_const
  apply strictAntiOn_Icc_of_continuous_of_right_drop
    hlowerUpper hdistanceContinuous.continuousOn
  intro source target hsource hsourceTarget htarget
  let current := compactFieldFlow (I := I) field hfield initial (-source)
  have hcurrent := hdecrease source ⟨hsource, hsourceTarget.le.trans htarget⟩
  have hlocal := eventually_dist_compactFieldFlow_neg_lt
    (I := I) (M := M) cov htor hmet hpinch pole current hcurrent.1
      field hfield hcurrent.2
  have hwindow : ∀ᶠ increment in 𝓝[>] (0 : ℝ),
      increment ∈ Ioo 0 (target - source) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hsourceTarget)
  obtain ⟨increment, hdrop, hincrement⟩ := (hlocal.and hwindow).exists
  refine ⟨source + increment,
    ⟨by linarith [hincrement.1], by linarith [hincrement.2]⟩, ?_⟩
  have hflow : compactFieldFlow (I := I) field hfield current (-increment) =
      compactFieldFlow (I := I) field hfield initial (-(source + increment)) := by
    dsimp only [current]
    rw [← compactFieldFlow_add]
    congr 1
    ring
  dsimp only [distanceAlong]
  rw [← hflow]
  exact hdrop


omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_localIntegralCurve_of_contMDiffField
    (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (point : M) :
    ∃ curve : ℝ → M, curve 0 = point ∧ IsMIntegralCurveAt curve field 0 := by
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
    hfield.contMDiffAt

omit [FiniteDimensional ℝ E] [CompleteSpace E] [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem localIntegralCurve_uniqueOn_Ioo
    (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (first second : ℝ → M) {lower upper time : ℝ}
    (htime : time ∈ Ioo lower upper)
    (hfirst : IsMIntegralCurveOn first field (Ioo lower upper))
    (hsecond : IsMIntegralCurveOn second field (Ioo lower upper))
    (heq : first time = second time) :
    EqOn first second (Ioo lower upper) := by
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless htime hfield
    hfirst hsecond heq


set_option maxHeartbeats 5000000 in
theorem existsUnique_compactFieldFlow_level_time
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (hlevels : targetLevel < sourceLevel) (hmaximumTime : 0 < maximumTime)
    (hsource : dist initial pole = sourceLevel)
    (hterminal : dist
      (compactFieldFlow (I := I) field hfield initial (-maximumTime)) pole ≤
        targetLevel)
    (hdecrease : ∀ time ∈ Icc (0 : ℝ) maximumTime,
      let point := compactFieldFlow (I := I) field hfield initial (-time)
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point)) :
    ∃! time : ℝ, time ∈ Icc (0 : ℝ) maximumTime ∧
      dist (compactFieldFlow (I := I) field hfield initial (-time)) pole =
        targetLevel := by
  let distanceAlong : ℝ → ℝ := fun time =>
    dist (compactFieldFlow (I := I) field hfield initial (-time)) pole
  have hcurveContinuous : Continuous (fun time : ℝ =>
      compactFieldFlow (I := I) field hfield initial (-time)) := by
    have hinput : Continuous (fun time : ℝ => (initial, -time)) :=
      continuous_const.prodMk continuous_neg
    simpa only [Function.comp_def] using
      (compactFieldFlow_continuous (I := I) field hfield).comp hinput
  have hdistanceContinuous : Continuous distanceAlong :=
    hcurveContinuous.dist continuous_const
  have hzero : distanceAlong 0 = sourceLevel := by
    dsimp only [distanceAlong]
    rw [neg_zero, compactFieldFlow_zero, hsource]
  have hlast : distanceAlong maximumTime ≤ targetLevel := hterminal
  have htargetMem : targetLevel ∈
      Icc (distanceAlong maximumTime) (distanceAlong 0) := by
    rw [hzero]
    exact ⟨hlast, hlevels.le⟩
  obtain ⟨time, htime, htimeLevel⟩ :=
    (intermediate_value_Icc' hmaximumTime.le hdistanceContinuous.continuousOn)
      htargetMem
  have hstrict := compactFieldFlow_dist_strictAntiOn
    (I := I) (M := M) cov htor hmet hpinch pole initial field hfield
      hmaximumTime.le hdecrease
  refine ⟨time, ⟨htime, htimeLevel⟩, ?_⟩
  intro other hother
  exact (hstrict.injOn htime hother.1
    (htimeLevel.trans hother.2.symm)).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable abbrev DistanceLevel (pole : M) (level : ℝ) :=
  {point : M // dist point pole = level}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
instance distanceLevel_compactSpace (pole : M) (level : ℝ) :
    CompactSpace (DistanceLevel pole level) := by
  change CompactSpace {point : M // dist point pole = level}
  exact (isCompact_iff_compactSpace
    (s := {point : M | dist point pole = level})).mp
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const).isCompact

structure CompactFieldFlowLevelCrossingData
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ) : Prop where
  levels : targetLevel < sourceLevel
  maximumTime_pos : 0 < maximumTime
  terminal : ∀ initial : DistanceLevel pole sourceLevel,
    dist (compactFieldFlow (I := I) field hfield initial (-maximumTime)) pole ≤
      targetLevel
  decreases : ∀ initial : DistanceLevel pole sourceLevel,
    ∀ time ∈ Icc (0 : ℝ) maximumTime,
      let point := compactFieldFlow (I := I) field hfield initial (-time)
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point)

set_option maxHeartbeats 5000000 in
theorem CompactFieldFlowLevelCrossingData.existsUnique_time
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (initial : DistanceLevel pole sourceLevel) :
    ∃! time : ℝ, time ∈ Icc (0 : ℝ) maximumTime ∧
      dist (compactFieldFlow (I := I) field hfield initial (-time)) pole =
        targetLevel := by
  exact existsUnique_compactFieldFlow_level_time
    (I := I) (M := M) cov htor hmet hpinch pole initial field hfield
      sourceLevel targetLevel maximumTime data.levels data.maximumTime_pos
      initial.property (data.terminal initial) (data.decreases initial)

noncomputable def compactFieldFlowLevelTime
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (initial : DistanceLevel pole sourceLevel) : ℝ :=
  Classical.choose
    (data.existsUnique_time (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime initial)

theorem compactFieldFlowLevelTime_spec
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (initial : DistanceLevel pole sourceLevel) :
    compactFieldFlowLevelTime (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial ∈ Icc (0 : ℝ) maximumTime ∧
      dist (compactFieldFlow (I := I) field hfield initial
        (-compactFieldFlowLevelTime (I := I) cov htor hmet hpinch pole field hfield
          sourceLevel targetLevel maximumTime data initial)) pole = targetLevel :=
  (Classical.choose_spec
    (data.existsUnique_time (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime initial)).1

set_option maxHeartbeats 7000000 in
theorem compactFieldFlowLevelTime_continuous
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime) :
    Continuous (compactFieldFlowLevelTime
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data) := by
  let Source := DistanceLevel pole sourceLevel
  let Time := Set.Icc (0 : ℝ) maximumTime
  let graphSet : Set (Source × Time) := {pair |
    dist (compactFieldFlow (I := I) field hfield pair.1 (-pair.2.1)) pole =
      targetLevel}
  let Graph := graphSet
  letI : CompactSpace Time :=
    (isCompact_iff_compactSpace (s := Icc (0 : ℝ) maximumTime)).mp isCompact_Icc
  have hinitialContinuous : Continuous (fun pair : Source × Time => (pair.1 : M)) :=
    continuous_subtype_val.comp continuous_fst
  have htimeContinuous : Continuous (fun pair : Source × Time => -(pair.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).neg
  have hflowContinuous : Continuous (fun pair : Source × Time =>
      compactFieldFlow (I := I) field hfield pair.1 (-pair.2.1)) := by
    exact (compactFieldFlow_continuous (I := I) field hfield).comp
      (hinitialContinuous.prodMk htimeContinuous)
  have hgraphClosed : IsClosed graphSet := by
    exact isClosed_eq (hflowContinuous.dist continuous_const) continuous_const
  letI : CompactSpace Graph :=
    (isCompact_iff_compactSpace (s := graphSet)).mp hgraphClosed.isCompact
  let projection : Graph → Source := fun point => point.1.1
  have hprojectionContinuous : Continuous projection :=
    continuous_fst.comp continuous_subtype_val
  have hprojectionInjective : Function.Injective projection := by
    intro first second hequal
    change first.1.1 = second.1.1 at hequal
    apply Subtype.ext
    apply Prod.ext
    · exact hequal
    · apply Subtype.ext
      have hunique := data.existsUnique_time
        (I := I) cov htor hmet hpinch pole field hfield
          sourceLevel targetLevel maximumTime first.1.1
      apply hunique.unique
      · exact ⟨first.1.2.property, first.property⟩
      · refine ⟨second.1.2.property, ?_⟩
        simpa only [Graph, graphSet, Set.mem_setOf_eq, hequal] using second.property
  have hprojectionSurjective : Function.Surjective projection := by
    intro initial
    have hspec := compactFieldFlowLevelTime_spec
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial
    let time : Time :=
      ⟨compactFieldFlowLevelTime (I := I) cov htor hmet hpinch
        pole field hfield sourceLevel targetLevel maximumTime data initial,
        hspec.1⟩
    let graphPoint : Graph := ⟨(initial, time), hspec.2⟩
    exact ⟨graphPoint, rfl⟩
  have hprojectionEmbedding : Topology.IsClosedEmbedding projection :=
    hprojectionContinuous.isClosedEmbedding hprojectionInjective
  let projectionEquiv : Graph ≃ Source :=
    Equiv.ofBijective projection ⟨hprojectionInjective, hprojectionSurjective⟩
  have hprojectionInducing : Topology.IsInducing projectionEquiv := by
    change Topology.IsInducing projection
    exact hprojectionEmbedding.isEmbedding.isInducing
  let projectionHomeomorph : Graph ≃ₜ Source :=
    Equiv.toHomeomorphOfIsInducing projectionEquiv hprojectionInducing
  let graphTime : Source → ℝ := fun initial =>
    (((projectionHomeomorph.symm initial).1.2 : Time) : ℝ)
  have hgraphTimeContinuous : Continuous graphTime := by
    have hgraph : Continuous (fun initial : Source =>
        (projectionHomeomorph.symm initial : Graph)) :=
      projectionHomeomorph.symm.continuous
    have hpair : Continuous (fun initial : Source =>
        ((projectionHomeomorph.symm initial : Graph).1 : Source × Time)) :=
      continuous_subtype_val.comp hgraph
    have htime : Continuous (fun initial : Source =>
        ((projectionHomeomorph.symm initial : Graph).1.2 : Time)) :=
      continuous_snd.comp hpair
    exact continuous_subtype_val.comp htime
  have htimeEq : compactFieldFlowLevelTime
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data = graphTime := by
    funext initial
    let graphPoint : Graph := projectionHomeomorph.symm initial
    have hprojection : projection graphPoint = initial :=
      projectionHomeomorph.apply_symm_apply initial
    change graphPoint.1.1 = initial at hprojection
    have hgraphRoot :
        dist (compactFieldFlow (I := I) field hfield initial
          (-graphPoint.1.2.1)) pole = targetLevel := by
      simpa only [Graph, graphSet, Set.mem_setOf_eq, ← hprojection] using
        graphPoint.property
    have hunique := data.existsUnique_time
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime initial
    have hchosen := compactFieldFlowLevelTime_spec
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial
    change compactFieldFlowLevelTime
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial = graphPoint.1.2.1
    exact hunique.unique hchosen ⟨graphPoint.1.2.property, hgraphRoot⟩
  rw [htimeEq]
  exact hgraphTimeContinuous

noncomputable def compactFieldFlowLevelMap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (initial : DistanceLevel pole sourceLevel) :
    DistanceLevel pole targetLevel :=
  ⟨compactFieldFlow (I := I) field hfield initial
      (-compactFieldFlowLevelTime (I := I) cov htor hmet hpinch
        pole field hfield sourceLevel targetLevel maximumTime data initial),
    (compactFieldFlowLevelTime_spec
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial).2⟩

theorem compactFieldFlowLevelMap_continuous
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime) :
    Continuous (compactFieldFlowLevelMap
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data) := by
  have htime := compactFieldFlowLevelTime_continuous
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data
  have hinput : Continuous (fun initial : DistanceLevel pole sourceLevel =>
      ((initial : M),
        -compactFieldFlowLevelTime (I := I) cov htor hmet hpinch
          pole field hfield sourceLevel targetLevel maximumTime data initial)) :=
    continuous_subtype_val.prodMk htime.neg
  have hflow : Continuous (fun initial : DistanceLevel pole sourceLevel =>
      compactFieldFlow (I := I) field hfield initial
        (-compactFieldFlowLevelTime (I := I) cov htor hmet hpinch
          pole field hfield sourceLevel targetLevel maximumTime data initial)) :=
    (compactFieldFlow_continuous (I := I) field hfield).comp hinput
  exact hflow.subtype_mk _

set_option maxHeartbeats 7000000 in
theorem compactFieldFlowLevelMap_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime) :
    Function.Injective (compactFieldFlowLevelMap
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data) := by
  intro first second hequal
  let firstTime := compactFieldFlowLevelTime
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data first
  let secondTime := compactFieldFlowLevelTime
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data second
  have hfirstSpec := compactFieldFlowLevelTime_spec
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data first
  have hsecondSpec := compactFieldFlowLevelTime_spec
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data second
  have hendpoint : compactFieldFlow (I := I) field hfield first (-firstTime) =
      compactFieldFlow (I := I) field hfield second (-secondTime) :=
    congrArg Subtype.val hequal
  have hnotLt : ¬ firstTime < secondTime := by
    intro htime
    have horbit := congrArg
      (fun point : M => compactFieldFlow (I := I) field hfield point firstTime)
      hendpoint
    have hfirstBack : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield first (-firstTime)) firstTime = first := by
      simpa only [neg_neg] using
        compactFieldFlow_neg (I := I) field hfield first (-firstTime)
    have hsecondShift : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield second (-secondTime)) firstTime =
          compactFieldFlow (I := I) field hfield second (-(secondTime - firstTime)) := by
      rw [← compactFieldFlow_add]
      congr 1
      ring
    rw [hfirstBack, hsecondShift] at horbit
    have hstrict := compactFieldFlow_dist_strictAntiOn
      (I := I) (M := M) cov htor hmet hpinch pole second field hfield
        (show 0 ≤ secondTime from hsecondSpec.1.1)
        (fun time htimeMem => data.decreases second time
          ⟨htimeMem.1, htimeMem.2.trans hsecondSpec.1.2⟩)
    have htimeDiff : secondTime - firstTime ∈ Icc (0 : ℝ) secondTime := by
      constructor
      · exact sub_nonneg.mpr htime.le
      · linarith [hfirstSpec.1.1]
    have hdrop := hstrict (left_mem_Icc.mpr hsecondSpec.1.1)
      htimeDiff (sub_pos.mpr htime)
    change
      dist (compactFieldFlow (I := I) field hfield second
        (-(secondTime - firstTime))) pole <
      dist (compactFieldFlow (I := I) field hfield second (-0)) pole at hdrop
    rw [← horbit, neg_zero, compactFieldFlow_zero,
      first.property, second.property] at hdrop
    exact (lt_irrefl sourceLevel hdrop)
  have hnotGt : ¬ secondTime < firstTime := by
    intro htime
    have horbit := congrArg
      (fun point : M => compactFieldFlow (I := I) field hfield point secondTime)
      hendpoint.symm
    have hsecondBack : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield second (-secondTime)) secondTime = second := by
      simpa only [neg_neg] using
        compactFieldFlow_neg (I := I) field hfield second (-secondTime)
    have hfirstShift : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield first (-firstTime)) secondTime =
          compactFieldFlow (I := I) field hfield first (-(firstTime - secondTime)) := by
      rw [← compactFieldFlow_add]
      congr 1
      ring
    rw [hsecondBack, hfirstShift] at horbit
    have hstrict := compactFieldFlow_dist_strictAntiOn
      (I := I) (M := M) cov htor hmet hpinch pole first field hfield
        (show 0 ≤ firstTime from hfirstSpec.1.1)
        (fun time htimeMem => data.decreases first time
          ⟨htimeMem.1, htimeMem.2.trans hfirstSpec.1.2⟩)
    have htimeDiff : firstTime - secondTime ∈ Icc (0 : ℝ) firstTime := by
      constructor
      · exact sub_nonneg.mpr htime.le
      · linarith [hsecondSpec.1.1]
    have hdrop := hstrict (left_mem_Icc.mpr hfirstSpec.1.1)
      htimeDiff (sub_pos.mpr htime)
    change
      dist (compactFieldFlow (I := I) field hfield first
        (-(firstTime - secondTime))) pole <
      dist (compactFieldFlow (I := I) field hfield first (-0)) pole at hdrop
    rw [← horbit, neg_zero, compactFieldFlow_zero,
      first.property, second.property] at hdrop
    exact (lt_irrefl sourceLevel hdrop)
  have htimeEq : firstTime = secondTime := le_antisymm
    (le_of_not_gt hnotGt) (le_of_not_gt hnotLt)
  apply Subtype.ext
  apply (compactFieldFlow_time_bijective
    (I := I) field hfield (-firstTime)).1
  simpa only [htimeEq] using hendpoint

theorem compactFieldFlowLevelMap_isEmbedding
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime) :
    Topology.IsEmbedding (compactFieldFlowLevelMap
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data) := by
  exact (compactFieldFlowLevelMap_continuous
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data).isClosedEmbedding
        (compactFieldFlowLevelMap_injective
          (I := I) cov htor hmet hpinch pole field hfield
            sourceLevel targetLevel maximumTime data) |>.isEmbedding


set_option maxHeartbeats 5000000 in
theorem compactFieldFlow_dist_strictMonoOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    {maximumTime : ℝ} (hmaximumTime : 0 ≤ maximumTime)
    (hincrease : ∀ time ∈ Icc (0 : ℝ) maximumTime,
      let point := compactFieldFlow (I := I) field hfield initial time
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point)) :
    StrictMonoOn (fun time : ℝ =>
      dist (compactFieldFlow (I := I) field hfield initial time) pole)
      (Icc 0 maximumTime) := by
  let terminal := compactFieldFlow (I := I) field hfield initial maximumTime
  have hflow (reverseTime : ℝ) :
      compactFieldFlow (I := I) field hfield terminal (-reverseTime) =
        compactFieldFlow (I := I) field hfield initial
          (maximumTime - reverseTime) := by
    dsimp only [terminal]
    rw [← compactFieldFlow_add]
    congr 1
    ring
  have hbackward : ∀ reverseTime ∈ Icc (0 : ℝ) maximumTime,
      let point := compactFieldFlow (I := I) field hfield terminal (-reverseTime)
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point) := by
    intro reverseTime hreverseTime
    have hforwardTime : maximumTime - reverseTime ∈ Icc (0 : ℝ) maximumTime := by
      constructor <;> linarith [hreverseTime.1, hreverseTime.2]
    rw [hflow reverseTime]
    exact hincrease (maximumTime - reverseTime) hforwardTime
  have hanti := compactFieldFlow_dist_strictAntiOn
    (I := I) (M := M) cov htor hmet hpinch pole terminal field hfield
      hmaximumTime hbackward
  intro first hfirst last hlast hfirstLast
  have hreverseLast : maximumTime - last ∈ Icc (0 : ℝ) maximumTime := by
    constructor <;> linarith [hlast.1, hlast.2]
  have hreverseFirst : maximumTime - first ∈ Icc (0 : ℝ) maximumTime := by
    constructor <;> linarith [hfirst.1, hfirst.2]
  have hreverseOrder : maximumTime - last < maximumTime - first := by
    linarith
  have hstrict := hanti hreverseLast hreverseFirst hreverseOrder
  change
    dist (compactFieldFlow (I := I) field hfield terminal
      (-(maximumTime - first))) pole <
    dist (compactFieldFlow (I := I) field hfield terminal
      (-(maximumTime - last))) pole at hstrict
  rw [hflow (maximumTime - first), hflow (maximumTime - last)] at hstrict
  simpa only [sub_sub_cancel] using hstrict

structure CompactFieldFlowLevelRisingData
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ) : Prop where
  levels : sourceLevel < targetLevel
  maximumTime_pos : 0 < maximumTime
  terminal : ∀ initial : DistanceLevel pole sourceLevel,
    targetLevel ≤
      dist (compactFieldFlow (I := I) field hfield initial maximumTime) pole
  increases : ∀ initial : DistanceLevel pole sourceLevel,
    ∀ time ∈ Icc (0 : ℝ) maximumTime,
      let point := compactFieldFlow (I := I) field hfield initial time
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point)

set_option maxHeartbeats 5000000 in
theorem existsUnique_compactFieldFlow_rising_level_time
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (hlevels : sourceLevel < targetLevel) (hmaximumTime : 0 < maximumTime)
    (hsource : dist initial pole = sourceLevel)
    (hterminal : targetLevel ≤
      dist (compactFieldFlow (I := I) field hfield initial maximumTime) pole)
    (hincrease : ∀ time ∈ Icc (0 : ℝ) maximumTime,
      let point := compactFieldFlow (I := I) field hfield initial time
      point ≠ pole ∧ IsStrictlyDecreasingDirection
        (I := I) pole point (field point)) :
    ∃! time : ℝ, time ∈ Icc (0 : ℝ) maximumTime ∧
      dist (compactFieldFlow (I := I) field hfield initial time) pole =
        targetLevel := by
  let distanceAlong : ℝ → ℝ := fun time =>
    dist (compactFieldFlow (I := I) field hfield initial time) pole
  have hcurveContinuous : Continuous (fun time : ℝ =>
      compactFieldFlow (I := I) field hfield initial time) := by
    have hinput : Continuous (fun time : ℝ => (initial, time)) :=
      continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using
      (compactFieldFlow_continuous (I := I) field hfield).comp hinput
  have hdistanceContinuous : Continuous distanceAlong :=
    hcurveContinuous.dist continuous_const
  have hzero : distanceAlong 0 = sourceLevel := by
    dsimp only [distanceAlong]
    rw [compactFieldFlow_zero, hsource]
  have htargetMem : targetLevel ∈
      Icc (distanceAlong 0) (distanceAlong maximumTime) := by
    rw [hzero]
    exact ⟨hlevels.le, hterminal⟩
  obtain ⟨time, htime, htimeLevel⟩ :=
    (intermediate_value_Icc hmaximumTime.le hdistanceContinuous.continuousOn)
      htargetMem
  have hstrict := compactFieldFlow_dist_strictMonoOn
    (I := I) (M := M) cov htor hmet hpinch pole initial field hfield
      hmaximumTime.le hincrease
  refine ⟨time, ⟨htime, htimeLevel⟩, ?_⟩
  intro other hother
  exact (hstrict.injOn htime hother.1
    (htimeLevel.trans hother.2.symm)).symm

set_option maxHeartbeats 5000000 in
theorem CompactFieldFlowLevelRisingData.existsUnique_time
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelRisingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (initial : DistanceLevel pole sourceLevel) :
    ∃! time : ℝ, time ∈ Icc (0 : ℝ) maximumTime ∧
      dist (compactFieldFlow (I := I) field hfield initial time) pole =
        targetLevel := by
  exact existsUnique_compactFieldFlow_rising_level_time
    (I := I) (M := M) cov htor hmet hpinch pole initial field hfield
      sourceLevel targetLevel maximumTime data.levels data.maximumTime_pos
      initial.property (data.terminal initial) (data.increases initial)

set_option maxHeartbeats 7000000 in
theorem compactFieldFlowLevelMap_surjective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (fallingData : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (risingData : CompactFieldFlowLevelRisingData
      (I := I) pole field hfield targetLevel sourceLevel maximumTime) :
    Function.Surjective (compactFieldFlowLevelMap
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime fallingData) := by
  intro target
  obtain ⟨risingTime, hrisingTime, _⟩ :=
    risingData.existsUnique_time
      (I := I) cov htor hmet hpinch pole field hfield
        targetLevel sourceLevel maximumTime target
  let source : DistanceLevel pole sourceLevel :=
    ⟨compactFieldFlow (I := I) field hfield target risingTime,
      hrisingTime.2⟩
  have hflowBack : compactFieldFlow (I := I) field hfield source (-risingTime) =
      target := by
    dsimp only [source]
    exact compactFieldFlow_neg (I := I) field hfield target risingTime
  have hfallingValid : risingTime ∈ Icc (0 : ℝ) maximumTime ∧
      dist (compactFieldFlow (I := I) field hfield source (-risingTime)) pole =
        targetLevel := by
    refine ⟨hrisingTime.1, ?_⟩
    rw [hflowBack]
    exact target.property
  have hfallingSpec := compactFieldFlowLevelTime_spec
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime fallingData source
  have htimeEq : compactFieldFlowLevelTime
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime fallingData source = risingTime :=
    (fallingData.existsUnique_time
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime source).unique
          hfallingSpec hfallingValid
  refine ⟨source, ?_⟩
  apply Subtype.ext
  change compactFieldFlow (I := I) field hfield source
    (-compactFieldFlowLevelTime
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime fallingData source) = target
  rw [htimeEq]
  exact hflowBack

noncomputable def compactFieldFlowLevelHomeomorph
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (fallingData : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (risingData : CompactFieldFlowLevelRisingData
      (I := I) pole field hfield targetLevel sourceLevel maximumTime) :
    DistanceLevel pole sourceLevel ≃ₜ DistanceLevel pole targetLevel := by
  let levelMap := compactFieldFlowLevelMap
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime fallingData
  have hcontinuous : Continuous levelMap :=
    compactFieldFlowLevelMap_continuous
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime fallingData
  have hinjective : Function.Injective levelMap :=
    compactFieldFlowLevelMap_injective
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime fallingData
  have hsurjective : Function.Surjective levelMap :=
    compactFieldFlowLevelMap_surjective
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime fallingData risingData
  let equivalence := Equiv.ofBijective levelMap ⟨hinjective, hsurjective⟩
  have hclosedEmbedding := hcontinuous.isClosedEmbedding hinjective
  have hquotient : Topology.IsQuotientMap levelMap :=
    hclosedEmbedding.isClosedMap.isQuotientMap hcontinuous hsurjective
  refine Homeomorph.mk equivalence hcontinuous ?_
  apply hquotient.continuous_iff.mpr
  have hcomposition : equivalence.invFun ∘ levelMap = id := by
    funext initial
    exact equivalence.symm_apply_apply initial
  rw [hcomposition]
  exact continuous_id


omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem isOpen_strictlyDecreasingFieldSet
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : Continuous (T% field)) :
    IsOpen {point : M |
      IsStrictlyDecreasingDirection (I := I) pole point (field point)} := by
  letI : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    isContinuousRiemannianBundle_of_contMDiff
  have hbase : Continuous (fun state : TangentBundle I M => state.1) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hfieldTotal : Continuous (fun state : TangentBundle I M =>
      (⟨state.1, field state.1⟩ : TangentBundle I M)) :=
    hfield.comp hbase
  have hinner : Continuous (fun state : TangentBundle I M =>
      inner ℝ state.2 (field state.1)) :=
    (continuous_id : Continuous
      (fun state : TangentBundle I M => state)).inner_bundle hfieldTotal
  let directionStates : Set (TangentBundle I M) :=
    {state | MinimizingDirectionStateTo (I := I) pole state}
  let badStates : Set (TangentBundle I M) :=
    directionStates ∩ {state | 0 ≤ inner ℝ state.2 (field state.1)}
  have hdirectionStates : IsCompact directionStates :=
    minimizingDirectionStateTo_isCompact (I := I) pole
  have hbadStates : IsCompact badStates :=
    hdirectionStates.inter_right (isClosed_le continuous_const hinner)
  let badBases : Set M := (fun state : TangentBundle I M => state.1) '' badStates
  have hbadBasesClosed : IsClosed badBases := (hbadStates.image hbase).isClosed
  have heq : {point : M |
      IsStrictlyDecreasingDirection (I := I) pole point (field point)} =
      badBasesᶜ := by
    ext point
    constructor
    · intro hdecrease hbad
      obtain ⟨state, hstate, hbaseEq⟩ := hbad
      rcases state with ⟨base, direction⟩
      change base = point at hbaseEq
      subst base
      change MinimizingDirectionTo (I := I) pole point direction ∧
        0 ≤ inner ℝ direction (field point) at hstate
      exact (not_lt_of_ge hstate.2) (hdecrease direction hstate.1)
    · intro hnotBad direction hdirection
      by_contra hinnerNeg
      have hinnerNonneg : 0 ≤ inner ℝ direction (field point) :=
        le_of_not_gt hinnerNeg
      let state : TangentBundle I M := ⟨point, direction⟩
      have hstateBad : state ∈ badStates := ⟨hdirection, hinnerNonneg⟩
      exact hnotBad ⟨state, hstateBad, rfl⟩
  rw [heq]
  exact hbadBasesClosed.isOpen_compl

set_option maxHeartbeats 5000000 in
omit [IsRiemannianManifold I M] in
theorem exists_compactFieldFlow_uniform_strict_decrease_time
    (pole : M) (compactSet : Set M) (hcompact : IsCompact compactSet)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (hdecrease : ∀ point ∈ compactSet,
      point ≠ pole ∧
        IsStrictlyDecreasingDirection (I := I) pole point (field point)) :
    ∃ maximumTime : ℝ, 0 < maximumTime ∧
      ∀ initial ∈ compactSet, ∀ time ∈ Icc (-maximumTime) maximumTime,
        let point := compactFieldFlow (I := I) field hfield initial time
        point ≠ pole ∧ IsStrictlyDecreasingDirection
          (I := I) pole point (field point) := by
  let goodSet : Set M := {pole}ᶜ ∩ {point : M |
    IsStrictlyDecreasingDirection (I := I) pole point (field point)}
  have hgoodOpen : IsOpen goodSet :=
    isOpen_compl_singleton.inter
      (isOpen_strictlyDecreasingFieldSet
        (I := I) pole field hfield.continuous)
  let flow : M × ℝ → M := fun state =>
    compactFieldFlow (I := I) field hfield state.1 state.2
  have hflowContinuous : Continuous flow :=
    compactFieldFlow_continuous (I := I) field hfield
  have hflowGoodOpen : IsOpen (flow ⁻¹' goodSet) :=
    hgoodOpen.preimage hflowContinuous
  have hzeroGood : compactSet ×ˢ ({0} : Set ℝ) ⊆ flow ⁻¹' goodSet := by
    rintro ⟨initial, time⟩ ⟨hinitial, rfl⟩
    change compactFieldFlow (I := I) field hfield initial 0 ∈ goodSet
    rw [compactFieldFlow_zero]
    exact hdecrease initial hinitial
  obtain ⟨pointNeighborhood, timeNeighborhood,
      hpointOpen, htimeOpen, hpointSubset, hzeroSubset, hproductSubset⟩ :=
    generalized_tube_lemma hcompact isCompact_singleton
      hflowGoodOpen hzeroGood
  have hzeroTime : (0 : ℝ) ∈ timeNeighborhood := hzeroSubset (mem_singleton 0)
  obtain ⟨epsilon, hepsilon, hepsilonSubset⟩ :=
    Metric.mem_nhds_iff.mp (htimeOpen.mem_nhds hzeroTime)
  let maximumTime := epsilon / 2
  have hmaximumTime : 0 < maximumTime := by
    dsimp only [maximumTime]
    linarith
  refine ⟨maximumTime, hmaximumTime, ?_⟩
  intro initial hinitial time htime
  have htimeBall : time ∈ Metric.ball (0 : ℝ) epsilon := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    have habs : |time| ≤ maximumTime := by
      rw [abs_le]
      exact htime
    exact habs.trans_lt (by dsimp only [maximumTime]; linarith)
  have hpair : (initial, time) ∈ pointNeighborhood ×ˢ timeNeighborhood :=
    ⟨hpointSubset hinitial, hepsilonSubset htimeBall⟩
  exact hproductSubset hpair


set_option maxHeartbeats 7000000 in
theorem exists_compactFieldFlowLevelCrossingData_below
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (sourceLevel : ℝ)
    (hsourcePos : 0 < sourceLevel)
    (hsourceNonempty : Nonempty (DistanceLevel pole sourceLevel))
    (hdecrease : ∀ initial : DistanceLevel pole sourceLevel,
      IsStrictlyDecreasingDirection (I := I) pole initial (field initial)) :
    ∃ targetLevel maximumTime : ℝ,
      CompactFieldFlowLevelCrossingData
        (I := I) pole field hfield sourceLevel targetLevel maximumTime := by
  let sourceSet : Set M := {point | dist point pole = sourceLevel}
  have hsourceCompact : IsCompact sourceSet := by
    exact (isClosed_eq (continuous_id.dist continuous_const)
      continuous_const).isCompact
  have hsourceGood : ∀ point ∈ sourceSet,
      point ≠ pole ∧
        IsStrictlyDecreasingDirection (I := I) pole point (field point) := by
    intro point hpoint
    have hpointNe : point ≠ pole := by
      intro hpointPole
      subst point
      change dist pole pole = sourceLevel at hpoint
      rw [dist_self] at hpoint
      linarith
    exact ⟨hpointNe, hdecrease ⟨point, hpoint⟩⟩
  obtain ⟨maximumTime, hmaximumTime, hstrip⟩ :=
    exists_compactFieldFlow_uniform_strict_decrease_time
      (I := I) pole sourceSet hsourceCompact field hfield hsourceGood
  let terminalDistance : DistanceLevel pole sourceLevel → ℝ := fun initial =>
    dist (compactFieldFlow (I := I) field hfield initial (-maximumTime)) pole
  have hterminalContinuous : Continuous terminalDistance := by
    exact ((compactFieldFlow_continuous_time
      (I := I) field hfield (-maximumTime)).comp continuous_subtype_val).dist
        continuous_const
  obtain ⟨maximumInitial, _, hmaximal⟩ :=
    (isCompact_univ : IsCompact
      (Set.univ : Set (DistanceLevel pole sourceLevel))).exists_isMaxOn
        Set.univ_nonempty hterminalContinuous.continuousOn
  let targetLevel := terminalDistance maximumInitial
  have hterminalLt (initial : DistanceLevel pole sourceLevel) :
      terminalDistance initial < sourceLevel := by
    have hstrict := compactFieldFlow_dist_strictAntiOn
      (I := I) (M := M) cov htor hmet hpinch pole initial field hfield
        hmaximumTime.le (fun time htime => by
          have hnegativeTime : -time ∈ Icc (-maximumTime) maximumTime := by
            constructor <;> linarith [htime.1, htime.2]
          exact hstrip initial initial.property (-time) hnegativeTime)
    have hdrop := hstrict
      (left_mem_Icc.mpr hmaximumTime.le)
      (right_mem_Icc.mpr hmaximumTime.le) hmaximumTime
    change terminalDistance initial < sourceLevel
    simpa only [terminalDistance, neg_zero, compactFieldFlow_zero,
      initial.property] using hdrop
  have htargetLevel : targetLevel < sourceLevel :=
    hterminalLt maximumInitial
  refine ⟨targetLevel, maximumTime,
    ⟨htargetLevel, hmaximumTime, ?_, ?_⟩⟩
  · intro initial
    exact hmaximal (Set.mem_univ initial)
  · intro initial time htime
    have hnegativeTime : -time ∈ Icc (-maximumTime) maximumTime := by
      constructor <;> linarith [htime.1, htime.2]
    exact hstrip initial initial.property (-time) hnegativeTime

set_option maxHeartbeats 7000000 in
theorem exists_compactFieldFlowLevelRisingData_above
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (sourceLevel : ℝ)
    (hsourcePos : 0 < sourceLevel)
    (hsourceNonempty : Nonempty (DistanceLevel pole sourceLevel))
    (hdecrease : ∀ initial : DistanceLevel pole sourceLevel,
      IsStrictlyDecreasingDirection (I := I) pole initial (field initial)) :
    ∃ targetLevel maximumTime : ℝ,
      CompactFieldFlowLevelRisingData
        (I := I) pole field hfield sourceLevel targetLevel maximumTime := by
  let sourceSet : Set M := {point | dist point pole = sourceLevel}
  have hsourceCompact : IsCompact sourceSet := by
    exact (isClosed_eq (continuous_id.dist continuous_const)
      continuous_const).isCompact
  have hsourceGood : ∀ point ∈ sourceSet,
      point ≠ pole ∧
        IsStrictlyDecreasingDirection (I := I) pole point (field point) := by
    intro point hpoint
    have hpointNe : point ≠ pole := by
      intro hpointPole
      subst point
      change dist pole pole = sourceLevel at hpoint
      rw [dist_self] at hpoint
      linarith
    exact ⟨hpointNe, hdecrease ⟨point, hpoint⟩⟩
  obtain ⟨maximumTime, hmaximumTime, hstrip⟩ :=
    exists_compactFieldFlow_uniform_strict_decrease_time
      (I := I) pole sourceSet hsourceCompact field hfield hsourceGood
  let terminalDistance : DistanceLevel pole sourceLevel → ℝ := fun initial =>
    dist (compactFieldFlow (I := I) field hfield initial maximumTime) pole
  have hterminalContinuous : Continuous terminalDistance := by
    exact ((compactFieldFlow_continuous_time
      (I := I) field hfield maximumTime).comp continuous_subtype_val).dist
        continuous_const
  obtain ⟨minimumInitial, _, hminimal⟩ :=
    (isCompact_univ : IsCompact
      (Set.univ : Set (DistanceLevel pole sourceLevel))).exists_isMinOn
        Set.univ_nonempty hterminalContinuous.continuousOn
  let targetLevel := terminalDistance minimumInitial
  have hterminalGt (initial : DistanceLevel pole sourceLevel) :
      sourceLevel < terminalDistance initial := by
    have hstrict := compactFieldFlow_dist_strictMonoOn
      (I := I) (M := M) cov htor hmet hpinch pole initial field hfield
        hmaximumTime.le (fun time htime => by
          have hpositiveTime : time ∈ Icc (-maximumTime) maximumTime := by
            constructor <;> linarith [htime.1, htime.2]
          exact hstrip initial initial.property time hpositiveTime)
    have hrise := hstrict
      (left_mem_Icc.mpr hmaximumTime.le)
      (right_mem_Icc.mpr hmaximumTime.le) hmaximumTime
    change sourceLevel < terminalDistance initial
    simpa only [terminalDistance, compactFieldFlow_zero,
      initial.property] using hrise
  have htargetLevel : sourceLevel < targetLevel :=
    hterminalGt minimumInitial
  refine ⟨targetLevel, maximumTime,
    ⟨htargetLevel, hmaximumTime, ?_, ?_⟩⟩
  · intro initial
    exact hminimal (Set.mem_univ initial)
  · intro initial time htime
    have hpositiveTime : time ∈ Icc (-maximumTime) maximumTime := by
      constructor <;> linarith [htime.1, htime.2]
    exact hstrip initial initial.property time hpositiveTime


set_option maxHeartbeats 7000000 in
theorem compactFieldFlowLevelMap_surjective_of_rising
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel fallingMaximumTime risingMaximumTime : ℝ)
    (fallingData : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel fallingMaximumTime)
    (risingData : CompactFieldFlowLevelRisingData
      (I := I) pole field hfield targetLevel sourceLevel risingMaximumTime) :
    Function.Surjective (compactFieldFlowLevelMap
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel fallingMaximumTime fallingData) := by
  intro target
  obtain ⟨risingTime, hrisingTime, _⟩ :=
    risingData.existsUnique_time
      (I := I) cov htor hmet hpinch pole field hfield
        targetLevel sourceLevel risingMaximumTime target
  let source : DistanceLevel pole sourceLevel :=
    ⟨compactFieldFlow (I := I) field hfield target risingTime,
      hrisingTime.2⟩
  let fallingTime := compactFieldFlowLevelTime
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel fallingMaximumTime fallingData source
  have hfallingTime := compactFieldFlowLevelTime_spec
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel fallingMaximumTime fallingData source
  have hflowBack : compactFieldFlow (I := I) field hfield source (-risingTime) =
      target := by
    dsimp only [source]
    exact compactFieldFlow_neg (I := I) field hfield target risingTime
  have hfallingEndpoint :
      dist (compactFieldFlow (I := I) field hfield source (-fallingTime)) pole =
        targetLevel := hfallingTime.2
  have htimeEq : fallingTime = risingTime := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hfallRise | hriseFall
    · have hbackward : ∀ time ∈ Icc (0 : ℝ) risingTime,
          let point := compactFieldFlow (I := I) field hfield source (-time)
          point ≠ pole ∧ IsStrictlyDecreasingDirection
            (I := I) pole point (field point) := by
        intro time htime
        have hforwardTime : risingTime - time ∈ Icc (0 : ℝ) risingMaximumTime := by
          constructor
          · linarith [htime.2]
          · exact (sub_le_self _ htime.1).trans hrisingTime.1.2
        have hflow : compactFieldFlow (I := I) field hfield source (-time) =
            compactFieldFlow (I := I) field hfield target
              (risingTime - time) := by
          dsimp only [source]
          rw [← compactFieldFlow_add]
          congr 1
          ring
        rw [hflow]
        exact risingData.increases target (risingTime - time) hforwardTime
      have hstrict := compactFieldFlow_dist_strictAntiOn
        (I := I) (M := M) cov htor hmet hpinch pole source field hfield
          hrisingTime.1.1 hbackward
      have hfallingMem : fallingTime ∈ Icc (0 : ℝ) risingTime :=
        ⟨hfallingTime.1.1, hfallRise.le⟩
      have hdrop := hstrict hfallingMem
        (right_mem_Icc.mpr hrisingTime.1.1) hfallRise
      change
        dist (compactFieldFlow (I := I) field hfield source (-risingTime)) pole <
        dist (compactFieldFlow (I := I) field hfield source (-fallingTime)) pole
          at hdrop
      rw [hflowBack, target.property, hfallingEndpoint] at hdrop
      exact (lt_irrefl targetLevel hdrop)
    · have hstrict := compactFieldFlow_dist_strictAntiOn
        (I := I) (M := M) cov htor hmet hpinch pole source field hfield
          fallingData.maximumTime_pos.le (fallingData.decreases source)
      have hrisingMem : risingTime ∈ Icc (0 : ℝ) fallingMaximumTime :=
        ⟨hrisingTime.1.1, hriseFall.le.trans hfallingTime.1.2⟩
      have hdrop := hstrict hrisingMem hfallingTime.1 hriseFall
      change
        dist (compactFieldFlow (I := I) field hfield source (-fallingTime)) pole <
        dist (compactFieldFlow (I := I) field hfield source (-risingTime)) pole
          at hdrop
      rw [hfallingEndpoint, hflowBack, target.property] at hdrop
      exact (lt_irrefl targetLevel hdrop)
  refine ⟨source, ?_⟩
  apply Subtype.ext
  change compactFieldFlow (I := I) field hfield source (-fallingTime) = target
  rw [htimeEq]
  exact hflowBack

noncomputable def compactFieldFlowLevelHomeomorph_of_rising
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel fallingMaximumTime risingMaximumTime : ℝ)
    (fallingData : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel fallingMaximumTime)
    (risingData : CompactFieldFlowLevelRisingData
      (I := I) pole field hfield targetLevel sourceLevel risingMaximumTime) :
    DistanceLevel pole sourceLevel ≃ₜ DistanceLevel pole targetLevel := by
  let levelMap := compactFieldFlowLevelMap
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel fallingMaximumTime fallingData
  have hcontinuous : Continuous levelMap :=
    compactFieldFlowLevelMap_continuous
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel fallingMaximumTime fallingData
  have hinjective : Function.Injective levelMap :=
    compactFieldFlowLevelMap_injective
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel fallingMaximumTime fallingData
  have hsurjective : Function.Surjective levelMap :=
    compactFieldFlowLevelMap_surjective_of_rising
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel fallingMaximumTime risingMaximumTime
          fallingData risingData
  let equivalence := Equiv.ofBijective levelMap ⟨hinjective, hsurjective⟩
  have hclosedEmbedding := hcontinuous.isClosedEmbedding hinjective
  have hquotient : Topology.IsQuotientMap levelMap :=
    hclosedEmbedding.isClosedMap.isQuotientMap hcontinuous hsurjective
  refine Homeomorph.mk equivalence hcontinuous ?_
  apply hquotient.continuous_iff.mpr
  have hcomposition : equivalence.invFun ∘ levelMap = id := by
    funext initial
    exact equivalence.symm_apply_apply initial
  rw [hcomposition]
  exact continuous_id


set_option maxHeartbeats 7000000 in
theorem compactFieldFlow_variable_backward_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (time : DistanceLevel pole sourceLevel → ℝ)
    (htime : ∀ initial, time initial ∈ Icc (0 : ℝ) maximumTime) :
    Function.Injective (fun initial : DistanceLevel pole sourceLevel =>
      compactFieldFlow (I := I) field hfield initial (-(time initial))) := by
  intro first second hendpoint
  let firstTime := time first
  let secondTime := time second
  change compactFieldFlow (I := I) field hfield first (-firstTime) =
    compactFieldFlow (I := I) field hfield second (-secondTime) at hendpoint
  have hfirstSpec : firstTime ∈ Icc (0 : ℝ) maximumTime := htime first
  have hsecondSpec : secondTime ∈ Icc (0 : ℝ) maximumTime := htime second
  have hnotLt : ¬ firstTime < secondTime := by
    intro htimeLt
    have horbit := congrArg
      (fun point : M => compactFieldFlow (I := I) field hfield point firstTime)
      hendpoint
    have hfirstBack : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield first (-firstTime)) firstTime = first := by
      simpa only [neg_neg] using
        compactFieldFlow_neg (I := I) field hfield first (-firstTime)
    have hsecondShift : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield second (-secondTime)) firstTime =
          compactFieldFlow (I := I) field hfield second
            (-(secondTime - firstTime)) := by
      rw [← compactFieldFlow_add]
      congr 1
      ring
    rw [hfirstBack, hsecondShift] at horbit
    have hstrict := compactFieldFlow_dist_strictAntiOn
      (I := I) (M := M) cov htor hmet hpinch pole second field hfield
        hsecondSpec.1
        (fun current hcurrent => data.decreases second current
          ⟨hcurrent.1, hcurrent.2.trans hsecondSpec.2⟩)
    have htimeDiff : secondTime - firstTime ∈ Icc (0 : ℝ) secondTime := by
      constructor
      · exact sub_nonneg.mpr htimeLt.le
      · linarith [hfirstSpec.1]
    have hdrop := hstrict (left_mem_Icc.mpr hsecondSpec.1)
      htimeDiff (sub_pos.mpr htimeLt)
    change
      dist (compactFieldFlow (I := I) field hfield second
        (-(secondTime - firstTime))) pole <
      dist (compactFieldFlow (I := I) field hfield second (-0)) pole at hdrop
    rw [← horbit, neg_zero, compactFieldFlow_zero,
      first.property, second.property] at hdrop
    exact (lt_irrefl sourceLevel hdrop)
  have hnotGt : ¬ secondTime < firstTime := by
    intro htimeLt
    have horbit := congrArg
      (fun point : M => compactFieldFlow (I := I) field hfield point secondTime)
      hendpoint.symm
    have hsecondBack : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield second (-secondTime)) secondTime = second := by
      simpa only [neg_neg] using
        compactFieldFlow_neg (I := I) field hfield second (-secondTime)
    have hfirstShift : compactFieldFlow (I := I) field hfield
        (compactFieldFlow (I := I) field hfield first (-firstTime)) secondTime =
          compactFieldFlow (I := I) field hfield first
            (-(firstTime - secondTime)) := by
      rw [← compactFieldFlow_add]
      congr 1
      ring
    rw [hsecondBack, hfirstShift] at horbit
    have hstrict := compactFieldFlow_dist_strictAntiOn
      (I := I) (M := M) cov htor hmet hpinch pole first field hfield
        hfirstSpec.1
        (fun current hcurrent => data.decreases first current
          ⟨hcurrent.1, hcurrent.2.trans hfirstSpec.2⟩)
    have htimeDiff : firstTime - secondTime ∈ Icc (0 : ℝ) firstTime := by
      constructor
      · exact sub_nonneg.mpr htimeLt.le
      · linarith [hsecondSpec.1]
    have hdrop := hstrict (left_mem_Icc.mpr hfirstSpec.1)
      htimeDiff (sub_pos.mpr htimeLt)
    change
      dist (compactFieldFlow (I := I) field hfield first
        (-(firstTime - secondTime))) pole <
      dist (compactFieldFlow (I := I) field hfield first (-0)) pole at hdrop
    rw [← horbit, neg_zero, compactFieldFlow_zero,
      first.property, second.property] at hdrop
    exact (lt_irrefl sourceLevel hdrop)
  have htimeEq : firstTime = secondTime := le_antisymm
    (le_of_not_gt hnotGt) (le_of_not_gt hnotLt)
  apply Subtype.ext
  apply (compactFieldFlow_time_bijective
    (I := I) field hfield (-firstTime)).1
  simpa only [htimeEq] using hendpoint


noncomputable def compactFieldFlowLevelHomotopy
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime) :
    ContinuousMap.Homotopy
      ⟨(fun initial : DistanceLevel pole sourceLevel => (initial : M)),
        continuous_subtype_val⟩
      ⟨(fun initial : DistanceLevel pole sourceLevel =>
          ((compactFieldFlowLevelMap
            (I := I) cov htor hmet hpinch pole field hfield
              sourceLevel targetLevel maximumTime data initial :
                DistanceLevel pole targetLevel) : M)),
        continuous_subtype_val.comp
          (compactFieldFlowLevelMap_continuous
            (I := I) cov htor hmet hpinch pole field hfield
              sourceLevel targetLevel maximumTime data)⟩ := by
  let levelTime := compactFieldFlowLevelTime
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data
  have hlevelTime : Continuous levelTime :=
    compactFieldFlowLevelTime_continuous
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data
  let homotopyTime : unitInterval × DistanceLevel pole sourceLevel → ℝ :=
    fun state => -((state.1 : ℝ) * levelTime state.2)
  have hhomotopyTime : Continuous homotopyTime := by
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (hlevelTime.comp continuous_snd)).neg
  let homotopyMap : unitInterval × DistanceLevel pole sourceLevel → M :=
    fun state => compactFieldFlow (I := I) field hfield state.2
      (homotopyTime state)
  have hhomotopyMap : Continuous homotopyMap := by
    have hinput : Continuous (fun state :
        unitInterval × DistanceLevel pole sourceLevel =>
          ((state.2 : M), homotopyTime state)) :=
      (continuous_subtype_val.comp continuous_snd).prodMk hhomotopyTime
    exact (compactFieldFlow_continuous (I := I) field hfield).comp hinput
  apply ContinuousMap.Homotopy.mk ⟨homotopyMap, hhomotopyMap⟩
  · intro initial
    change compactFieldFlow (I := I) field hfield initial
      (-((0 : ℝ) * levelTime initial)) = initial
    simp only [zero_mul, neg_zero, compactFieldFlow_zero]
  · intro initial
    change compactFieldFlow (I := I) field hfield initial
      (-((1 : ℝ) * levelTime initial)) =
        compactFieldFlow (I := I) field hfield initial (-levelTime initial)
    rw [one_mul]

theorem compactFieldFlowLevelHomotopy_slice_continuous
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (parameter : unitInterval) :
    Continuous (fun initial : DistanceLevel pole sourceLevel =>
      compactFieldFlow (I := I) field hfield initial
        (-((parameter : ℝ) * compactFieldFlowLevelTime
          (I := I) cov htor hmet hpinch pole field hfield
            sourceLevel targetLevel maximumTime data initial))) := by
  have htime := (compactFieldFlowLevelTime_continuous
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data).const_mul (parameter : ℝ) |>.neg
  have hinput : Continuous (fun initial : DistanceLevel pole sourceLevel =>
      ((initial : M),
        -((parameter : ℝ) * compactFieldFlowLevelTime
          (I := I) cov htor hmet hpinch pole field hfield
            sourceLevel targetLevel maximumTime data initial))) :=
    continuous_subtype_val.prodMk htime
  exact (compactFieldFlow_continuous (I := I) field hfield).comp hinput

set_option maxHeartbeats 7000000 in
theorem compactFieldFlowLevelHomotopy_slice_isEmbedding
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (pole : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field))
    (sourceLevel targetLevel maximumTime : ℝ)
    (data : CompactFieldFlowLevelCrossingData
      (I := I) pole field hfield sourceLevel targetLevel maximumTime)
    (parameter : unitInterval) :
    Topology.IsEmbedding (fun initial : DistanceLevel pole sourceLevel =>
      compactFieldFlow (I := I) field hfield initial
        (-((parameter : ℝ) * compactFieldFlowLevelTime
          (I := I) cov htor hmet hpinch pole field hfield
            sourceLevel targetLevel maximumTime data initial))) := by
  let scaledTime : DistanceLevel pole sourceLevel → ℝ := fun initial =>
    (parameter : ℝ) * compactFieldFlowLevelTime
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial
  have hscaledTime : ∀ initial, scaledTime initial ∈ Icc (0 : ℝ) maximumTime := by
    intro initial
    have htime := compactFieldFlowLevelTime_spec
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data initial
    have hparameter : (parameter : ℝ) ∈ Icc (0 : ℝ) 1 := parameter.property
    constructor
    · exact mul_nonneg hparameter.1 htime.1.1
    · calc
        scaledTime initial ≤ compactFieldFlowLevelTime
            (I := I) cov htor hmet hpinch pole field hfield
              sourceLevel targetLevel maximumTime data initial := by
          dsimp only [scaledTime]
          exact mul_le_of_le_one_left htime.1.1 hparameter.2
        _ ≤ maximumTime := htime.1.2
  have hinjective : Function.Injective (fun initial : DistanceLevel pole sourceLevel =>
      compactFieldFlow (I := I) field hfield initial (-(scaledTime initial))) :=
    compactFieldFlow_variable_backward_injective
      (I := I) cov htor hmet hpinch pole field hfield
        sourceLevel targetLevel maximumTime data scaledTime hscaledTime
  exact (compactFieldFlowLevelHomotopy_slice_continuous
    (I := I) cov htor hmet hpinch pole field hfield
      sourceLevel targetLevel maximumTime data parameter).isClosedEmbedding
        hinjective |>.isEmbedding


omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_fixed_of_field_eq_zero
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (point : M) (hzero : field point = 0) (time : ℝ) :
    compactFieldFlow (I := I) field hfield point time = point := by
  have hflow := compactFieldFlow_isMIntegralCurve
    (I := I) field hfield point
  have hconstant : IsMIntegralCurve (fun _ : ℝ => point) field :=
    isMIntegralCurve_const hzero
  have hinitial : compactFieldFlow (I := I) field hfield point 0 = point :=
    compactFieldFlow_zero (I := I) field hfield point
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    hfield hflow hconstant hinitial
  exact congrFun heq time

omit [FiniteDimensional ℝ E]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem compactFieldFlow_ne_fixed_of_ne
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (fixed initial : M) (hzero : field fixed = 0) (hinitial : initial ≠ fixed)
    (time : ℝ) :
    compactFieldFlow (I := I) field hfield initial time ≠ fixed := by
  intro hendpoint
  apply hinitial
  have hback := congrArg
    (fun point : M => compactFieldFlow (I := I) field hfield point (-time))
    hendpoint
  rw [compactFieldFlow_neg,
    compactFieldFlow_fixed_of_field_eq_zero
      (I := I) field hfield fixed hzero] at hback
  exact hback


omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [IsRiemannianManifold I M] in
theorem minimizingNormalSet_subset_normalNeighborhood (q : M) :
    minimizingNormalSet (I := I) q ⊆
      (minimizingNormalPackage (I := I) q).neighborhood := by
  intro point hpoint
  rw [Submission.NormalNeighborhood.TotallyNormalManifoldC2Package.neighborhood,
    Submission.NormalNeighborhood.totallyNormalNeighborhood]
  exact ⟨by simpa only [extChartAt_source] using hpoint.1,
    (minimizingNormalRadius_spec (I := I) q).2.1 hpoint.2⟩

noncomputable def minimizingRadialField (q point : M) : TangentSpace I point := by
  classical
  exact if hpoint : point ∈ minimizingNormalSet (I := I) q then
      normalInitialVelocity (I := I) (M := M)
        (minimizingNormalPackage (I := I) q)
        (minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint)
        (Submission.NormalNeighborhood.TotallyNormalManifoldC2Package.center_mem
          (minimizingNormalPackage (I := I) q))
    else 0

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem minimizingRadialField_total_eq
    (q : M) {point : M} (hpoint : point ∈ minimizingNormalSet (I := I) q) :
    (⟨point, minimizingRadialField (I := I) q point⟩ : TangentBundle I M) =
      (minimizingNormalPackage (I := I) q).initialState point q := by
  rw [minimizingRadialField, dif_pos hpoint]
  unfold normalInitialVelocity
  exact TotalSpace.mk_cast (F := E)
    ((minimizingNormalPackage (I := I) q).initialState_fst
      (minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint)
      (Submission.NormalNeighborhood.TotallyNormalManifoldC2Package.center_mem
        (minimizingNormalPackage (I := I) q))) _

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem minimizingRadialField_contMDiffOn_one (q : M) :
    CMDiff[minimizingNormalSet (I := I) q] 1
      (T% fun point => minimizingRadialField (I := I) q point) := by
  let package := minimizingNormalPackage (I := I) q
  have hcenter : q ∈ package.neighborhood :=
    Submission.NormalNeighborhood.TotallyNormalManifoldC2Package.center_mem package
  have hpair : ContMDiffOn I (I.prod I) 1 (fun point : M => (point, q))
      (minimizingNormalSet (I := I) q) :=
    contMDiffOn_id.prodMk contMDiffOn_const
  have hinverse : ContMDiffOn (I.prod I) I.tangent 1 package.endpointEquiv.symm
      package.endpointEquiv.target :=
    package.endpointEquiv_symm_contMDiffOn_two.of_le (by norm_num)
  have hcomposition : ContMDiffOn I I.tangent 1
      (package.endpointEquiv.symm ∘ fun point : M => (point, q))
      (minimizingNormalSet (I := I) q) :=
    hinverse.comp hpair fun point hpoint =>
      package.endpoints_mem_target
        (minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint)
        hcenter
  have hinitial : ContMDiffOn I I.tangent 1
      (fun point : M => package.initialState point q)
      (minimizingNormalSet (I := I) q) := by
    apply hcomposition.congr
    intro point hpoint
    symm
    apply package.initialState_unique
      (minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint)
      hcenter
    · exact package.endpointEquiv.map_target
        (package.endpoints_mem_target
          (minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint)
          hcenter)
    · exact package.endpointEquiv.right_inv
        (package.endpoints_mem_target
          (minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint)
          hcenter)
  apply hinitial.congr
  intro point hpoint
  exact minimizingRadialField_total_eq (I := I) q hpoint

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem minimizingRadialField_norm
    (q : M) {point : M} (hpoint : point ∈ minimizingNormalSet (I := I) q) :
    (minimizingCoordinatePackage (I := I) q).time *
        ‖minimizingRadialField (I := I) q point‖ =
      dist point q := by
  let package := minimizingNormalPackage (I := I) q
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let duration := package.coordinatePackage.time
  have hpointNeighborhood : point ∈ package.neighborhood :=
    minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint
  have hqNeighborhood : q ∈ package.neighborhood :=
    Submission.NormalNeighborhood.TotallyNormalManifoldC2Package.center_mem package
  have hqBall : (minimizingCoordinatePackage (I := I) q).center ∈
      Metric.ball (minimizingCoordinatePackage (I := I) q).center
        (minimizingNormalRadius (I := I) q) := by
    exact Metric.mem_ball_self (minimizingNormalRadius_spec (I := I) q).1
  have hsegment := (minimizingNormalRadius_spec (I := I) q).2.2
    (extChartAt I q point) hpoint.2
    (minimizingCoordinatePackage (I := I) q).center hqBall
  have hzero : (0 : ℝ) ∈ Icc 0 duration :=
    ⟨le_rfl, (minimizingCoordinatePackage (I := I) q).time_pos.le⟩
  have hduration : duration ∈ Icc 0 duration :=
    ⟨(minimizingCoordinatePackage (I := I) q).time_pos.le, le_rfl⟩
  have hradialDistance := hsegment.2.2.2.2.2 0 hzero duration hduration
  rw [show duration = (minimizingLowerPackage (I := I) q).time by rfl]
    at hradialDistance
  rw [hsegment.2.1, hsegment.2.2.1,
    (extChartAt I q).left_inv hpoint.1,
    (minimizingCoordinatePackage (I := I) q).center_eq,
    (extChartAt I q).left_inv (mem_extChartAt_source q),
    ← IsRiemannianManifold.out, edist_dist,
    sub_zero, abs_of_pos (minimizingLowerPackage (I := I) q).time_pos]
    at hradialDistance
  have hrealDistance := (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
    (mul_nonneg (minimizingLowerPackage (I := I) q).time_pos.le
      (Real.sqrt_nonneg _))).mp hradialDistance
  let baseInitial := package.initialState point q
  have hpointPair : extChartAt I q point ∈
      Metric.ball lower.center lower.pairRadius := by
    change extChartAt I q point ∈ Metric.ball
      (minimizingCoordinatePackage (I := I) q).center
        (minimizingCoordinatePackage (I := I) q).pairRadius
    exact (minimizingNormalRadius_spec (I := I) q).2.1 hpoint.2
  have hqPair : extChartAt I q q ∈
      Metric.ball lower.center lower.pairRadius := by
    rw [lower.center_eq]
    exact Metric.mem_ball_self lower.pairRadius_pos
  have hbaseSource : baseInitial ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I q)).source := by
    have hcoordinatePosition :
        (lower.initialState (extChartAt I q point)
          (extChartAt I q q)).1 ∈ (extChartAt I q).target :=
      lower.flowPackage.stateDomain_fst_mem_chartTarget
        (lower.initialState_mem_flowDomain hpointPair hqPair)
    have hcoordinateTangent :=
      Submission.NormalNeighborhood.coordinateState_mem_zeroTangentChartTarget
        hcoordinatePosition
    change (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I q)).symm
        (lower.initialState (extChartAt I q point) (extChartAt I q q)) ∈
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I q)).source
    exact (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I q)).map_target
        hcoordinateTangent
  have hbaseEnergy := coordinateEnergy_extChartAt_tangent
    (I := I) (M := M)
    (Submission.NormalNeighborhood.zeroTangentState I q)
    baseInitial hbaseSource
  rw [package.initialState_coordinates hpointNeighborhood hqNeighborhood]
    at hbaseEnergy
  have hbaseEnergy' :
      Submission.NormalNeighborhood.coordinateEnergy I M q
          (lower.initialState (extChartAt I q point) (extChartAt I q q)) =
        tangentEnergy (I := I) (M := M) baseInitial := by
    simpa only [Submission.NormalNeighborhood.zeroTangentState, lower] using
      hbaseEnergy
  have hbaseNorm : ‖baseInitial.2‖ = Real.sqrt
      (Submission.NormalNeighborhood.coordinateEnergy I M q
        (lower.initialState (extChartAt I q point) (extChartAt I q q))) := by
    rw [hbaseEnergy']
    simp only [tangentEnergy, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  have hfieldEnergy := congrArg (tangentEnergy (I := I) (M := M))
    (minimizingRadialField_total_eq (I := I) q hpoint)
  have hfieldNorm : ‖minimizingRadialField (I := I) q point‖ =
      ‖baseInitial.2‖ := by
    simp only [tangentEnergy, real_inner_self_eq_norm_sq] at hfieldEnergy
    nlinarith [norm_nonneg (minimizingRadialField (I := I) q point),
      norm_nonneg baseInitial.2]
  rw [hfieldNorm, hbaseNorm]
  exact hrealDistance.symm

omit [CompleteSpace E] [Nonempty M] in
theorem minimizingRadialField_eq_zero (q : M) :
    minimizingRadialField (I := I) q q = 0 := by
  have hnorm := minimizingRadialField_norm (I := I) q
    (center_mem_minimizingNormalSet (I := I) q)
  rw [dist_self] at hnorm
  have htime := (minimizingCoordinatePackage (I := I) q).time_pos
  have hfieldNorm : ‖minimizingRadialField (I := I) q q‖ = 0 := by
    nlinarith [norm_nonneg (minimizingRadialField (I := I) q q)]
  exact norm_eq_zero.mp hfieldNorm

omit [CompleteSpace E] [Nonempty M] in
theorem minimizingRadialField_direction
    (q : M) {point : M} (hpoint : point ∈ minimizingNormalSet (I := I) q)
    (hpointQ : point ≠ q) :
    let direction :=
      ‖minimizingRadialField (I := I) q point‖⁻¹ •
        minimizingRadialField (I := I) q point
    MinimizingDirectionTo (I := I) q point direction ∧
      0 < ‖minimizingRadialField (I := I) q point‖ ∧
      ‖minimizingRadialField (I := I) q point‖ • direction =
        minimizingRadialField (I := I) q point := by
  let field := minimizingRadialField (I := I) q point
  let direction := ‖field‖⁻¹ • field
  have hnorm := minimizingRadialField_norm (I := I) q hpoint
  have htime := (minimizingCoordinatePackage (I := I) q).time_pos
  have hfieldNorm : 0 < ‖field‖ := by
    have hdistance : 0 < dist point q := dist_pos.mpr hpointQ
    dsimp only [field] at hnorm ⊢
    nlinarith [norm_nonneg (minimizingRadialField (I := I) q point)]
  have hdirectionNorm : ‖direction‖ = 1 := by
    dsimp only [direction]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfieldNorm),
      inv_mul_cancel₀ hfieldNorm.ne']
  have hfieldScale : ‖field‖ • direction = field := by
    dsimp only [direction]
    rw [smul_smul, mul_inv_cancel₀ hfieldNorm.ne', one_smul]
  have hdistanceScale : dist point q • direction =
      (minimizingCoordinatePackage (I := I) q).time • field := by
    rw [← hnorm, mul_smul, hfieldScale]
  have hpointNeighborhood : point ∈
      (minimizingNormalPackage (I := I) q).neighborhood :=
    minimizingNormalSet_subset_normalNeighborhood (I := I) q hpoint
  have hqNeighborhood : q ∈
      (minimizingNormalPackage (I := I) q).neighborhood :=
    Submission.NormalNeighborhood.TotallyNormalManifoldC2Package.center_mem _
  have hfieldEq : field = normalInitialVelocity (I := I) (M := M)
      (minimizingNormalPackage (I := I) q) hpointNeighborhood hqNeighborhood := by
    dsimp only [field]
    rw [minimizingRadialField, dif_pos hpoint]
  have hendpoint := expMap_normal_endpoint (I := I) (M := M)
    (minimizingNormalPackage (I := I) q) hpointNeighborhood hqNeighborhood
  rw [← hfieldEq] at hendpoint
  change expMap (I := I) (M := M) point
    ((minimizingCoordinatePackage (I := I) q).time • field) = q at hendpoint
  rw [← hdistanceScale] at hendpoint
  exact ⟨⟨hdirectionNorm, hendpoint⟩, hfieldNorm, hfieldScale⟩

set_option maxHeartbeats 5000000 in
omit [IsRiemannianManifold I M] in
theorem minimizingDirections_inner_neg_of_globalHingeComparison
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (p q point : M)
    (hdiameter : ∀ first last : M, dist first last ≤ dist p q)
    (hthreshold : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) < dist p q)
    (hpointP : point ≠ p) (hpointQ : point ≠ q)
    (hcomparison : ∀ first last : TangentSpace I point,
      MinimizingDirectionTo (I := I) p point first →
      MinimizingDirectionTo (I := I) q point last →
      dist p q ≤ modelHingeDistance
        (pinchingConstant (I := I) hdim cov htor)
        (dist point p) (dist point q) first last)
    (first last : TangentSpace I point)
    (hfirst : MinimizingDirectionTo (I := I) p point first)
    (hlast : MinimizingDirectionTo (I := I) q point last) :
    inner ℝ first last < 0 := by
  by_contra hnotNegative
  have hinner : 0 ≤ inner ℝ first last := le_of_not_gt hnotNegative
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hmodel := modelHingeDistance_lt_radius_of_inner_nonneg_of_threshold hcurvature
    (dist_pos.mpr hpointP) (dist_pos.mpr hpointQ)
    (hdiameter point p) (hdiameter point q) hthreshold
    hfirst.1 hlast.1 hinner
  exact (not_lt_of_ge (hcomparison first last hfirst hlast)) hmodel

set_option maxHeartbeats 5000000 in
theorem minimizingRadialField_strictlyDecreasing
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (p q point : M)
    (hdiameter : ∀ first last : M, dist first last ≤ dist p q)
    (hthreshold : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) < dist p q)
    (hpoint : point ∈ minimizingNormalSet (I := I) q)
    (hpointP : point ≠ p) (hpointQ : point ≠ q)
    (hcomparison : ∀ first last : TangentSpace I point,
      MinimizingDirectionTo (I := I) p point first →
      MinimizingDirectionTo (I := I) q point last →
      dist p q ≤ modelHingeDistance
        (pinchingConstant (I := I) hdim cov htor)
        (dist point p) (dist point q) first last) :
    IsStrictlyDecreasingDirection (I := I) p point
      (minimizingRadialField (I := I) q point) := by
  let direction := ‖minimizingRadialField (I := I) q point‖⁻¹ •
    minimizingRadialField (I := I) q point
  obtain ⟨hdirection, hnorm, hscale⟩ :=
    minimizingRadialField_direction (I := I) q hpoint hpointQ
  intro first hfirst
  have hinner := minimizingDirections_inner_neg_of_globalHingeComparison
    (I := I) hdim cov htor hpinch p q point hdiameter hthreshold
      hpointP hpointQ hcomparison first direction hfirst hdirection
  rw [← hscale, inner_smul_right]
  exact mul_neg_of_pos_of_neg hnorm hinner

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem neg_minimizingRadialField_strictlyDecreasing
    (p point : M)
    (hpoint : point ∈ minimizingNormalSet (I := I) p)
    (hdistance : dist point p < globalInjectivityRadius (I := I) (M := M))
    (hpointP : point ≠ p) :
    IsStrictlyDecreasingDirection (I := I) p point
      (-minimizingRadialField (I := I) p point) := by
  let field := minimizingRadialField (I := I) p point
  let direction := ‖field‖⁻¹ • field
  obtain ⟨hdirection, hfieldNorm, hscale⟩ :=
    minimizingRadialField_direction (I := I) p hpoint hpointP
  intro other hother
  have hdistancePos : 0 < dist point p := dist_pos.mpr hpointP
  have hotherBall : dist point p • other ∈ Metric.ball
      (0 : TangentSpace I point)
      (globalInjectivityRadius (I := I) (M := M)) := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hdistancePos, hother.1, mul_one] using hdistance
  have hdirectionBall : dist point p • direction ∈ Metric.ball
      (0 : TangentSpace I point)
      (globalInjectivityRadius (I := I) (M := M)) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hdistancePos, hdirection.1, mul_one]
    exact hdistance
  have hscaled : dist point p • other = dist point p • direction :=
    expMap_injectiveOn_ball_globalInjectivityRadius
      (I := I) (M := M) point hotherBall hdirectionBall
        (hother.2.trans hdirection.2.symm)
  have hotherDirection : other = direction :=
    smul_right_injective (TangentSpace I point) hdistancePos.ne' hscaled
  subst other
  rw [inner_neg_right, ← hscale, inner_smul_right,
    real_inner_self_eq_norm_sq, hdirection.1]
  norm_num only [one_pow, mul_one]
  exact neg_neg_of_pos hfieldNorm

set_option maxHeartbeats 7000000 in
theorem exists_smooth_twoPole_strictlyDecreasingField
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (p q : M) (hpq : p ≠ q)
    (hdiameter : ∀ first last : M, dist first last ≤ dist p q)
    (hthreshold : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) < dist p q)
    (hglobal : 0 < globalInjectivityRadius (I := I) (M := M))
    (hcomparison : ∀ point, point ≠ p → point ≠ q →
      ∀ first last : TangentSpace I point,
        MinimizingDirectionTo (I := I) p point first →
        MinimizingDirectionTo (I := I) q point last →
        dist p q ≤ modelHingeDistance
          (pinchingConstant (I := I) hdim cov htor)
          (dist point p) (dist point q) first last) :
    ∃ field : (y : M) → TangentSpace I y,
      CMDiff 1 (T% field) ∧ field p = 0 ∧ field q = 0 ∧
        ∀ point, point ≠ p → point ≠ q →
          IsStrictlyDecreasingDirection (I := I) p point (field point) := by
  classical
  let target : (point : M) → Set (TangentSpace I point) := fun point =>
    if point = p ∨ point = q then {0}
    else {tangent | IsStrictlyDecreasingDirection (I := I) p point tangent}
  have hconvex : ∀ point, Convex ℝ (target point) := by
    intro point
    by_cases hpole : point = p ∨ point = q
    · simp only [target, hpole, if_pos]
      exact convex_singleton 0
    · simp only [target, hpole, if_false]
      rw [convex_iff_add_mem]
      intro first hfirst second hsecond firstWeight secondWeight hfirstWeight
        hsecondWeight hweight direction hdirection
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hfirstInner := hfirst direction hdirection
      have hsecondInner := hsecond direction hdirection
      have hfirstTerm : firstWeight * inner ℝ direction first ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfirstWeight hfirstInner.le
      have hsecondTerm : secondWeight * inner ℝ direction second ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsecondWeight hsecondInner.le
      have hweightPos : 0 < firstWeight ∨ 0 < secondWeight := by
        rcases hfirstWeight.eq_or_lt with hfirstZero | hfirstPos
        · right
          linarith
        · exact Or.inl hfirstPos
      rcases hweightPos with hfirstPos | hsecondPos
      · have hfirstStrict : firstWeight * inner ℝ direction first < 0 :=
          mul_neg_of_pos_of_neg hfirstPos hfirstInner
        linarith
      · have hsecondStrict : secondWeight * inner ℝ direction second < 0 :=
          mul_neg_of_pos_of_neg hsecondPos hsecondInner
        linarith
  have hlocal : ∀ point : M, ∃ neighborhood ∈ 𝓝 point,
      ∃ localField : (y : M) → TangentSpace I y,
        CMDiff[neighborhood] 1 (T% localField) ∧
          ∀ y ∈ neighborhood, localField y ∈ target y := by
    intro point
    by_cases hpointP : point = p
    · subst point
      let neighborhood := minimizingNormalSet (I := I) p ∩
        Metric.ball p (globalInjectivityRadius (I := I) (M := M)) ∩ {q}ᶜ
      have hneighborhoodOpen : IsOpen neighborhood :=
        ((minimizingNormalSet_isOpen (I := I) p).inter Metric.isOpen_ball).inter
          isOpen_compl_singleton
      have hpNeighborhood : p ∈ neighborhood := by
        exact ⟨⟨center_mem_minimizingNormalSet (I := I) p,
          Metric.mem_ball_self hglobal⟩, by simpa only [Set.mem_compl_iff,
            Set.mem_singleton_iff] using hpq⟩
      refine ⟨neighborhood, hneighborhoodOpen.mem_nhds hpNeighborhood,
        fun y => -minimizingRadialField (I := I) p y, ?_, ?_⟩
      · exact (minimizingRadialField_contMDiffOn_one (I := I) p).mono
          (Set.inter_subset_left.trans Set.inter_subset_left) |>.neg_section
      · intro y hy
        rcases hy with ⟨⟨hyNormal, hyBall⟩, hyQ⟩
        have hyQ' : y ≠ q := by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hyQ
        by_cases hyP : y = p
        · subst y
          simp only [target, true_or, if_pos, Set.mem_singleton_iff, neg_eq_zero]
          exact minimizingRadialField_eq_zero (I := I) p
        · simp only [target, hyP, hyQ', or_false, if_false, Set.mem_setOf_eq]
          apply neg_minimizingRadialField_strictlyDecreasing
            (I := I) p y hyNormal
          · simpa only [Metric.mem_ball] using hyBall
          · exact hyP
    · by_cases hpointQ : point = q
      · subst point
        let neighborhood := minimizingNormalSet (I := I) q ∩ {p}ᶜ
        have hneighborhoodOpen : IsOpen neighborhood :=
          (minimizingNormalSet_isOpen (I := I) q).inter isOpen_compl_singleton
        have hqNeighborhood : q ∈ neighborhood := by
          exact ⟨center_mem_minimizingNormalSet (I := I) q, by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hpq.symm⟩
        refine ⟨neighborhood, hneighborhoodOpen.mem_nhds hqNeighborhood,
          minimizingRadialField (I := I) q, ?_, ?_⟩
        · exact (minimizingRadialField_contMDiffOn_one (I := I) q).mono
            (fun y hy => hy.1)
        · intro y hy
          rcases hy with ⟨hyNormal, hyP⟩
          have hyP' : y ≠ p := by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hyP
          by_cases hyQ : y = q
          · subst y
            simp only [target, or_true, if_pos, Set.mem_singleton_iff]
            exact minimizingRadialField_eq_zero (I := I) q
          · simp only [target, hyP', hyQ, or_false, if_false, Set.mem_setOf_eq]
            exact minimizingRadialField_strictlyDecreasing
              (I := I) hdim cov htor hpinch p q y hdiameter hthreshold
                hyNormal hyP' hyQ (hcomparison y hyP' hyQ)
      · have hnotCritical :=
          not_isCriticalPointForDistance_of_globalHingeComparison
            (I := I) hdim cov htor hpinch p q point hdiameter hthreshold
              hpointP hpointQ (hcomparison point hpointP hpointQ)
        obtain ⟨localField, hlocalFieldSmooth, hlocalField⟩ :=
          exists_smooth_local_strictlyDecreasingField_of_not_critical
            (I := I) hnotCritical
        have hpNeighborhood : {p}ᶜ ∈ 𝓝 point :=
          isOpen_compl_singleton.mem_nhds hpointP
        have hqNeighborhood : {q}ᶜ ∈ 𝓝 point :=
          isOpen_compl_singleton.mem_nhds hpointQ
        let neighborhood : Set M :=
          {y | IsStrictlyDecreasingDirection (I := I) p y (localField y)} ∩
            {p}ᶜ ∩ {q}ᶜ
        have hneighborhood : neighborhood ∈ 𝓝 point :=
          Filter.inter_mem (Filter.inter_mem hlocalField hpNeighborhood) hqNeighborhood
        refine ⟨neighborhood, hneighborhood, localField,
          hlocalFieldSmooth.of_le (by norm_num) |>.contMDiffOn, ?_⟩
        intro y hy
        rcases hy with ⟨⟨hyStrict, hyP⟩, hyQ⟩
        have hyP' : y ≠ p := by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hyP
        have hyQ' : y ≠ q := by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hyQ
        simpa only [target, hyP', hyQ', or_false, if_false, Set.mem_setOf_eq]
          using hyStrict
  obtain ⟨globalField, hglobalField⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local I
      (TangentSpace I) target hconvex hlocal
  refine ⟨globalField, globalField.contMDiff, ?_, ?_, ?_⟩
  · have hmem := hglobalField p
    simpa only [target, true_or, if_pos, Set.mem_singleton_iff] using hmem
  · have hmem := hglobalField q
    simpa only [target, or_true, if_pos, Set.mem_singleton_iff] using hmem
  · intro point hpointP hpointQ
    have hmem := hglobalField point
    simpa only [target, hpointP, hpointQ, or_false, if_false, Set.mem_setOf_eq]
      using hmem


end Submission.SphereTheorem
