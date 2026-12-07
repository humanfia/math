import Submission.SphereTheorem.CatCradle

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

noncomputable def IsBasedBrokenLoop {count : ℕ} (base : M)
    (vertices : Fin (count + 1) → M) : Prop :=
  vertices 0 = base ∧ vertices (Fin.last count) = base

noncomputable def BasedBrokenLoop (count : ℕ) (base : M) :=
  {vertices : Fin (count + 1) → M // IsBasedBrokenLoop base vertices}

omit [CompleteSpace E] [CompactSpace M] [IsManifold I ∞ M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isClosed_isBasedBrokenLoop (count : ℕ) (base : M) :
    IsClosed {vertices : Fin (count + 1) → M |
      IsBasedBrokenLoop base vertices} := by
  unfold IsBasedBrokenLoop
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply (Fin.last count)) continuous_const)

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isCompact_isBasedBrokenLoop (count : ℕ) (base : M) :
    IsCompact {vertices : Fin (count + 1) → M |
      IsBasedBrokenLoop base vertices} :=
  (isClosed_isBasedBrokenLoop count base).isCompact

noncomputable def brokenLoopLength {count : ℕ}
    (vertices : Fin (count + 1) → M) : ℝ :=
  ∑ index : Fin count,
    dist (vertices index.castSucc) (vertices index.succ)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_brokenLoopLength (count : ℕ) :
    Continuous (brokenLoopLength (M := M) :
      (Fin (count + 1) → M) → ℝ) := by
  unfold brokenLoopLength
  fun_prop

noncomputable def boundedBasedBrokenLoops (count : ℕ) (base : M) (bound : ℝ) :
    Set (Fin (count + 1) → M) :=
  {vertices | IsBasedBrokenLoop base vertices ∧
    brokenLoopLength vertices ≤ bound}

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isCompact_boundedBasedBrokenLoops
    (count : ℕ) (base : M) (bound : ℝ) :
    IsCompact (boundedBasedBrokenLoops (M := M) count base bound) := by
  unfold boundedBasedBrokenLoops
  exact (isCompact_isBasedBrokenLoop count base).inter_right
    (isClosed_le (continuous_brokenLoopLength count) continuous_const)

noncomputable def localMinimizingMidpoint
    (center first last : M) : M :=
  (minimizingLowerPackage (I := I) center).radialPathBetween
    (extChartAt I center first) (extChartAt I center last)
    ((minimizingLowerPackage (I := I) center).time / 2)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem metricRadialSet_subset_minimizingNeighborhood (center : M) :
    metricRadialSet (I := I) center ⊆
      (minimizingNormalPackage (I := I) center).neighborhood := by
  intro point hpoint
  obtain ⟨hsource, hball⟩ := hpoint
  constructor
  · rw [← extChartAt_source I center]
    exact hsource
  · apply (minimizingNormalRadius_spec (I := I) center).2.1
    change extChartAt I center point ∈
      ball (minimizingCoordinatePackage (I := I) center).center
        (metricRadialRadius (I := I) center) at hball
    rw [mem_ball] at hball ⊢
    exact hball.trans_le
      (metricRadialRadius_le_minimizingNormalRadius (I := I) center)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem localMinimizingMidpoint_eq_radialOrbit
    {center first last : M}
    (hfirst : first ∈ metricRadialSet (I := I) center)
    (hlast : last ∈ metricRadialSet (I := I) center) :
    localMinimizingMidpoint (I := I) center first last =
      ((minimizingNormalPackage (I := I) center).radialOrbit first last
        ((minimizingLowerPackage (I := I) center).time / 2)).1 := by
  let package := minimizingNormalPackage (I := I) center
  let lower :=
    package.coordinatePackage.toTotallyNormalCoordinatePackage
  have hfirstNeighborhood :
      first ∈ package.neighborhood :=
    metricRadialSet_subset_minimizingNeighborhood
      (I := I) center hfirst
  have hlastNeighborhood :
      last ∈ package.neighborhood :=
    metricRadialSet_subset_minimizingNeighborhood
      (I := I) center hlast
  have htime : lower.time / 2 ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    have htimeMem := lower.time_mem
    change lower.time / 2 ∈ Icc
      (0 - lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [lower.intrinsicFlowPackage_epsilon]
    constructor
    · linarith [lower.time_pos, lower.flowPackage.variation.ε_pos]
    · linarith [lower.time_pos, htimeMem.2]
  exact (Submission.NormalNeighborhood.radialOrbit_fst_eq_radialPathBetween
    package hfirstNeighborhood hlastNeighborhood htime).symm

set_option maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_minimizingInitialState (center : M) :
    ContinuousOn
      (fun endpoints : M × M =>
        (minimizingNormalPackage (I := I) center).initialState
          endpoints.1 endpoints.2)
      (metricRadialSet (I := I) center ×ˢ
        metricRadialSet (I := I) center) := by
  let package := minimizingNormalPackage (I := I) center
  let domain :=
    metricRadialSet (I := I) center ×ˢ metricRadialSet (I := I) center
  have htarget : ∀ endpoints ∈ domain,
      endpoints ∈ package.endpointEquiv.target := by
    intro endpoints hendpoints
    exact package.endpoints_mem_target
      (metricRadialSet_subset_minimizingNeighborhood
        (I := I) center hendpoints.1)
      (metricRadialSet_subset_minimizingNeighborhood
        (I := I) center hendpoints.2)
  have hinverse : ContinuousOn
      (fun endpoints : M × M => package.endpointEquiv.symm endpoints)
      domain := by
    exact package.endpointEquiv_symm_contMDiffOn_two.continuousOn.mono
      htarget
  apply hinverse.congr
  intro endpoints hendpoints
  exact (package.initialState_unique
    (metricRadialSet_subset_minimizingNeighborhood
      (I := I) center hendpoints.1)
    (metricRadialSet_subset_minimizingNeighborhood
      (I := I) center hendpoints.2)
    (package.endpointEquiv.map_target (htarget endpoints hendpoints))
    (package.endpointEquiv.right_inv (htarget endpoints hendpoints))).symm

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_localMinimizingMidpoint (center : M) :
    ContinuousOn
      (fun endpoints : M × M =>
        localMinimizingMidpoint (I := I) center endpoints.1 endpoints.2)
      (metricRadialSet (I := I) center ×ˢ
        metricRadialSet (I := I) center) := by
  let package := minimizingNormalPackage (I := I) center
  let lower :=
    package.coordinatePackage.toTotallyNormalCoordinatePackage
  let domain :=
    metricRadialSet (I := I) center ×ˢ metricRadialSet (I := I) center
  have htime : lower.time / 2 ∈
      Ioo
        (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    have htimeMem := lower.time_mem
    change lower.time / 2 ∈
      Ioo
        (0 - lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [lower.intrinsicFlowPackage_epsilon]
    constructor
    · linarith [lower.time_pos, lower.flowPackage.variation.ε_pos]
    · linarith [lower.time_pos, htimeMem.2]
  have hinitial : ContinuousOn
      (fun endpoints : M × M =>
        package.initialState endpoints.1 endpoints.2)
      domain :=
    continuousOn_minimizingInitialState (I := I) center
  have hstateTime : ContinuousOn
      (fun endpoints : M × M =>
        (package.initialState endpoints.1 endpoints.2, lower.time / 2))
      domain :=
    hinitial.prodMk continuousOn_const
  have hmaps : ∀ endpoints ∈ domain,
      (package.initialState endpoints.1 endpoints.2, lower.time / 2) ∈
        package.intrinsicFlowPackage.stateDomain ×ˢ
          Ioo
            (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
            (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    intro endpoints hendpoints
    exact ⟨package.initialState_mem_stateDomain
      (metricRadialSet_subset_minimizingNeighborhood
        (I := I) center hendpoints.1)
      (metricRadialSet_subset_minimizingNeighborhood
        (I := I) center hendpoints.2), htime⟩
  have hflow : ContinuousOn
      (fun endpoints : M × M =>
        package.intrinsicFlowPackage.flow
          (package.initialState endpoints.1 endpoints.2) (lower.time / 2))
      domain := by
    have hcomposed :=
      package.intrinsicFlowPackage.flow_continuousOn.comp hstateTime hmaps
    simpa only [Function.comp_def] using hcomposed
  have hbase : ContinuousOn
      (fun endpoints : M × M =>
        (package.intrinsicFlowPackage.flow
          (package.initialState endpoints.1 endpoints.2) (lower.time / 2)).1)
      domain :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn hflow
  apply hbase.congr
  intro endpoints hendpoints
  have hfirst := hendpoints.1
  have hlast := hendpoints.2
  exact localMinimizingMidpoint_eq_radialOrbit
    (I := I) hfirst hlast

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem localMinimizingMidpoint_half_distances
    {center first last : M}
    (hfirst : first ∈ metricRadialSet (I := I) center)
    (hlast : last ∈ metricRadialSet (I := I) center) :
    dist first (localMinimizingMidpoint (I := I) center first last) =
        dist first last / 2 ∧
      dist (localMinimizingMidpoint (I := I) center first last) last =
        dist first last / 2 := by
  let lower := minimizingLowerPackage (I := I) center
  let firstCoordinate := extChartAt I center first
  let lastCoordinate := extChartAt I center last
  have hfirstInner :
      firstCoordinate ∈
        Metric.ball lower.center (minimizingNormalRadius (I := I) center) := by
    rw [Metric.mem_ball]
    have hfirstRadius := hfirst.2
    change dist firstCoordinate
        (minimizingCoordinatePackage (I := I) center).center <
      metricRadialRadius (I := I) center at hfirstRadius
    exact hfirstRadius.trans_le
      (metricRadialRadius_le_minimizingNormalRadius (I := I) center)
  have hlastInner :
      lastCoordinate ∈
        Metric.ball lower.center (minimizingNormalRadius (I := I) center) := by
    rw [Metric.mem_ball]
    have hlastRadius := hlast.2
    change dist lastCoordinate
        (minimizingCoordinatePackage (I := I) center).center <
      metricRadialRadius (I := I) center at hlastRadius
    exact hlastRadius.trans_le
      (metricRadialRadius_le_minimizingNormalRadius (I := I) center)
  obtain ⟨_, hstart, hend, _, _, hdist⟩ :=
    (minimizingNormalRadius_spec (I := I) center).2.2
      firstCoordinate hfirstInner lastCoordinate hlastInner
  have hstart' :
      lower.radialPathBetween firstCoordinate lastCoordinate 0 = first := by
    exact hstart.trans ((extChartAt I center).left_inv hfirst.1)
  have hend' :
      lower.radialPathBetween firstCoordinate lastCoordinate lower.time = last := by
    exact hend.trans ((extChartAt I center).left_inv hlast.1)
  have hzero : (0 : ℝ) ∈ Icc 0 lower.time :=
    ⟨le_rfl, lower.time_pos.le⟩
  have hhalf : lower.time / 2 ∈ Icc (0 : ℝ) lower.time := by
    constructor <;> linarith [lower.time_pos]
  have htime : lower.time ∈ Icc (0 : ℝ) lower.time :=
    ⟨lower.time_pos.le, le_rfl⟩
  have hleft := hdist 0 hzero (lower.time / 2) hhalf
  have hright := hdist (lower.time / 2) hhalf lower.time htime
  have hfull := hdist 0 hzero lower.time htime
  rw [hstart', hend'] at hfull
  rw [hstart'] at hleft
  rw [hend'] at hright
  rw [← IsRiemannianManifold.out, edist_dist] at hleft hright hfull
  have hleftReal :=
    (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp hleft
  have hrightReal :=
    (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp hright
  have hfullReal :=
    (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp hfull
  rw [abs_of_nonneg (by linarith [lower.time_pos] :
      0 ≤ lower.time / 2 - 0)] at hleftReal
  rw [abs_of_nonneg (by linarith [lower.time_pos] :
      0 ≤ lower.time - lower.time / 2)] at hrightReal
  rw [abs_of_nonneg (by linarith [lower.time_pos] :
      0 ≤ lower.time - 0)] at hfullReal
  change dist first (localMinimizingMidpoint (I := I) center first last) =
      dist first last / 2 ∧
    dist (localMinimizingMidpoint (I := I) center first last) last =
      dist first last / 2
  dsimp only [localMinimizingMidpoint, lower, firstCoordinate, lastCoordinate]
  constructor
  · calc
      dist first
          ((minimizingLowerPackage (I := I) center).radialPathBetween
            (extChartAt I center first) (extChartAt I center last)
            ((minimizingLowerPackage (I := I) center).time / 2)) =
          ((minimizingLowerPackage (I := I) center).time / 2) *
            Real.sqrt (Submission.NormalNeighborhood.coordinateEnergy
              I M center
              ((minimizingLowerPackage (I := I) center).initialState
                (extChartAt I center first) (extChartAt I center last))) := by
        simpa only [sub_zero] using hleftReal
      _ = (dist first last) / 2 := by
        rw [hfullReal]
        ring
  · calc
      dist
          ((minimizingLowerPackage (I := I) center).radialPathBetween
            (extChartAt I center first) (extChartAt I center last)
            ((minimizingLowerPackage (I := I) center).time / 2))
          last =
          ((minimizingLowerPackage (I := I) center).time -
              (minimizingLowerPackage (I := I) center).time / 2) *
            Real.sqrt (Submission.NormalNeighborhood.coordinateEnergy
              I M center
              ((minimizingLowerPackage (I := I) center).initialState
                (extChartAt I center first) (extChartAt I center last))) :=
        hrightReal
      _ = (dist first last) / 2 := by
        rw [hfullReal]
        ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem localMinimizingMidpoint_pairLength_le
    {center first middle last : M}
    (hfirst : first ∈ metricRadialSet (I := I) center)
    (hlast : last ∈ metricRadialSet (I := I) center) :
    dist first (localMinimizingMidpoint (I := I) center first last) +
        dist (localMinimizingMidpoint (I := I) center first last) last ≤
      dist first middle + dist middle last := by
  obtain ⟨hleft, hright⟩ :=
    localMinimizingMidpoint_half_distances
      (I := I) hfirst hlast
  rw [hleft, hright]
  calc
    dist first last / 2 + dist first last / 2 = dist first last := by ring
    _ ≤ dist first middle + dist middle last := dist_triangle _ _ _

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem localMinimizingMidpoint_pairLength_lt
    {center first middle last : M}
    (hfirst : first ∈ metricRadialSet (I := I) center)
    (hlast : last ∈ metricRadialSet (I := I) center)
    (hstrict : dist first last < dist first middle + dist middle last) :
    dist first (localMinimizingMidpoint (I := I) center first last) +
        dist (localMinimizingMidpoint (I := I) center first last) last <
      dist first middle + dist middle last := by
  obtain ⟨hleft, hright⟩ :=
    localMinimizingMidpoint_half_distances
      (I := I) hfirst hlast
  rw [hleft, hright]
  linarith

structure AlternatingBasedBrokenLoop (pairCount : ℕ) (base : M) where
  even : Fin (pairCount + 1) → M
  odd : Fin pairCount → M
  source : even 0 = base
  target : even (Fin.last pairCount) = base

namespace AlternatingBasedBrokenLoop

noncomputable def length {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base) : ℝ :=
  ∑ index : Fin pairCount,
    (dist (loop.even index.castSucc) (loop.odd index) +
      dist (loop.odd index) (loop.even index.succ))

structure OddReplacementData {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base) where
  center : Fin pairCount → M
  left_mem : ∀ index,
    loop.even index.castSucc ∈ metricRadialSet (I := I) (center index)
  right_mem : ∀ index,
    loop.even index.succ ∈ metricRadialSet (I := I) (center index)

noncomputable def replaceOdd {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base)
    (data : OddReplacementData (I := I) loop) :
    AlternatingBasedBrokenLoop (M := M) pairCount base where
  even := loop.even
  odd := fun index =>
    localMinimizingMidpoint (I := I) (data.center index)
      (loop.even index.castSucc) (loop.even index.succ)
  source := loop.source
  target := loop.target

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceOdd_length_le {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base)
    (data : OddReplacementData (I := I) loop) :
    (replaceOdd (I := I) loop data).length ≤ loop.length := by
  unfold length replaceOdd
  apply Finset.sum_le_sum
  intro index _
  exact localMinimizingMidpoint_pairLength_le
    (I := I) (data.left_mem index) (data.right_mem index)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceOdd_length_lt_of_strict {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base)
    (data : OddReplacementData (I := I) loop)
    (strictIndex : Fin pairCount)
    (hstrict :
      dist (loop.even strictIndex.castSucc) (loop.even strictIndex.succ) <
        dist (loop.even strictIndex.castSucc) (loop.odd strictIndex) +
          dist (loop.odd strictIndex) (loop.even strictIndex.succ)) :
    (replaceOdd (I := I) loop data).length < loop.length := by
  unfold length replaceOdd
  apply Finset.sum_lt_sum
  · intro index _
    exact localMinimizingMidpoint_pairLength_le
      (I := I) (data.left_mem index) (data.right_mem index)
  · exact ⟨strictIndex, Finset.mem_univ _,
      localMinimizingMidpoint_pairLength_lt
        (I := I) (data.left_mem strictIndex) (data.right_mem strictIndex)
        hstrict⟩

structure EvenReplacementData {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base) where
  center : Fin pairCount → M
  left_mem : ∀ index,
    loop.odd index.castSucc ∈ metricRadialSet (I := I) (center index)
  right_mem : ∀ index,
    loop.odd index.succ ∈ metricRadialSet (I := I) (center index)

noncomputable def replacementEvenVertex {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop) :
    Fin (pairCount + 2) → M :=
  Fin.cases (loop.even 0)
    (Fin.lastCases (loop.even (Fin.last (pairCount + 1)))
      (fun index =>
        localMinimizingMidpoint (I := I) (data.center index)
          (loop.odd index.castSucc) (loop.odd index.succ)))

noncomputable def replaceEven {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop) :
    AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base where
  even := replacementEvenVertex (I := I) loop data
  odd := loop.odd
  source := by
    simpa only [replacementEvenVertex, Fin.cases_zero] using loop.source
  target := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simpa only [replacementEvenVertex, Fin.cases_succ, Fin.lastCases_last]
      using loop.target

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceEven_interiorPairLength_le
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop)
    (index : Fin pairCount) :
    dist (loop.odd index.castSucc)
          ((replaceEven (I := I) loop data).even index.castSucc.succ) +
        dist ((replaceEven (I := I) loop data).even index.castSucc.succ)
          (loop.odd index.succ) ≤
      dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
        dist (loop.even index.castSucc.succ) (loop.odd index.succ) := by
  have hvertex :
      (replaceEven (I := I) loop data).even index.castSucc.succ =
        localMinimizingMidpoint (I := I) (data.center index)
          (loop.odd index.castSucc) (loop.odd index.succ) := by
    simp only [replaceEven, replacementEvenVertex, Fin.cases_succ,
      Fin.lastCases_castSucc]
  rw [hvertex]
  exact localMinimizingMidpoint_pairLength_le
    (I := I) (data.left_mem index) (data.right_mem index)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceEven_interiorPairLength_lt
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop)
    (index : Fin pairCount)
    (hstrict :
      dist (loop.odd index.castSucc) (loop.odd index.succ) <
        dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
          dist (loop.even index.castSucc.succ) (loop.odd index.succ)) :
    dist (loop.odd index.castSucc)
          ((replaceEven (I := I) loop data).even index.castSucc.succ) +
        dist ((replaceEven (I := I) loop data).even index.castSucc.succ)
          (loop.odd index.succ) <
      dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
        dist (loop.even index.castSucc.succ) (loop.odd index.succ) := by
  have hvertex :
      (replaceEven (I := I) loop data).even index.castSucc.succ =
        localMinimizingMidpoint (I := I) (data.center index)
          (loop.odd index.castSucc) (loop.odd index.succ) := by
    simp only [replaceEven, replacementEvenVertex, Fin.cases_succ,
      Fin.lastCases_castSucc]
  rw [hvertex]
  exact localMinimizingMidpoint_pairLength_lt
    (I := I) (data.left_mem index) (data.right_mem index) hstrict

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem length_eq_boundary_add_interior
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base) :
    loop.length =
      dist (loop.even 0) (loop.odd 0) +
        (∑ index : Fin pairCount,
          (dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
            dist (loop.even index.castSucc.succ) (loop.odd index.succ))) +
        dist (loop.odd (Fin.last pairCount))
          (loop.even (Fin.last (pairCount + 1))) := by
  unfold length
  rw [Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [Finset.sum_add_distrib]
  rw [show loop.even ((0 : Fin (pairCount + 1)).castSucc) =
      loop.even 0 by rfl]
  have hsucc :
      (∑ index : Fin pairCount,
        dist (loop.even index.succ.castSucc) (loop.odd index.succ)) =
      ∑ index : Fin pairCount,
        dist (loop.even index.castSucc.succ) (loop.odd index.succ) := by
    apply Finset.sum_congr rfl
    intro index _
    rw [show index.succ.castSucc = index.castSucc.succ by rfl]
  rw [hsucc]
  rw [show loop.even (Fin.last pairCount).succ =
      loop.even (Fin.last (pairCount + 1)) by rfl]
  ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceEven_length_le
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop) :
    (replaceEven (I := I) loop data).length ≤ loop.length := by
  rw [length_eq_boundary_add_interior, length_eq_boundary_add_interior]
  have hfirst :
      (replaceEven (I := I) loop data).even 0 = loop.even 0 := by
    simp only [replaceEven, replacementEvenVertex, Fin.cases_zero]
  have hlast :
      (replaceEven (I := I) loop data).even (Fin.last (pairCount + 1)) =
        loop.even (Fin.last (pairCount + 1)) := by
    conv_lhs =>
      rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [replaceEven, replacementEvenVertex, Fin.cases_succ,
      Fin.lastCases_last]
  rw [hfirst, hlast]
  have hodd :
      (replaceEven (I := I) loop data).odd = loop.odd := rfl
  rw [hodd]
  have hsum :
      (∑ index : Fin pairCount,
        (dist (loop.odd index.castSucc)
            ((replaceEven (I := I) loop data).even index.castSucc.succ) +
          dist ((replaceEven (I := I) loop data).even index.castSucc.succ)
            (loop.odd index.succ))) ≤
        ∑ index : Fin pairCount,
          (dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
            dist (loop.even index.castSucc.succ) (loop.odd index.succ)) := by
    apply Finset.sum_le_sum
    intro index _
    exact replaceEven_interiorPairLength_le (I := I) loop data index
  linarith

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceEven_length_lt_of_strict
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop)
    (strictIndex : Fin pairCount)
    (hstrict :
      dist (loop.odd strictIndex.castSucc) (loop.odd strictIndex.succ) <
        dist (loop.odd strictIndex.castSucc)
            (loop.even strictIndex.castSucc.succ) +
          dist (loop.even strictIndex.castSucc.succ)
            (loop.odd strictIndex.succ)) :
    (replaceEven (I := I) loop data).length < loop.length := by
  rw [length_eq_boundary_add_interior, length_eq_boundary_add_interior]
  have hfirst :
      (replaceEven (I := I) loop data).even 0 = loop.even 0 := by
    simp only [replaceEven, replacementEvenVertex, Fin.cases_zero]
  have hlast :
      (replaceEven (I := I) loop data).even (Fin.last (pairCount + 1)) =
        loop.even (Fin.last (pairCount + 1)) := by
    conv_lhs =>
      rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [replaceEven, replacementEvenVertex, Fin.cases_succ,
      Fin.lastCases_last]
  rw [hfirst, hlast]
  have hodd :
      (replaceEven (I := I) loop data).odd = loop.odd := rfl
  rw [hodd]
  have hsum :
      (∑ index : Fin pairCount,
        (dist (loop.odd index.castSucc)
            ((replaceEven (I := I) loop data).even index.castSucc.succ) +
          dist ((replaceEven (I := I) loop data).even index.castSucc.succ)
            (loop.odd index.succ))) <
        ∑ index : Fin pairCount,
          (dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
            dist (loop.even index.castSucc.succ) (loop.odd index.succ)) := by
    apply Finset.sum_lt_sum
    · intro index _
      exact replaceEven_interiorPairLength_le (I := I) loop data index
    · exact ⟨strictIndex, Finset.mem_univ _,
        replaceEven_interiorPairLength_lt
          (I := I) loop data strictIndex hstrict⟩
  linarith

noncomputable def IsOddReplacementCritical {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base) : Prop :=
  ∀ index : Fin pairCount,
    dist (loop.even index.castSucc) (loop.even index.succ) =
      dist (loop.even index.castSucc) (loop.odd index) +
        dist (loop.odd index) (loop.even index.succ)

noncomputable def IsEvenReplacementCritical {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base) : Prop :=
  ∀ index : Fin pairCount,
    dist (loop.odd index.castSucc) (loop.odd index.succ) =
      dist (loop.odd index.castSucc) (loop.even index.castSucc.succ) +
        dist (loop.even index.castSucc.succ) (loop.odd index.succ)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceOdd_length_lt_of_not_critical
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) pairCount base)
    (data : OddReplacementData (I := I) loop)
    (hcritical : ¬IsOddReplacementCritical loop) :
    (replaceOdd (I := I) loop data).length < loop.length := by
  classical
  unfold IsOddReplacementCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨index, hne⟩ := hcritical
  apply replaceOdd_length_lt_of_strict (I := I) loop data index
  exact lt_of_le_of_ne (dist_triangle _ _ _) hne

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replaceEven_length_lt_of_not_critical
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : EvenReplacementData (I := I) loop)
    (hcritical : ¬IsEvenReplacementCritical loop) :
    (replaceEven (I := I) loop data).length < loop.length := by
  classical
  unfold IsEvenReplacementCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨index, hne⟩ := hcritical
  apply replaceEven_length_lt_of_strict (I := I) loop data index
  exact lt_of_le_of_ne (dist_triangle _ _ _) hne

structure ReplacementCycleData {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base) where
  odd : OddReplacementData (I := I) loop
  even : EvenReplacementData (I := I) (replaceOdd (I := I) loop odd)

noncomputable def replacementCycle {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : ReplacementCycleData (I := I) loop) :
    AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base :=
  replaceEven (I := I) (replaceOdd (I := I) loop data.odd) data.even

noncomputable def IsReplacementCycleCritical {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : ReplacementCycleData (I := I) loop) : Prop :=
  IsOddReplacementCritical loop ∧
    IsEvenReplacementCritical (replaceOdd (I := I) loop data.odd)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replacementCycle_length_le
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : ReplacementCycleData (I := I) loop) :
    (replacementCycle (I := I) loop data).length ≤ loop.length := by
  exact (replaceEven_length_le
    (I := I) (replaceOdd (I := I) loop data.odd) data.even).trans
      (replaceOdd_length_le (I := I) loop data.odd)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replacementCycle_length_lt_of_not_critical
    {pairCount : ℕ} {base : M}
    (loop : AlternatingBasedBrokenLoop (M := M) (pairCount + 1) base)
    (data : ReplacementCycleData (I := I) loop)
    (hcritical : ¬IsReplacementCycleCritical (I := I) loop data) :
    (replacementCycle (I := I) loop data).length < loop.length := by
  rw [IsReplacementCycleCritical, not_and_or] at hcritical
  rcases hcritical with hodd | heven
  · exact (replaceEven_length_le
      (I := I) (replaceOdd (I := I) loop data.odd) data.even).trans_lt
        (replaceOdd_length_lt_of_not_critical
          (I := I) loop data.odd hodd)
  · exact (replaceEven_length_lt_of_not_critical
      (I := I) (replaceOdd (I := I) loop data.odd) data.even heven).trans_le
        (replaceOdd_length_le (I := I) loop data.odd)

noncomputable abbrev VertexData (pairCount : ℕ) :=
  (Fin (pairCount + 1) → M) × (Fin pairCount → M)

noncomputable def oddReplacementDomain {pairCount : ℕ}
    (center : Fin pairCount → M) : Set (VertexData (M := M) pairCount) :=
  {vertices | ∀ index,
    vertices.1 index.castSucc ∈
        metricRadialSet (I := I) (center index) ∧
      vertices.1 index.succ ∈
        metricRadialSet (I := I) (center index)}

noncomputable def replaceOddVertices {pairCount : ℕ}
    (center : Fin pairCount → M)
    (vertices : VertexData (M := M) pairCount) :
    VertexData (M := M) pairCount :=
  (vertices.1, fun index =>
    localMinimizingMidpoint (I := I) (center index)
      (vertices.1 index.castSucc) (vertices.1 index.succ))

noncomputable def IsBasedVertexData {pairCount : ℕ} (base : M)
    (vertices : VertexData (M := M) pairCount) : Prop :=
  vertices.1 0 = base ∧ vertices.1 (Fin.last pairCount) = base

noncomputable def vertexDataLength {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) : ℝ :=
  ∑ index : Fin pairCount,
    (dist (vertices.1 index.castSucc) (vertices.2 index) +
      dist (vertices.2 index) (vertices.1 index.succ))

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_vertexDataLength (pairCount : ℕ) :
    Continuous (vertexDataLength (M := M) :
      VertexData (M := M) pairCount → ℝ) := by
  unfold vertexDataLength
  fun_prop

noncomputable def boundedBasedVertexData (pairCount : ℕ) (base : M) (bound : ℝ) :
    Set (VertexData (M := M) pairCount) :=
  {vertices | IsBasedVertexData base vertices ∧
    vertexDataLength vertices ≤ bound}

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isCompact_boundedBasedVertexData
    (pairCount : ℕ) (base : M) (bound : ℝ) :
    IsCompact (boundedBasedVertexData (M := M) pairCount base bound) := by
  have hbased : IsClosed {vertices : VertexData (M := M) pairCount |
      IsBasedVertexData base vertices} := by
    unfold IsBasedVertexData
    exact (isClosed_eq
      ((continuous_apply 0).comp continuous_fst) continuous_const).inter
        (isClosed_eq
          ((continuous_apply (Fin.last pairCount)).comp continuous_fst)
          continuous_const)
  unfold boundedBasedVertexData
  exact hbased.isCompact.inter_right
    (isClosed_le (continuous_vertexDataLength pairCount) continuous_const)

set_option maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_replaceOddVertex {pairCount : ℕ}
    (center : Fin pairCount → M) (index : Fin pairCount) :
    ContinuousOn
      (fun vertices : VertexData (M := M) pairCount =>
        localMinimizingMidpoint (I := I) (center index)
          (vertices.1 index.castSucc) (vertices.1 index.succ))
      (oddReplacementDomain (I := I) center) := by
  let endpoints : VertexData (M := M) pairCount → M × M :=
    fun vertices =>
      (vertices.1 index.castSucc, vertices.1 index.succ)
  have hendpoints : Continuous endpoints := by
    exact ((continuous_apply index.castSucc).comp continuous_fst).prodMk
      ((continuous_apply index.succ).comp continuous_fst)
  have hmaps : MapsTo endpoints
      (oddReplacementDomain (I := I) center)
      (metricRadialSet (I := I) (center index) ×ˢ
        metricRadialSet (I := I) (center index)) := by
    intro vertices hvertices
    exact hvertices index
  change ContinuousOn
    ((fun endpoints : M × M =>
      localMinimizingMidpoint (I := I) (center index)
        endpoints.1 endpoints.2) ∘ endpoints)
    (oddReplacementDomain (I := I) center)
  exact (continuousOn_localMinimizingMidpoint
    (I := I) (center index)).comp hendpoints.continuousOn hmaps

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_replaceOddVertices {pairCount : ℕ}
    (center : Fin pairCount → M) :
    ContinuousOn
      (replaceOddVertices (I := I) center)
      (oddReplacementDomain (I := I) center) := by
  apply ContinuousOn.prodMk continuous_fst.continuousOn
  exact continuousOn_pi.2 fun index =>
    continuousOn_replaceOddVertex (I := I) center index

noncomputable def evenReplacementDomain {pairCount : ℕ}
    (center : Fin pairCount → M) :
    Set (VertexData (M := M) (pairCount + 1)) :=
  {vertices | ∀ index,
    vertices.2 index.castSucc ∈
        metricRadialSet (I := I) (center index) ∧
      vertices.2 index.succ ∈
        metricRadialSet (I := I) (center index)}

noncomputable def replacementEvenVertices {pairCount : ℕ}
    (center : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1)) :
    Fin (pairCount + 2) → M :=
  Fin.cases (vertices.1 0)
    (Fin.lastCases (vertices.1 (Fin.last (pairCount + 1)))
      (fun index =>
        localMinimizingMidpoint (I := I) (center index)
          (vertices.2 index.castSucc) (vertices.2 index.succ)))

noncomputable def replaceEvenVertices {pairCount : ℕ}
    (center : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1)) :
    VertexData (M := M) (pairCount + 1) :=
  (replacementEvenVertices (I := I) center vertices, vertices.2)

set_option maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_replacementEvenVertex {pairCount : ℕ}
    (center : Fin pairCount → M) (index : Fin (pairCount + 2)) :
    ContinuousOn
      (fun vertices : VertexData (M := M) (pairCount + 1) =>
        replacementEvenVertices (I := I) center vertices index)
      (evenReplacementDomain (I := I) center) := by
  unfold replacementEvenVertices
  refine Fin.cases ?_ (fun tail => Fin.lastCases ?_ (fun interior => ?_) tail) index
  · simp only [Fin.cases_zero]
    exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · simp only [Fin.cases_succ, Fin.lastCases_last]
    have hlast : Continuous
        (fun vertices : VertexData (M := M) (pairCount + 1) =>
          vertices.1 (Fin.last (pairCount + 1))) :=
      (continuous_apply (Fin.last (pairCount + 1))).comp continuous_fst
    exact hlast.continuousOn
  · simp only [Fin.cases_succ, Fin.lastCases_castSucc]
    let endpoints : VertexData (M := M) (pairCount + 1) → M × M :=
      fun vertices =>
        (vertices.2 interior.castSucc, vertices.2 interior.succ)
    have hendpoints : Continuous endpoints := by
      exact ((continuous_apply interior.castSucc).comp continuous_snd).prodMk
        ((continuous_apply interior.succ).comp continuous_snd)
    have hmaps : MapsTo endpoints
        (evenReplacementDomain (I := I) center)
        (metricRadialSet (I := I) (center interior) ×ˢ
          metricRadialSet (I := I) (center interior)) := by
      intro vertices hvertices
      exact hvertices interior
    change ContinuousOn
      ((fun endpoints : M × M =>
        localMinimizingMidpoint (I := I) (center interior)
          endpoints.1 endpoints.2) ∘ endpoints)
      (evenReplacementDomain (I := I) center)
    exact (continuousOn_localMinimizingMidpoint
      (I := I) (center interior)).comp hendpoints.continuousOn hmaps

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_replaceEvenVertices {pairCount : ℕ}
    (center : Fin pairCount → M) :
    ContinuousOn
      (replaceEvenVertices (I := I) center)
      (evenReplacementDomain (I := I) center) := by
  apply ContinuousOn.prodMk
  · exact continuousOn_pi.2 fun index =>
      continuousOn_replacementEvenVertex (I := I) center index
  · exact continuous_snd.continuousOn

noncomputable def replacementCycleDomain {pairCount : ℕ}
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M) :
    Set (VertexData (M := M) (pairCount + 1)) :=
  oddReplacementDomain (I := I) oddCenter ∩
    replaceOddVertices (I := I) oddCenter ⁻¹'
      evenReplacementDomain (I := I) evenCenter

noncomputable def replacementCycleVertices {pairCount : ℕ}
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1)) :
    VertexData (M := M) (pairCount + 1) :=
  replaceEvenVertices (I := I) evenCenter
    (replaceOddVertices (I := I) oddCenter vertices)

set_option maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem continuousOn_replacementCycleVertices {pairCount : ℕ}
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M) :
    ContinuousOn
      (replacementCycleVertices (I := I) oddCenter evenCenter)
      (replacementCycleDomain (I := I) oddCenter evenCenter) := by
  have hodd : ContinuousOn
      (replaceOddVertices (I := I) oddCenter)
      (replacementCycleDomain (I := I) oddCenter evenCenter) :=
    (continuousOn_replaceOddVertices (I := I) oddCenter).mono inter_subset_left
  have hmaps : MapsTo
      (replaceOddVertices (I := I) oddCenter)
      (replacementCycleDomain (I := I) oddCenter evenCenter)
      (evenReplacementDomain (I := I) evenCenter) :=
    inter_subset_right
  change ContinuousOn
    (replaceEvenVertices (I := I) evenCenter ∘
      replaceOddVertices (I := I) oddCenter)
    (replacementCycleDomain (I := I) oddCenter evenCenter)
  exact (continuousOn_replaceEvenVertices
    (I := I) evenCenter).comp hodd hmaps

noncomputable def loopOfVertexData {pairCount : ℕ} (base : M)
    (vertices : VertexData (M := M) pairCount)
    (hbased : IsBasedVertexData base vertices) :
    AlternatingBasedBrokenLoop (M := M) pairCount base where
  even := vertices.1
  odd := vertices.2
  source := hbased.1
  target := hbased.2

noncomputable def replacementCycleDataOfVertexData
    {pairCount : ℕ} (base : M)
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hdomain : vertices ∈
      replacementCycleDomain (I := I) oddCenter evenCenter) :
    ReplacementCycleData (I := I) (loopOfVertexData base vertices hbased) := by
  let loop := loopOfVertexData base vertices hbased
  let oddData : OddReplacementData (I := I) loop := {
    center := oddCenter
    left_mem := fun index => (hdomain.1 index).1
    right_mem := fun index => (hdomain.1 index).2 }
  let evenData : EvenReplacementData (I := I)
      (replaceOdd (I := I) loop oddData) := {
    center := evenCenter
    left_mem := fun index => (hdomain.2 index).1
    right_mem := fun index => (hdomain.2 index).2 }
  exact ⟨oddData, evenData⟩

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replacementCycleVertices_length_le
    {pairCount : ℕ} (base : M)
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hdomain : vertices ∈
      replacementCycleDomain (I := I) oddCenter evenCenter) :
    vertexDataLength
        (replacementCycleVertices (I := I) oddCenter evenCenter vertices) ≤
      vertexDataLength vertices := by
  let loop := loopOfVertexData base vertices hbased
  let data :=
    replacementCycleDataOfVertexData
      (I := I) base oddCenter evenCenter vertices hbased hdomain
  have hlength := replacementCycle_length_le (I := I) loop data
  change vertexDataLength
      ((replacementCycle (I := I) loop data).even,
        (replacementCycle (I := I) loop data).odd) ≤
    vertexDataLength (loop.even, loop.odd) at hlength
  have hsource : (loop.even, loop.odd) = vertices := rfl
  have htarget :
      ((replacementCycle (I := I) loop data).even,
        (replacementCycle (I := I) loop data).odd) =
      replacementCycleVertices (I := I) oddCenter evenCenter vertices := by
    apply Prod.ext
    · funext index
      rfl
    · funext index
      rfl
  rw [hsource, htarget] at hlength
  exact hlength

noncomputable def IsVertexReplacementCritical
    {pairCount : ℕ} (base : M)
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hdomain : vertices ∈
      replacementCycleDomain (I := I) oddCenter evenCenter) : Prop :=
  IsReplacementCycleCritical
    (I := I) (loopOfVertexData base vertices hbased)
      (replacementCycleDataOfVertexData
        (I := I) base oddCenter evenCenter vertices hbased hdomain)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M] in
theorem replacementCycleVertices_length_lt_of_not_critical
    {pairCount : ℕ} (base : M)
    (oddCenter : Fin (pairCount + 1) → M)
    (evenCenter : Fin pairCount → M)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hdomain : vertices ∈
      replacementCycleDomain (I := I) oddCenter evenCenter)
    (hcritical : ¬IsVertexReplacementCritical
      (I := I) base oddCenter evenCenter vertices hbased hdomain) :
    vertexDataLength
        (replacementCycleVertices (I := I) oddCenter evenCenter vertices) <
      vertexDataLength vertices := by
  let loop := loopOfVertexData base vertices hbased
  let data :=
    replacementCycleDataOfVertexData
      (I := I) base oddCenter evenCenter vertices hbased hdomain
  have hlength :=
    replacementCycle_length_lt_of_not_critical
      (I := I) loop data hcritical
  change vertexDataLength
      ((replacementCycle (I := I) loop data).even,
        (replacementCycle (I := I) loop data).odd) <
    vertexDataLength (loop.even, loop.odd) at hlength
  have hsource : (loop.even, loop.odd) = vertices := rfl
  have htarget :
      ((replacementCycle (I := I) loop data).even,
        (replacementCycle (I := I) loop data).odd) =
      replacementCycleVertices (I := I) oddCenter evenCenter vertices := by
    apply Prod.ext
    · funext index
      rfl
    · funext index
      rfl
  rw [hsource, htarget] at hlength
  exact hlength

end AlternatingBasedBrokenLoop

namespace ShortEndpointPair

noncomputable def set (radius : ℝ) : Set (M × M) :=
  {endpoints | dist endpoints.2 endpoints.1 ≤ radius}

noncomputable def map (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (state : ↥(boundedSpeedStates (I := I) (M := M) radius)) :
    ↥(set (M := M) radius) :=
  ⟨expMapEndpointPair (I := I) (M := M) state, by
    change dist
      (expMap (I := I) (M := M) state.1.1 state.1.2) state.1.1 ≤ radius
    have hbound := state.2
    change ‖state.1.2‖ ≤ radius at hbound
    let data := expMapRadialBallData_of_lt_globalInjectivityRadius
      (I := I) state.1.1 radius hradius hglobal
    exact (data.distance state.1.2 hbound).trans_le hbound⟩

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_map (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Continuous (map (I := I) (M := M) radius hradius hglobal) := by
  apply Continuous.subtype_mk
  simpa only [map, Function.comp_def] using
    (expMapEndpointPair_continuous (I := I) (M := M)).comp
      continuous_subtype_val

omit [CompleteSpace E] [Nonempty M] in
theorem injective_map (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Function.Injective
      (map (I := I) (M := M) radius hradius hglobal) := by
  intro first second hequal
  have hpair := congrArg Subtype.val hequal
  change expMapEndpointPair (I := I) (M := M) first.1 =
    expMapEndpointPair (I := I) (M := M) second.1 at hpair
  apply Subtype.ext
  obtain ⟨⟨firstBase, firstTangent⟩, hfirstBound⟩ := first
  obtain ⟨⟨secondBase, secondTangent⟩, hsecondBound⟩ := second
  change ‖firstTangent‖ ≤ radius at hfirstBound
  change ‖secondTangent‖ ≤ radius at hsecondBound
  change
    (firstBase, expMap (I := I) (M := M) firstBase firstTangent) =
      (secondBase, expMap (I := I) (M := M) secondBase secondTangent)
    at hpair
  have hbase : firstBase = secondBase := congrArg Prod.fst hpair
  subst secondBase
  have hendpoint :
      expMap (I := I) (M := M) firstBase firstTangent =
        expMap (I := I) (M := M) firstBase secondTangent :=
    congrArg Prod.snd hpair
  have htangent :
      firstTangent = secondTangent := by
    let data := expMapRadialBallData_of_lt_globalInjectivityRadius
      (I := I) firstBase radius hradius hglobal
    exact data.injective hfirstBound hsecondBound hendpoint
  subst secondTangent
  rfl

omit [CompleteSpace E] [Nonempty M] in
theorem surjective_map (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Function.Surjective
      (map (I := I) (M := M) radius hradius hglobal) := by
  rintro ⟨⟨base, endpoint⟩, hdistance⟩
  let data := expMapRadialBallData_of_lt_globalInjectivityRadius
    (I := I) base radius hradius hglobal
  obtain ⟨tangent, htangent, hendpoint⟩ :=
    data.cover endpoint hdistance
  refine ⟨⟨⟨base, tangent⟩, htangent⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext rfl hendpoint

noncomputable def homeomorph (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    ↥(boundedSpeedStates (I := I) (M := M) radius) ≃ₜ
      ↥(set (M := M) radius) := by
  letI : CompactSpace
      ↥(boundedSpeedStates (I := I) (M := M) radius) :=
    isCompact_iff_compactSpace.mp
      (boundedSpeedStates_isCompact (I := I) (M := M) radius)
  exact ((continuous_map (M := M) radius hradius hglobal).isClosedEmbedding
    (injective_map (I := I) radius hradius hglobal)).isEmbedding
      |>.toHomeomorphOfSurjective
        (surjective_map (I := I) radius hradius hglobal)

omit [CompleteSpace E] [Nonempty M] in
theorem homeomorph_apply (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (state : ↥(boundedSpeedStates (I := I) (M := M) radius)) :
    homeomorph (I := I) radius hradius hglobal state =
      map (I := I) radius hradius hglobal state := by
  rfl

noncomputable def tangentState (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) :
    TangentBundle I M :=
  (homeomorph (I := I) radius hradius hglobal).symm endpoints

omit [CompleteSpace E] [Nonempty M] in
theorem tangentState_endpointPair (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) :
    expMapEndpointPair (I := I) (M := M)
        (tangentState (I := I) radius hradius hglobal endpoints) =
      endpoints := by
  have happly :=
    (homeomorph (I := I) radius hradius hglobal).apply_symm_apply endpoints
  rw [homeomorph_apply] at happly
  exact congrArg Subtype.val happly

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_tangentState (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Continuous
      (tangentState (I := I) (M := M) radius hradius hglobal) := by
  change Continuous (fun endpoints =>
    ((homeomorph (I := I) radius hradius hglobal).symm endpoints :
      ↥(boundedSpeedStates (I := I) (M := M) radius)).1)
  exact continuous_subtype_val.comp
    (homeomorph (I := I) radius hradius hglobal).continuous_symm

noncomputable def midpoint (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) : M :=
  let state := tangentState (I := I) radius hradius hglobal endpoints
  expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2)

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_midpoint (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Continuous (midpoint (I := I) (M := M) radius hradius hglobal) := by
  let scaled : TangentBundle I M → TangentBundle I M :=
    fun state => Submission.GeodesicFlow.fiberScale I (1 / 2 : ℝ) state
  have hscaled : Continuous scaled := by
    exact (Submission.GeodesicFlow.fiberScale_joint_continuous I).comp
      (continuous_const.prodMk continuous_id)
  have hendpoint : Continuous
      (fun state : TangentBundle I M =>
        expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2)) := by
    change Continuous (fun state : TangentBundle I M =>
      (expMapEndpointPair (I := I) (M := M) (scaled state)).2)
    exact continuous_snd.comp
      ((expMapEndpointPair_continuous (I := I) (M := M)).comp hscaled)
  exact hendpoint.comp
    (continuous_tangentState (I := I) radius hradius hglobal)

omit [CompleteSpace E] [Nonempty M] in
theorem tangentState_base (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) :
    (tangentState (I := I) radius hradius hglobal endpoints).1 =
      endpoints.1.1 := by
  exact congrArg Prod.fst
    (tangentState_endpointPair
      (I := I) radius hradius hglobal endpoints)

omit [CompleteSpace E] [Nonempty M] in
theorem tangentState_endpoint (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) :
    expMap (I := I) (M := M)
        (tangentState (I := I) radius hradius hglobal endpoints).1
        (tangentState (I := I) radius hradius hglobal endpoints).2 =
      endpoints.1.2 := by
  exact congrArg Prod.snd
    (tangentState_endpointPair
      (I := I) radius hradius hglobal endpoints)

omit [CompleteSpace E] [Nonempty M] in
theorem tangentState_norm (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) :
    ‖(tangentState (I := I) radius hradius hglobal endpoints).2‖ =
      dist endpoints.1.1 endpoints.1.2 := by
  let state := tangentState (I := I) radius hradius hglobal endpoints
  let data := expMapRadialBallData_of_lt_globalInjectivityRadius
    (I := I) state.1 radius hradius hglobal
  have hstateBound := (homeomorph
    (I := I) radius hradius hglobal).symm endpoints |>.2
  change ‖state.2‖ ≤ radius at hstateBound
  have hdistance := data.distance state.2
    hstateBound
  have hpair :=
    tangentState_endpointPair
      (I := I) radius hradius hglobal endpoints
  have hbase :
      state.1 = endpoints.1.1 :=
    congrArg Prod.fst hpair
  have hendpoint :
      expMap (I := I) (M := M) state.1 state.2 = endpoints.1.2 :=
    congrArg Prod.snd hpair
  change ‖state.2‖ = dist endpoints.1.1 endpoints.1.2
  calc
    ‖state.2‖ =
        dist (expMap (I := I) (M := M) state.1 state.2) state.1 :=
      hdistance.symm
    _ = dist endpoints.1.2 endpoints.1.1 := by rw [hendpoint, hbase]
    _ = dist endpoints.1.1 endpoints.1.2 := dist_comm _ _

omit [CompleteSpace E] [Nonempty M] in
theorem dist_expMap_smul_le
    (base : M) (tangent : TangentSpace I base)
    {first second : ℝ}
    (_hfirst : 0 ≤ first) (hfirstSecond : first ≤ second) :
    dist
        (expMap (I := I) (M := M) base (first • tangent))
        (expMap (I := I) (M := M) base (second • tangent)) ≤
      (second - first) * ‖tangent‖ := by
  by_cases htangent : tangent = 0
  · subst tangent
    simp
  · let speed := ‖tangent‖
    let direction : TangentSpace I base := speed⁻¹ • tangent
    have hspeed : 0 < speed := norm_pos_iff.mpr htangent
    have hdirection : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspeed)]
      exact inv_mul_cancel₀ hspeed.ne'
    have hscale : speed • direction = tangent := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hspeed.ne', one_smul]
    have hfirstExp :
        expMap (I := I) (M := M) base (first • tangent) =
          geodesic (I := I) (M := M) base direction (first * speed) := by
      rw [← hscale, smul_smul, expMap_smul]
    have hsecondExp :
        expMap (I := I) (M := M) base (second • tangent) =
          geodesic (I := I) (M := M) base direction (second * speed) := by
      rw [← hscale, smul_smul, expMap_smul]
    rw [hfirstExp, hsecondExp]
    calc
      dist
          (geodesic (I := I) (M := M) base direction (first * speed))
          (geodesic (I := I) (M := M) base direction (second * speed)) ≤
          second * speed - first * speed :=
        dist_geodesic_le_time_sub
          (I := I) (M := M) base direction hdirection
            (mul_le_mul_of_nonneg_right hfirstSecond hspeed.le)
      _ = (second - first) * ‖tangent‖ := by
        dsimp only [speed]
        ring

omit [CompleteSpace E] [Nonempty M] in
theorem midpoint_half_distances (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(set (M := M) radius)) :
    dist endpoints.1.1
          (midpoint (I := I) radius hradius hglobal endpoints) =
        dist endpoints.1.1 endpoints.1.2 / 2 ∧
      dist (midpoint (I := I) radius hradius hglobal endpoints)
          endpoints.1.2 =
        dist endpoints.1.1 endpoints.1.2 / 2 := by
  let state := tangentState (I := I) radius hradius hglobal endpoints
  let halfState :=
    Submission.GeodesicFlow.fiberScale I (1 / 2 : ℝ) state
  have hpair :=
    tangentState_endpointPair
      (I := I) radius hradius hglobal endpoints
  have hbase :
      state.1 = endpoints.1.1 :=
    congrArg Prod.fst hpair
  have hendpoint :
      expMap (I := I) (M := M) state.1 state.2 = endpoints.1.2 :=
    congrArg Prod.snd hpair
  have hstateNorm :
      ‖state.2‖ = dist endpoints.1.1 endpoints.1.2 :=
    tangentState_norm (I := I) radius hradius hglobal endpoints
  have hstateBound :
      ‖state.2‖ ≤ radius :=
    (homeomorph (I := I) radius hradius hglobal).symm endpoints |>.2
  have hhalfNorm : ‖halfState.2‖ ≤ radius := by
    change ‖(1 / 2 : ℝ) • state.2‖ ≤ radius
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith [norm_nonneg state.2]
  let data := expMapRadialBallData_of_lt_globalInjectivityRadius
    (I := I) state.1 radius hradius hglobal
  have hhalfDistance := data.distance halfState.2 hhalfNorm
  have hfullDistance := data.distance state.2 hstateBound
  have hhalfDistance' :
      dist state.1
          (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2)) =
        ‖state.2‖ / 2 := by
    rw [dist_comm]
    change dist
        (expMap (I := I) (M := M) state.1 halfState.2) state.1 =
      ‖state.2‖ / 2
    rw [hhalfDistance]
    change ‖(1 / 2 : ℝ) • state.2‖ = ‖state.2‖ / 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    ring
  have hfullDistance' :
      dist state.1
          (expMap (I := I) (M := M) state.1 state.2) =
        ‖state.2‖ := by
    rw [dist_comm]
    exact hfullDistance
  have hfirst :
      dist endpoints.1.1
          (midpoint (I := I) radius hradius hglobal endpoints) =
        dist endpoints.1.1 endpoints.1.2 / 2 := by
    change dist endpoints.1.1
        (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2)) =
      dist endpoints.1.1 endpoints.1.2 / 2
    calc
      dist endpoints.1.1
          (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2)) =
          dist state.1
            (expMap (I := I) (M := M) state.1
              ((1 / 2 : ℝ) • state.2)) := by rw [hbase]
      _ = ‖state.2‖ / 2 := hhalfDistance'
      _ = dist endpoints.1.1 endpoints.1.2 / 2 := by rw [hstateNorm]
  refine ⟨hfirst, ?_⟩
  have hupper :=
    dist_expMap_smul_le
      (I := I) (M := M) state.1 state.2
        (first := (1 / 2 : ℝ)) (second := 1) (by norm_num) (by norm_num)
  have hlower :=
    dist_triangle state.1
      (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2))
      (expMap (I := I) (M := M) state.1 state.2)
  simp only [one_smul] at hupper
  rw [hfullDistance', hhalfDistance'] at hlower
  have hsecondState :
      dist
          (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2))
          (expMap (I := I) (M := M) state.1 state.2) =
        ‖state.2‖ / 2 := by
    linarith
  change dist
        (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2))
        endpoints.1.2 =
      dist endpoints.1.1 endpoints.1.2 / 2
  calc
    dist
        (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2))
        endpoints.1.2 =
        dist
          (expMap (I := I) (M := M) state.1 ((1 / 2 : ℝ) • state.2))
          (expMap (I := I) (M := M) state.1 state.2) := by rw [hendpoint]
    _ = ‖state.2‖ / 2 := hsecondState
    _ = dist endpoints.1.1 endpoints.1.2 / 2 := by rw [hstateNorm]

omit [CompleteSpace E] [Nonempty M] in
theorem midpoint_eq_expMap_half_of_map_eq (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (state : ↥(boundedSpeedStates (I := I) (M := M) radius))
    (endpoints : ↥(set (M := M) radius))
    (hmap :
      map (I := I) radius hradius hglobal state = endpoints) :
    midpoint (I := I) radius hradius hglobal endpoints =
      expMap (I := I) (M := M) state.1.1
        ((1 / 2 : ℝ) • state.1.2) := by
  have hstate :
      (homeomorph (I := I) radius hradius hglobal).symm endpoints =
        state := by
    apply (homeomorph (I := I) radius hradius hglobal).injective
    rw [(homeomorph
      (I := I) radius hradius hglobal).apply_symm_apply,
      homeomorph_apply, hmap]
  have hstateValue := congrArg Subtype.val hstate
  change expMap (I := I) (M := M)
      (tangentState (I := I) radius hradius hglobal endpoints).1
      ((1 / 2 : ℝ) •
        (tangentState (I := I) radius hradius hglobal endpoints).2) =
    expMap (I := I) (M := M) state.1.1
      ((1 / 2 : ℝ) • state.1.2)
  exact congrArg
    (fun tangentState : TangentBundle I M =>
      expMap (I := I) (M := M) tangentState.1
        ((1 / 2 : ℝ) • tangentState.2))
    hstateValue

noncomputable def midpointOrFirst (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : M × M) : M :=
  if hshort : dist endpoints.2 endpoints.1 ≤ radius then
    midpoint (I := I) radius hradius hglobal ⟨endpoints, hshort⟩
  else
    endpoints.1

omit [CompleteSpace E] [Nonempty M] in
theorem midpointOrFirst_eq (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : M × M)
    (hshort : dist endpoints.2 endpoints.1 ≤ radius) :
    midpointOrFirst (I := I) radius hradius hglobal endpoints =
      midpoint (I := I) radius hradius hglobal ⟨endpoints, hshort⟩ := by
  simp only [midpointOrFirst, dif_pos hshort]

omit [CompleteSpace E] [Nonempty M] in
theorem midpointOrFirst_half_distances (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : M × M)
    (hshort : dist endpoints.2 endpoints.1 ≤ radius) :
    dist endpoints.1
          (midpointOrFirst (I := I) radius hradius hglobal endpoints) =
        dist endpoints.1 endpoints.2 / 2 ∧
      dist (midpointOrFirst (I := I) radius hradius hglobal endpoints)
          endpoints.2 =
        dist endpoints.1 endpoints.2 / 2 := by
  rw [midpointOrFirst_eq
    (I := I) radius hradius hglobal endpoints hshort]
  exact midpoint_half_distances
    (I := I) radius hradius hglobal ⟨endpoints, hshort⟩

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_midpointOrFirst (radius bound : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) :
    ContinuousOn
      (midpointOrFirst (I := I) (M := M) radius hradius hglobal)
      (set (M := M) bound) := by
  rw [continuousOn_iff_continuous_restrict]
  let inclusion :
      ↥(set (M := M) bound) → ↥(set (M := M) radius) :=
    fun endpoints => ⟨endpoints, endpoints.2.trans hbound⟩
  have hinclusion : Continuous inclusion := by
    exact Continuous.subtype_mk continuous_subtype_val
      (fun endpoints => endpoints.2.trans hbound)
  have hcontinuous :
      Continuous (fun endpoints : ↥(set (M := M) bound) =>
        midpoint (I := I) radius hradius hglobal (inclusion endpoints)) :=
    (continuous_midpoint (I := I) radius hradius hglobal).comp hinclusion
  apply hcontinuous.congr
  intro endpoints
  exact (midpointOrFirst_eq
    (I := I) radius hradius hglobal endpoints
      (endpoints.2.trans hbound)).symm

end ShortEndpointPair

namespace GlobalReplacement

open AlternatingBasedBrokenLoop

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem pairLength_le_vertexDataLength {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount)
    (index : Fin pairCount) :
    dist (vertices.1 index.castSucc) (vertices.2 index) +
        dist (vertices.2 index) (vertices.1 index.succ) ≤
      vertexDataLength vertices := by
  unfold vertexDataLength
  exact Finset.single_le_sum
    (s := Finset.univ)
    (f := fun other : Fin pairCount =>
      dist (vertices.1 other.castSucc) (vertices.2 other) +
        dist (vertices.2 other) (vertices.1 other.succ))
    (fun other _ => add_nonneg dist_nonneg dist_nonneg)
    (Finset.mem_univ index)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem oddSkipDistance_le_vertexDataLength {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount)
    (index : Fin pairCount) :
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) ≤
      vertexDataLength vertices := by
  exact (dist_triangle _ (vertices.2 index) _).trans
    (pairLength_le_vertexDataLength vertices index)

noncomputable def replaceOddVertices {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) pairCount) :
    VertexData (M := M) pairCount :=
  (vertices.1, fun index =>
    ShortEndpointPair.midpointOrFirst
      (I := I) radius hradius hglobal
        (vertices.1 index.castSucc, vertices.1 index.succ))

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_based {pairCount : ℕ} (base : M)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) pairCount)
    (hbased : IsBasedVertexData base vertices) :
    IsBasedVertexData base
      (replaceOddVertices (I := I) radius hradius hglobal vertices) :=
  hbased

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_length_le {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) pairCount)
    (hlength : vertexDataLength vertices ≤ radius) :
    vertexDataLength
        (replaceOddVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataLength vertices := by
  unfold vertexDataLength replaceOddVertices
  apply Finset.sum_le_sum
  intro index _
  have hskip :
      dist (vertices.1 index.succ) (vertices.1 index.castSucc) ≤ radius := by
    rw [dist_comm]
    exact (oddSkipDistance_le_vertexDataLength vertices index).trans hlength
  obtain ⟨hleft, hright⟩ :=
    ShortEndpointPair.midpointOrFirst_half_distances
      (I := I) radius hradius hglobal
        (vertices.1 index.castSucc, vertices.1 index.succ) hskip
  rw [hleft, hright]
  calc
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 +
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 =
      dist (vertices.1 index.castSucc) (vertices.1 index.succ) := by ring
    _ ≤ dist (vertices.1 index.castSucc) (vertices.2 index) +
        dist (vertices.2 index) (vertices.1 index.succ) :=
      dist_triangle _ _ _

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replaceOddVertex {pairCount : ℕ}
    (radius bound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) (base : M) (index : Fin pairCount) :
    ContinuousOn
      (fun vertices : VertexData (M := M) pairCount =>
        (replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index)
      (boundedBasedVertexData (M := M) pairCount base bound) := by
  let endpoints : VertexData (M := M) pairCount → M × M :=
    fun vertices =>
      (vertices.1 index.castSucc, vertices.1 index.succ)
  have hendpoints : Continuous endpoints := by
    exact ((continuous_apply index.castSucc).comp continuous_fst).prodMk
      ((continuous_apply index.succ).comp continuous_fst)
  have hmaps : MapsTo endpoints
      (boundedBasedVertexData (M := M) pairCount base bound)
      (ShortEndpointPair.set (M := M) bound) := by
    intro vertices hvertices
    change dist (vertices.1 index.succ)
      (vertices.1 index.castSucc) ≤ bound
    rw [dist_comm]
    exact (oddSkipDistance_le_vertexDataLength vertices index).trans
      hvertices.2
  change ContinuousOn
    (ShortEndpointPair.midpointOrFirst
      (I := I) radius hradius hglobal ∘ endpoints)
    (boundedBasedVertexData (M := M) pairCount base bound)
  exact (ShortEndpointPair.continuousOn_midpointOrFirst
    (I := I) radius bound hradius hglobal hbound).comp
      hendpoints.continuousOn hmaps

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replaceOddVertices {pairCount : ℕ}
    (radius bound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) (base : M) :
    ContinuousOn
      (replaceOddVertices (I := I) radius hradius hglobal)
      (boundedBasedVertexData (M := M) pairCount base bound) := by
  apply ContinuousOn.prodMk continuous_fst.continuousOn
  exact continuousOn_pi.2 fun index =>
    continuousOn_replaceOddVertex
      (I := I) radius bound hradius hglobal hbound base index

noncomputable def replacementEvenVertices {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1)) :
    Fin (pairCount + 2) → M :=
  Fin.cases (vertices.1 0)
    (Fin.lastCases (vertices.1 (Fin.last (pairCount + 1)))
      (fun index =>
        ShortEndpointPair.midpointOrFirst
          (I := I) radius hradius hglobal
            (vertices.2 index.castSucc, vertices.2 index.succ)))

noncomputable def replaceEvenVertices {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1)) :
    VertexData (M := M) (pairCount + 1) :=
  (replacementEvenVertices (I := I) radius hradius hglobal vertices,
    vertices.2)

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_based {pairCount : ℕ} (base : M)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices) :
    IsBasedVertexData base
      (replaceEvenVertices (I := I) radius hradius hglobal vertices) := by
  constructor
  · simpa only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_zero] using hbased.1
  · change replacementEvenVertices
      (I := I) radius hradius hglobal vertices (Fin.last (pairCount + 1)) =
        base
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simpa only [replacementEvenVertices, Fin.cases_succ,
      Fin.lastCases_last] using hbased.2

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem vertexDataLength_eq_boundary_add_interior {pairCount : ℕ}
    (base : M) (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices) :
    vertexDataLength vertices =
      dist (vertices.1 0) (vertices.2 0) +
        (∑ index : Fin pairCount,
          (dist (vertices.2 index.castSucc)
              (vertices.1 index.castSucc.succ) +
            dist (vertices.1 index.castSucc.succ)
              (vertices.2 index.succ))) +
        dist (vertices.2 (Fin.last pairCount))
          (vertices.1 (Fin.last (pairCount + 1))) := by
  let loop := loopOfVertexData base vertices hbased
  exact loop.length_eq_boundary_add_interior

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem evenPairLength_le_vertexDataLength {pairCount : ℕ}
    (base : M) (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc)
          (vertices.1 index.castSucc.succ) +
        dist (vertices.1 index.castSucc.succ)
          (vertices.2 index.succ) ≤
      vertexDataLength vertices := by
  rw [vertexDataLength_eq_boundary_add_interior base vertices hbased]
  have hinterior :
      dist (vertices.2 index.castSucc)
            (vertices.1 index.castSucc.succ) +
          dist (vertices.1 index.castSucc.succ)
            (vertices.2 index.succ) ≤
        ∑ other : Fin pairCount,
          (dist (vertices.2 other.castSucc)
              (vertices.1 other.castSucc.succ) +
            dist (vertices.1 other.castSucc.succ)
              (vertices.2 other.succ)) := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun other : Fin pairCount =>
        dist (vertices.2 other.castSucc)
            (vertices.1 other.castSucc.succ) +
          dist (vertices.1 other.castSucc.succ)
            (vertices.2 other.succ))
      (fun other _ => add_nonneg dist_nonneg dist_nonneg)
      (Finset.mem_univ index)
  have hleftBoundary :
      0 ≤ dist (vertices.1 0) (vertices.2 0) := dist_nonneg
  have hrightBoundary :
      0 ≤ dist (vertices.2 (Fin.last pairCount))
        (vertices.1 (Fin.last (pairCount + 1))) := dist_nonneg
  linarith

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem evenSkipDistance_le_vertexDataLength {pairCount : ℕ}
    (base : M) (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc) (vertices.2 index.succ) ≤
      vertexDataLength vertices := by
  exact (dist_triangle _ (vertices.1 index.castSucc.succ) _).trans
    (evenPairLength_le_vertexDataLength base vertices hbased index)

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_length_le {pairCount : ℕ}
    (base : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hlength : vertexDataLength vertices ≤ radius) :
    vertexDataLength
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataLength vertices := by
  rw [vertexDataLength_eq_boundary_add_interior base
      (replaceEvenVertices (I := I) radius hradius hglobal vertices)
      (replaceEvenVertices_based
        (I := I) base radius hradius hglobal vertices hbased),
    vertexDataLength_eq_boundary_add_interior base vertices hbased]
  have hsource :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1 0 = vertices.1 0 := by
    simp only [replaceEvenVertices, replacementEvenVertices, Fin.cases_zero]
  have htarget :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          (Fin.last (pairCount + 1)) =
        vertices.1 (Fin.last (pairCount + 1)) := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_last]
    exact congrArg vertices.1 (show
      (Fin.last (pairCount + 1)) = (Fin.last pairCount).succ by rfl)
  have hodd :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).2 = vertices.2 := rfl
  rw [hsource, htarget, hodd]
  have hinterior :
      (∑ index : Fin pairCount,
        (dist (vertices.2 index.castSucc)
            ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ) +
          dist ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ)
            (vertices.2 index.succ))) ≤
        ∑ index : Fin pairCount,
          (dist (vertices.2 index.castSucc)
              (vertices.1 index.castSucc.succ) +
            dist (vertices.1 index.castSucc.succ)
              (vertices.2 index.succ)) := by
    apply Finset.sum_le_sum
    intro index _
    have hskip :
        dist (vertices.2 index.succ)
          (vertices.2 index.castSucc) ≤ radius := by
      rw [dist_comm]
      exact (evenSkipDistance_le_vertexDataLength
        base vertices hbased index).trans hlength
    obtain ⟨hleft, hright⟩ :=
      ShortEndpointPair.midpointOrFirst_half_distances
        (I := I) radius hradius hglobal
          (vertices.2 index.castSucc, vertices.2 index.succ) hskip
    have hreplacement :
        (replaceEvenVertices
          (I := I) radius hradius hglobal vertices).1
            index.castSucc.succ =
          ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.2 index.castSucc, vertices.2 index.succ) := by
      simp only [replaceEvenVertices, replacementEvenVertices,
        Fin.cases_succ, Fin.lastCases_castSucc]
    rw [hreplacement, hleft, hright]
    calc
      dist (vertices.2 index.castSucc) (vertices.2 index.succ) / 2 +
          dist (vertices.2 index.castSucc) (vertices.2 index.succ) / 2 =
        dist (vertices.2 index.castSucc) (vertices.2 index.succ) := by ring
      _ ≤ dist (vertices.2 index.castSucc)
            (vertices.1 index.castSucc.succ) +
          dist (vertices.1 index.castSucc.succ)
            (vertices.2 index.succ) :=
        dist_triangle _ _ _
  linarith

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replacementEvenVertex {pairCount : ℕ}
    (radius bound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) (base : M)
    (index : Fin (pairCount + 2)) :
    ContinuousOn
      (fun vertices : VertexData (M := M) (pairCount + 1) =>
        replacementEvenVertices
          (I := I) radius hradius hglobal vertices index)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound) := by
  unfold replacementEvenVertices
  refine Fin.cases ?_ (fun tail => Fin.lastCases ?_ (fun interior => ?_) tail) index
  · simp only [Fin.cases_zero]
    exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · simp only [Fin.cases_succ, Fin.lastCases_last]
    exact ((continuous_apply (Fin.last (pairCount + 1))).comp
      continuous_fst).continuousOn
  · simp only [Fin.cases_succ, Fin.lastCases_castSucc]
    let endpoints : VertexData (M := M) (pairCount + 1) → M × M :=
      fun vertices =>
        (vertices.2 interior.castSucc, vertices.2 interior.succ)
    have hendpoints : Continuous endpoints := by
      exact ((continuous_apply interior.castSucc).comp continuous_snd).prodMk
        ((continuous_apply interior.succ).comp continuous_snd)
    have hmaps : MapsTo endpoints
        (boundedBasedVertexData (M := M) (pairCount + 1) base bound)
        (ShortEndpointPair.set (M := M) bound) := by
      intro vertices hvertices
      change dist (vertices.2 interior.succ)
        (vertices.2 interior.castSucc) ≤ bound
      rw [dist_comm]
      exact (evenSkipDistance_le_vertexDataLength
        base vertices hvertices.1 interior).trans hvertices.2
    change ContinuousOn
      (ShortEndpointPair.midpointOrFirst
        (I := I) radius hradius hglobal ∘ endpoints)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound)
    exact (ShortEndpointPair.continuousOn_midpointOrFirst
      (I := I) radius bound hradius hglobal hbound).comp
        hendpoints.continuousOn hmaps

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replaceEvenVertices {pairCount : ℕ}
    (radius bound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) (base : M) :
    ContinuousOn
      (replaceEvenVertices (I := I) radius hradius hglobal)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound) := by
  apply ContinuousOn.prodMk
  · exact continuousOn_pi.2 fun index =>
      continuousOn_replacementEvenVertex
        (I := I) radius bound hradius hglobal hbound base index
  · exact continuous_snd.continuousOn

noncomputable def replacementCycleVertices {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1)) :
    VertexData (M := M) (pairCount + 1) :=
  replaceEvenVertices (I := I) radius hradius hglobal
    (replaceOddVertices (I := I) radius hradius hglobal vertices)

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_based {pairCount : ℕ}
    (base : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices) :
    IsBasedVertexData base
      (replacementCycleVertices
        (I := I) radius hradius hglobal vertices) := by
  exact replaceEvenVertices_based
    (I := I) base radius hradius hglobal
      (replaceOddVertices (I := I) radius hradius hglobal vertices)
      (replaceOddVertices_based
        (I := I) base radius hradius hglobal vertices hbased)

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_length_le {pairCount : ℕ}
    (base : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hlength : vertexDataLength vertices ≤ radius) :
    vertexDataLength
        (replacementCycleVertices
          (I := I) radius hradius hglobal vertices) ≤
      vertexDataLength vertices := by
  have hodd :=
    replaceOddVertices_length_le
      (I := I) radius hradius hglobal vertices hlength
  have hoddRadius :
      vertexDataLength
          (replaceOddVertices (I := I) radius hradius hglobal vertices) ≤
        radius :=
    hodd.trans hlength
  exact (replaceEvenVertices_length_le
    (I := I) base radius hradius hglobal
      (replaceOddVertices (I := I) radius hradius hglobal vertices)
      (replaceOddVertices_based
        (I := I) base radius hradius hglobal vertices hbased)
      hoddRadius).trans hodd

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_mapsTo {pairCount : ℕ}
    (base : M) (radius bound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) :
    MapsTo
      (replacementCycleVertices (I := I) radius hradius hglobal)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound) := by
  intro vertices hvertices
  refine ⟨replacementCycleVertices_based
    (I := I) base radius hradius hglobal vertices hvertices.1, ?_⟩
  exact (replacementCycleVertices_length_le
    (I := I) base radius hradius hglobal vertices hvertices.1
      (hvertices.2.trans hbound)).trans hvertices.2

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replacementCycleVertices {pairCount : ℕ}
    (base : M) (radius bound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hbound : bound ≤ radius) :
    ContinuousOn
      (replacementCycleVertices (I := I) radius hradius hglobal)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound) := by
  have hodd : ContinuousOn
      (replaceOddVertices (I := I) radius hradius hglobal)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound) :=
    continuousOn_replaceOddVertices
      (I := I) radius bound hradius hglobal hbound base
  have hoddMaps : MapsTo
      (replaceOddVertices (I := I) radius hradius hglobal)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound)
      (boundedBasedVertexData (M := M) (pairCount + 1) base bound) := by
    intro vertices hvertices
    exact ⟨replaceOddVertices_based
      (I := I) base radius hradius hglobal vertices hvertices.1,
      (replaceOddVertices_length_le
        (I := I) radius hradius hglobal vertices
          (hvertices.2.trans hbound)).trans hvertices.2⟩
  change ContinuousOn
    (replaceEvenVertices (I := I) radius hradius hglobal ∘
      replaceOddVertices (I := I) radius hradius hglobal)
    (boundedBasedVertexData (M := M) (pairCount + 1) base bound)
  exact (continuousOn_replaceEvenVertices
    (I := I) radius bound hradius hglobal hbound base).comp hodd hoddMaps

noncomputable def IsOddCritical {pairCount : ℕ}
    (vertices : VertexData (M := M) pairCount) : Prop :=
  ∀ index : Fin pairCount,
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) =
      dist (vertices.1 index.castSucc) (vertices.2 index) +
        dist (vertices.2 index) (vertices.1 index.succ)

noncomputable def IsEvenCritical {pairCount : ℕ}
    (vertices : VertexData (M := M) (pairCount + 1)) : Prop :=
  ∀ index : Fin pairCount,
    dist (vertices.2 index.castSucc) (vertices.2 index.succ) =
      dist (vertices.2 index.castSucc)
          (vertices.1 index.castSucc.succ) +
        dist (vertices.1 index.castSucc.succ)
          (vertices.2 index.succ)

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_pairLength_eq {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) pairCount)
    (hlength : vertexDataLength vertices ≤ radius)
    (index : Fin pairCount) :
    dist (vertices.1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) +
        dist ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          (vertices.1 index.succ) =
      dist (vertices.1 index.castSucc) (vertices.1 index.succ) := by
  have hskip :
      dist (vertices.1 index.succ)
          (vertices.1 index.castSucc) ≤ radius := by
    rw [dist_comm]
    exact (oddSkipDistance_le_vertexDataLength vertices index).trans hlength
  obtain ⟨hleft, hright⟩ :=
    ShortEndpointPair.midpointOrFirst_half_distances
      (I := I) radius hradius hglobal
        (vertices.1 index.castSucc, vertices.1 index.succ) hskip
  change
    dist (vertices.1 index.castSucc)
          (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.1 index.castSucc, vertices.1 index.succ)) +
        dist (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.1 index.castSucc, vertices.1 index.succ))
          (vertices.1 index.succ) =
      dist (vertices.1 index.castSucc) (vertices.1 index.succ)
  rw [hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_length_lt_of_not_critical {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) pairCount)
    (hlength : vertexDataLength vertices ≤ radius)
    (hcritical : ¬IsOddCritical vertices) :
    vertexDataLength
        (replaceOddVertices (I := I) radius hradius hglobal vertices) <
      vertexDataLength vertices := by
  classical
  unfold IsOddCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨strictIndex, hne⟩ := hcritical
  unfold vertexDataLength
  apply Finset.sum_lt_sum
  · intro index _
    change
      dist (vertices.1 index.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index) +
          dist ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index)
            (vertices.1 index.succ) ≤
        dist (vertices.1 index.castSucc) (vertices.2 index) +
          dist (vertices.2 index) (vertices.1 index.succ)
    rw [replaceOddVertices_pairLength_eq
      (I := I) radius hradius hglobal vertices hlength index]
    exact dist_triangle _ _ _
  · refine ⟨strictIndex, Finset.mem_univ _, ?_⟩
    change
      dist (vertices.1 strictIndex.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 strictIndex) +
          dist ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 strictIndex)
            (vertices.1 strictIndex.succ) <
        dist (vertices.1 strictIndex.castSucc) (vertices.2 strictIndex) +
          dist (vertices.2 strictIndex) (vertices.1 strictIndex.succ)
    rw [replaceOddVertices_pairLength_eq
      (I := I) radius hradius hglobal vertices hlength strictIndex]
    exact lt_of_le_of_ne (dist_triangle _ _ _) hne

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_interiorPairLength_eq {pairCount : ℕ}
    (base : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hlength : vertexDataLength vertices ≤ radius)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc)
          ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ) +
        dist ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ)
          (vertices.2 index.succ) =
      dist (vertices.2 index.castSucc) (vertices.2 index.succ) := by
  have hskip :
      dist (vertices.2 index.succ)
          (vertices.2 index.castSucc) ≤ radius := by
    rw [dist_comm]
    exact (evenSkipDistance_le_vertexDataLength
      base vertices hbased index).trans hlength
  obtain ⟨hleft, hright⟩ :=
    ShortEndpointPair.midpointOrFirst_half_distances
      (I := I) radius hradius hglobal
        (vertices.2 index.castSucc, vertices.2 index.succ) hskip
  have hreplacement :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          index.castSucc.succ =
        ShortEndpointPair.midpointOrFirst
          (I := I) radius hradius hglobal
            (vertices.2 index.castSucc, vertices.2 index.succ) := by
    simp only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_castSucc]
  rw [hreplacement, hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_length_lt_of_not_critical {pairCount : ℕ}
    (base : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hlength : vertexDataLength vertices ≤ radius)
    (hcritical : ¬IsEvenCritical vertices) :
    vertexDataLength
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) <
      vertexDataLength vertices := by
  classical
  unfold IsEvenCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨strictIndex, hne⟩ := hcritical
  rw [vertexDataLength_eq_boundary_add_interior base
      (replaceEvenVertices (I := I) radius hradius hglobal vertices)
      (replaceEvenVertices_based
        (I := I) base radius hradius hglobal vertices hbased),
    vertexDataLength_eq_boundary_add_interior base vertices hbased]
  have hsource :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1 0 = vertices.1 0 := by
    simp only [replaceEvenVertices, replacementEvenVertices, Fin.cases_zero]
  have htarget :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          (Fin.last (pairCount + 1)) =
        vertices.1 (Fin.last (pairCount + 1)) := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_last]
    exact congrArg vertices.1 (show
      Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl)
  have hodd :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).2 = vertices.2 := rfl
  rw [hsource, htarget, hodd]
  have hinterior :
      (∑ index : Fin pairCount,
        (dist (vertices.2 index.castSucc)
            ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ) +
          dist ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ)
            (vertices.2 index.succ))) <
        ∑ index : Fin pairCount,
          (dist (vertices.2 index.castSucc)
              (vertices.1 index.castSucc.succ) +
            dist (vertices.1 index.castSucc.succ)
              (vertices.2 index.succ)) := by
    apply Finset.sum_lt_sum
    · intro index _
      rw [replaceEvenVertices_interiorPairLength_eq
        (I := I) base radius hradius hglobal vertices hbased hlength index]
      exact dist_triangle _ _ _
    · refine ⟨strictIndex, Finset.mem_univ _, ?_⟩
      rw [replaceEvenVertices_interiorPairLength_eq
        (I := I) base radius hradius hglobal vertices hbased hlength
          strictIndex]
      exact lt_of_le_of_ne (dist_triangle _ _ _) hne
  linarith

noncomputable def IsCycleCritical {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1)) : Prop :=
  IsOddCritical vertices ∧
    IsEvenCritical
      (replaceOddVertices (I := I) radius hradius hglobal vertices)

omit [CompleteSpace E] [Nonempty M] in
theorem IsCycleCritical.exists_globalOrbit_around_odd
    {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hcritical : IsCycleCritical
      (I := I) radius hradius hglobal vertices)
    (index : Fin (pairCount + 1))
    (hfirst : vertices.1 index.castSucc ≠ vertices.2 index)
    (hlast : vertices.2 index ≠ vertices.1 index.succ) :
    ∃ (cut ε : ℝ) (curve : ℝ → M) (initial : TangentBundle I M),
      0 < ε ∧
        curve cut = vertices.2 index ∧
        ∀ time ∈ Icc (cut - ε) (cut + ε),
          (globalGeodesicOrbit (I := I) (M := M) initial time).1 =
            curve time := by
  exact exists_globalOrbit_around_middle_of_distance_add
    (I := I) hfirst hlast (hcritical.1 index)

omit [CompleteSpace E] [Nonempty M] in
theorem IsCycleCritical.exists_globalOrbit_around_even
    {pairCount : ℕ}
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hcritical : IsCycleCritical
      (I := I) radius hradius hglobal vertices)
    (index : Fin pairCount)
    (hfirst :
      (replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index.castSucc ≠
        (replaceOddVertices
          (I := I) radius hradius hglobal vertices).1
            index.castSucc.succ)
    (hlast :
      (replaceOddVertices
          (I := I) radius hradius hglobal vertices).1
            index.castSucc.succ ≠
        (replaceOddVertices
          (I := I) radius hradius hglobal vertices).2 index.succ) :
    ∃ (cut ε : ℝ) (curve : ℝ → M) (initial : TangentBundle I M),
      0 < ε ∧
        curve cut =
            (replaceOddVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ ∧
        ∀ time ∈ Icc (cut - ε) (cut + ε),
          (globalGeodesicOrbit (I := I) (M := M) initial time).1 =
            curve time := by
  exact exists_globalOrbit_around_middle_of_distance_add
    (I := I) hfirst hlast (hcritical.2 index)

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_length_lt_of_not_critical
    {pairCount : ℕ}
    (base : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hlength : vertexDataLength vertices ≤ radius)
    (hcritical : ¬IsCycleCritical
      (I := I) radius hradius hglobal vertices) :
    vertexDataLength
        (replacementCycleVertices
          (I := I) radius hradius hglobal vertices) <
      vertexDataLength vertices := by
  rw [IsCycleCritical, not_and_or] at hcritical
  rcases hcritical with hodd | heven
  · have hoddStrict :=
      replaceOddVertices_length_lt_of_not_critical
        (I := I) radius hradius hglobal vertices hlength hodd
    have hoddLength :
        vertexDataLength
            (replaceOddVertices (I := I) radius hradius hglobal vertices) ≤
          radius :=
      hoddStrict.le.trans hlength
    exact (replaceEvenVertices_length_le
      (I := I) base radius hradius hglobal
        (replaceOddVertices (I := I) radius hradius hglobal vertices)
        (replaceOddVertices_based
          (I := I) base radius hradius hglobal vertices hbased)
        hoddLength).trans_lt hoddStrict
  · have hoddLength :=
      replaceOddVertices_length_le
        (I := I) radius hradius hglobal vertices hlength
    have hoddRadius : vertexDataLength
        (replaceOddVertices (I := I) radius hradius hglobal vertices) ≤
          radius :=
      hoddLength.trans hlength
    exact (replaceEvenVertices_length_lt_of_not_critical
      (I := I) base radius hradius hglobal
        (replaceOddVertices (I := I) radius hradius hglobal vertices)
        (replaceOddVertices_based
          (I := I) base radius hradius hglobal vertices hbased)
        hoddRadius heven).trans_le hoddLength

noncomputable def IsFineVertexData {pairCount : ℕ} (edgeBound : ℝ)
    (vertices : VertexData (M := M) pairCount) : Prop :=
  ∀ index : Fin pairCount,
    dist (vertices.1 index.castSucc) (vertices.2 index) ≤ edgeBound ∧
      dist (vertices.2 index) (vertices.1 index.succ) ≤ edgeBound

noncomputable def fineBasedVertexData (pairCount : ℕ) (base : M)
    (edgeBound : ℝ) : Set (VertexData (M := M) pairCount) :=
  {vertices |
    IsBasedVertexData base vertices ∧ IsFineVertexData edgeBound vertices}

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isClosed_fineBasedVertexData
    (pairCount : ℕ) (base : M) (edgeBound : ℝ) :
    IsClosed (fineBasedVertexData
      (M := M) pairCount base edgeBound) := by
  have hbased : IsClosed {vertices : VertexData (M := M) pairCount |
      IsBasedVertexData base vertices} := by
    unfold IsBasedVertexData
    exact (isClosed_eq
      ((continuous_apply 0).comp continuous_fst) continuous_const).inter
        (isClosed_eq
          ((continuous_apply (Fin.last pairCount)).comp continuous_fst)
          continuous_const)
  have hedge : ∀ index : Fin pairCount,
      IsClosed {vertices : VertexData (M := M) pairCount |
        dist (vertices.1 index.castSucc) (vertices.2 index) ≤ edgeBound ∧
          dist (vertices.2 index) (vertices.1 index.succ) ≤ edgeBound} := by
    intro index
    have hleft : Continuous (fun vertices : VertexData (M := M) pairCount =>
        dist (vertices.1 index.castSucc) (vertices.2 index)) := by
      fun_prop
    have hright : Continuous (fun vertices : VertexData (M := M) pairCount =>
        dist (vertices.2 index) (vertices.1 index.succ)) := by
      fun_prop
    exact (isClosed_le hleft continuous_const).inter
      (isClosed_le hright continuous_const)
  have hfine : IsClosed {vertices : VertexData (M := M) pairCount |
      IsFineVertexData edgeBound vertices} := by
    unfold IsFineVertexData
    convert isClosed_iInter hedge using 1
    ext vertices
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  unfold fineBasedVertexData
  exact hbased.inter hfine

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isCompact_fineBasedVertexData
    (pairCount : ℕ) (base : M) (edgeBound : ℝ) :
    IsCompact (fineBasedVertexData
      (M := M) pairCount base edgeBound) :=
  (isClosed_fineBasedVertexData
    (M := M) pairCount base edgeBound).isCompact

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem oddSkipDistance_le_two_mul_of_fine {pairCount : ℕ}
    {edgeBound : ℝ} {vertices : VertexData (M := M) pairCount}
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) ≤
      2 * edgeBound := by
  calc
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) ≤
        dist (vertices.1 index.castSucc) (vertices.2 index) +
          dist (vertices.2 index) (vertices.1 index.succ) :=
      dist_triangle _ _ _
    _ ≤ edgeBound + edgeBound := add_le_add
      (hfine index).1 (hfine index).2
    _ = 2 * edgeBound := by ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem evenSkipDistance_le_two_mul_of_fine {pairCount : ℕ}
    {edgeBound : ℝ}
    {vertices : VertexData (M := M) (pairCount + 1)}
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc) (vertices.2 index.succ) ≤
      2 * edgeBound := by
  calc
    dist (vertices.2 index.castSucc) (vertices.2 index.succ) ≤
        dist (vertices.2 index.castSucc)
            (vertices.1 index.castSucc.succ) +
          dist (vertices.1 index.castSucc.succ)
            (vertices.2 index.succ) :=
      dist_triangle _ _ _
    _ ≤ edgeBound + edgeBound := by
      exact add_le_add
        (hfine index.castSucc).2
        (hfine index.succ).1
    _ = 2 * edgeBound := by ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_half_distances_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) =
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 ∧
      dist ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          (vertices.1 index.succ) =
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 := by
  have hskip :
      dist (vertices.1 index.succ)
          (vertices.1 index.castSucc) ≤ radius := by
    rw [dist_comm]
    exact (oddSkipDistance_le_two_mul_of_fine hfine index).trans htwo
  change
    dist (vertices.1 index.castSucc)
          (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.1 index.castSucc, vertices.1 index.succ)) =
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 ∧
      dist (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.1 index.castSucc, vertices.1 index.succ))
          (vertices.1 index.succ) =
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2
  exact ShortEndpointPair.midpointOrFirst_half_distances
    (I := I) radius hradius hglobal
      (vertices.1 index.castSucc, vertices.1 index.succ) hskip

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices) :
    IsFineVertexData edgeBound
      (replaceOddVertices (I := I) radius hradius hglobal vertices) := by
  intro index
  obtain ⟨hleft, hright⟩ :=
    replaceOddVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  have hskip :=
    oddSkipDistance_le_two_mul_of_fine hfine index
  constructor
  · change dist (vertices.1 index.castSucc)
      ((replaceOddVertices
        (I := I) radius hradius hglobal vertices).2 index) ≤ edgeBound
    rw [hleft]
    linarith
  · change dist
      ((replaceOddVertices
        (I := I) radius hradius hglobal vertices).2 index)
        (vertices.1 index.succ) ≤ edgeBound
    rw [hright]
    linarith

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_length_le_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataLength
        (replaceOddVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataLength vertices := by
  unfold vertexDataLength
  apply Finset.sum_le_sum
  intro index _
  obtain ⟨hleft, hright⟩ :=
    replaceOddVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  change
    dist (vertices.1 index.castSucc)
          ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index) +
        dist ((replaceOddVertices
            (I := I) radius hradius hglobal vertices).2 index)
          (vertices.1 index.succ) ≤
      dist (vertices.1 index.castSucc) (vertices.2 index) +
        dist (vertices.2 index) (vertices.1 index.succ)
  rw [hleft, hright]
  calc
    dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 +
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 =
      dist (vertices.1 index.castSucc) (vertices.1 index.succ) := by ring
    _ ≤ dist (vertices.1 index.castSucc) (vertices.2 index) +
        dist (vertices.2 index) (vertices.1 index.succ) :=
      dist_triangle _ _ _

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_length_lt_of_fine_not_critical {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) pairCount)
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsOddCritical vertices) :
    vertexDataLength
        (replaceOddVertices (I := I) radius hradius hglobal vertices) <
      vertexDataLength vertices := by
  classical
  unfold IsOddCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨strictIndex, hne⟩ := hcritical
  unfold vertexDataLength
  apply Finset.sum_lt_sum
  · intro index _
    obtain ⟨hleft, hright⟩ :=
      replaceOddVertices_half_distances_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
    change
      dist (vertices.1 index.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index) +
          dist ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 index)
            (vertices.1 index.succ) ≤
        dist (vertices.1 index.castSucc) (vertices.2 index) +
          dist (vertices.2 index) (vertices.1 index.succ)
    rw [hleft, hright]
    have htriangle :=
      dist_triangle (vertices.1 index.castSucc)
        (vertices.2 index) (vertices.1 index.succ)
    linarith
  · refine ⟨strictIndex, Finset.mem_univ _, ?_⟩
    obtain ⟨hleft, hright⟩ :=
      replaceOddVertices_half_distances_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine
          strictIndex
    change
      dist (vertices.1 strictIndex.castSucc)
            ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 strictIndex) +
          dist ((replaceOddVertices
              (I := I) radius hradius hglobal vertices).2 strictIndex)
            (vertices.1 strictIndex.succ) <
        dist (vertices.1 strictIndex.castSucc) (vertices.2 strictIndex) +
          dist (vertices.2 strictIndex) (vertices.1 strictIndex.succ)
    rw [hleft, hright]
    have hstrict :=
      lt_of_le_of_ne
        (dist_triangle (vertices.1 strictIndex.castSucc)
          (vertices.2 strictIndex) (vertices.1 strictIndex.succ)) hne
    linarith

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replaceOddVertices_fine {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius) :
    ContinuousOn
      (replaceOddVertices (I := I) radius hradius hglobal)
      (fineBasedVertexData (M := M) pairCount base edgeBound) := by
  apply ContinuousOn.prodMk continuous_fst.continuousOn
  exact continuousOn_pi.2 fun index => by
    let endpoints : VertexData (M := M) pairCount → M × M :=
      fun vertices =>
        (vertices.1 index.castSucc, vertices.1 index.succ)
    have hendpoints : Continuous endpoints := by
      exact ((continuous_apply index.castSucc).comp continuous_fst).prodMk
        ((continuous_apply index.succ).comp continuous_fst)
    have hmaps : MapsTo endpoints
        (fineBasedVertexData (M := M) pairCount base edgeBound)
        (ShortEndpointPair.set (M := M) radius) := by
      intro vertices hvertices
      change dist (vertices.1 index.succ)
        (vertices.1 index.castSucc) ≤ radius
      rw [dist_comm]
      exact (oddSkipDistance_le_two_mul_of_fine
        hvertices.2 index).trans htwo
    change ContinuousOn
      (ShortEndpointPair.midpointOrFirst
        (I := I) radius hradius hglobal ∘ endpoints)
      (fineBasedVertexData (M := M) pairCount base edgeBound)
    exact (ShortEndpointPair.continuousOn_midpointOrFirst
      (I := I) radius radius hradius hglobal le_rfl).comp
        hendpoints.continuousOn hmaps

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_half_distances_of_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc)
          ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ) =
        dist (vertices.2 index.castSucc) (vertices.2 index.succ) / 2 ∧
      dist ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ)
          (vertices.2 index.succ) =
        dist (vertices.2 index.castSucc) (vertices.2 index.succ) / 2 := by
  have hskip :
      dist (vertices.2 index.succ)
          (vertices.2 index.castSucc) ≤ radius := by
    rw [dist_comm]
    exact (evenSkipDistance_le_two_mul_of_fine hfine index).trans htwo
  have hreplacement :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          index.castSucc.succ =
        ShortEndpointPair.midpointOrFirst
          (I := I) radius hradius hglobal
            (vertices.2 index.castSucc, vertices.2 index.succ) := by
    simp only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_castSucc]
  rw [hreplacement]
  exact ShortEndpointPair.midpointOrFirst_half_distances
    (I := I) radius hradius hglobal
      (vertices.2 index.castSucc, vertices.2 index.succ) hskip

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices) :
    IsFineVertexData edgeBound
      (replaceEvenVertices (I := I) radius hradius hglobal vertices) := by
  intro index
  constructor
  · refine Fin.cases ?_ (fun tail => ?_) index
    · change dist
        ((replaceEvenVertices
          (I := I) radius hradius hglobal vertices).1 0)
          (vertices.2 0) ≤ edgeBound
      simp only [replaceEvenVertices, replacementEvenVertices, Fin.cases_zero]
      exact (hfine 0).1
    · obtain ⟨_, hright⟩ :=
        replaceEvenVertices_half_distances_of_fine
          (I := I) radius edgeBound hradius hglobal htwo vertices hfine tail
      have hskip :=
        evenSkipDistance_le_two_mul_of_fine hfine tail
      change dist
        ((replaceEvenVertices
          (I := I) radius hradius hglobal vertices).1
            tail.castSucc.succ)
          (vertices.2 tail.succ) ≤ edgeBound
      rw [hright]
      linarith
  · refine Fin.lastCases ?_ (fun initial => ?_) index
    · change dist (vertices.2 (Fin.last pairCount))
        ((replaceEvenVertices
          (I := I) radius hradius hglobal vertices).1
            (Fin.last pairCount).succ) ≤ edgeBound
      simp only [replaceEvenVertices, replacementEvenVertices,
        Fin.cases_succ, Fin.lastCases_last]
      exact (hfine (Fin.last pairCount)).2
    · obtain ⟨hleft, _⟩ :=
        replaceEvenVertices_half_distances_of_fine
          (I := I) radius edgeBound hradius hglobal htwo vertices hfine initial
      have hskip :=
        evenSkipDistance_le_two_mul_of_fine hfine initial
      change dist (vertices.2 initial.castSucc)
        ((replaceEvenVertices
          (I := I) radius hradius hglobal vertices).1
            initial.castSucc.succ) ≤ edgeBound
      rw [hleft]
      linarith

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_interiorPairLength_eq_of_fine
    {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices)
    (index : Fin pairCount) :
    dist (vertices.2 index.castSucc)
          ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ) +
        dist ((replaceEvenVertices
            (I := I) radius hradius hglobal vertices).1
              index.castSucc.succ)
          (vertices.2 index.succ) =
      dist (vertices.2 index.castSucc) (vertices.2 index.succ) := by
  obtain ⟨hleft, hright⟩ :=
    replaceEvenVertices_half_distances_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index
  rw [hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_length_le_of_fine {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataLength
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) ≤
      vertexDataLength vertices := by
  rw [vertexDataLength_eq_boundary_add_interior base
      (replaceEvenVertices (I := I) radius hradius hglobal vertices)
      (replaceEvenVertices_based
        (I := I) base radius hradius hglobal vertices hbased),
    vertexDataLength_eq_boundary_add_interior base vertices hbased]
  have hsource :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1 0 = vertices.1 0 := by
    simp only [replaceEvenVertices, replacementEvenVertices, Fin.cases_zero]
  have htarget :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          (Fin.last (pairCount + 1)) =
        vertices.1 (Fin.last (pairCount + 1)) := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_last]
    exact congrArg vertices.1 (show
      Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl)
  have hodd :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).2 = vertices.2 := rfl
  rw [hsource, htarget, hodd]
  have hinterior :
      (∑ index : Fin pairCount,
        (dist (vertices.2 index.castSucc)
            ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ) +
          dist ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ)
            (vertices.2 index.succ))) ≤
        ∑ index : Fin pairCount,
          (dist (vertices.2 index.castSucc)
              (vertices.1 index.castSucc.succ) +
            dist (vertices.1 index.castSucc.succ)
              (vertices.2 index.succ)) := by
    apply Finset.sum_le_sum
    intro index _
    rw [replaceEvenVertices_interiorPairLength_eq_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
    exact dist_triangle _ _ _
  linarith

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_length_lt_of_fine_not_critical
    {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsEvenCritical vertices) :
    vertexDataLength
        (replaceEvenVertices (I := I) radius hradius hglobal vertices) <
      vertexDataLength vertices := by
  classical
  unfold IsEvenCritical at hcritical
  rw [not_forall] at hcritical
  obtain ⟨strictIndex, hne⟩ := hcritical
  rw [vertexDataLength_eq_boundary_add_interior base
      (replaceEvenVertices (I := I) radius hradius hglobal vertices)
      (replaceEvenVertices_based
        (I := I) base radius hradius hglobal vertices hbased),
    vertexDataLength_eq_boundary_add_interior base vertices hbased]
  have hsource :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1 0 = vertices.1 0 := by
    simp only [replaceEvenVertices, replacementEvenVertices, Fin.cases_zero]
  have htarget :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).1
          (Fin.last (pairCount + 1)) =
        vertices.1 (Fin.last (pairCount + 1)) := by
    rw [show Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl]
    simp only [replaceEvenVertices, replacementEvenVertices,
      Fin.cases_succ, Fin.lastCases_last]
    exact congrArg vertices.1 (show
      Fin.last (pairCount + 1) = (Fin.last pairCount).succ by rfl)
  have hodd :
      (replaceEvenVertices
        (I := I) radius hradius hglobal vertices).2 = vertices.2 := rfl
  rw [hsource, htarget, hodd]
  have hinterior :
      (∑ index : Fin pairCount,
        (dist (vertices.2 index.castSucc)
            ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ) +
          dist ((replaceEvenVertices
              (I := I) radius hradius hglobal vertices).1
                index.castSucc.succ)
            (vertices.2 index.succ))) <
        ∑ index : Fin pairCount,
          (dist (vertices.2 index.castSucc)
              (vertices.1 index.castSucc.succ) +
            dist (vertices.1 index.castSucc.succ)
              (vertices.2 index.succ)) := by
    apply Finset.sum_lt_sum
    · intro index _
      rw [replaceEvenVertices_interiorPairLength_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine index]
      exact dist_triangle _ _ _
    · refine ⟨strictIndex, Finset.mem_univ _, ?_⟩
      rw [replaceEvenVertices_interiorPairLength_eq_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine
          strictIndex]
      exact lt_of_le_of_ne (dist_triangle _ _ _) hne
  linarith

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replaceEvenVertices_fine {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius) :
    ContinuousOn
      (replaceEvenVertices (I := I) radius hradius hglobal)
      (fineBasedVertexData (M := M) (pairCount + 1) base edgeBound) := by
  apply ContinuousOn.prodMk
  · exact continuousOn_pi.2 fun index => by
      unfold replacementEvenVertices
      refine Fin.cases ?_
        (fun tail => Fin.lastCases ?_ (fun interior => ?_) tail) index
      · simp only [Fin.cases_zero]
        exact ((continuous_apply 0).comp continuous_fst).continuousOn
      · simp only [Fin.cases_succ, Fin.lastCases_last]
        exact ((continuous_apply (Fin.last (pairCount + 1))).comp
          continuous_fst).continuousOn
      · simp only [Fin.cases_succ, Fin.lastCases_castSucc]
        let endpoints :
            VertexData (M := M) (pairCount + 1) → M × M :=
          fun vertices =>
            (vertices.2 interior.castSucc, vertices.2 interior.succ)
        have hendpoints : Continuous endpoints := by
          exact
            ((continuous_apply interior.castSucc).comp continuous_snd).prodMk
              ((continuous_apply interior.succ).comp continuous_snd)
        have hmaps : MapsTo endpoints
            (fineBasedVertexData
              (M := M) (pairCount + 1) base edgeBound)
            (ShortEndpointPair.set (M := M) radius) := by
          intro vertices hvertices
          change dist (vertices.2 interior.succ)
            (vertices.2 interior.castSucc) ≤ radius
          rw [dist_comm]
          exact (evenSkipDistance_le_two_mul_of_fine
            hvertices.2 interior).trans htwo
        change ContinuousOn
          (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal ∘ endpoints)
          (fineBasedVertexData
            (M := M) (pairCount + 1) base edgeBound)
        exact (ShortEndpointPair.continuousOn_midpointOrFirst
          (I := I) radius radius hradius hglobal le_rfl).comp
            hendpoints.continuousOn hmaps
  · exact continuous_snd.continuousOn

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_fine {pairCount : ℕ}
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hfine : IsFineVertexData edgeBound vertices) :
    IsFineVertexData edgeBound
      (replacementCycleVertices
        (I := I) radius hradius hglobal vertices) := by
  have hoddFine :=
    replaceOddVertices_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine
  exact replaceEvenVertices_fine
    (I := I) radius edgeBound hradius hglobal htwo
      (replaceOddVertices (I := I) radius hradius hglobal vertices)
      hoddFine

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_length_le_of_fine {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hfine : IsFineVertexData edgeBound vertices) :
    vertexDataLength
        (replacementCycleVertices
          (I := I) radius hradius hglobal vertices) ≤
      vertexDataLength vertices := by
  have hoddFine :=
    replaceOddVertices_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine
  have hoddLength :=
    replaceOddVertices_length_le_of_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hfine
  exact (replaceEvenVertices_length_le_of_fine
    (I := I) base radius edgeBound hradius hglobal htwo
      (replaceOddVertices (I := I) radius hradius hglobal vertices)
      (replaceOddVertices_based
        (I := I) base radius hradius hglobal vertices hbased)
      hoddFine).trans hoddLength

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_length_lt_of_fine_not_critical
    {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (vertices : VertexData (M := M) (pairCount + 1))
    (hbased : IsBasedVertexData base vertices)
    (hfine : IsFineVertexData edgeBound vertices)
    (hcritical : ¬IsCycleCritical
      (I := I) radius hradius hglobal vertices) :
    vertexDataLength
        (replacementCycleVertices
          (I := I) radius hradius hglobal vertices) <
      vertexDataLength vertices := by
  rw [IsCycleCritical, not_and_or] at hcritical
  rcases hcritical with hodd | heven
  · exact (replaceEvenVertices_length_le_of_fine
      (I := I) base radius edgeBound hradius hglobal htwo
        (replaceOddVertices (I := I) radius hradius hglobal vertices)
        (replaceOddVertices_based
          (I := I) base radius hradius hglobal vertices hbased)
        (replaceOddVertices_fine
          (I := I) radius edgeBound hradius hglobal htwo vertices
            hfine)).trans_lt
      (replaceOddVertices_length_lt_of_fine_not_critical
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine hodd)
  · exact (replaceEvenVertices_length_lt_of_fine_not_critical
      (I := I) base radius edgeBound hradius hglobal htwo
        (replaceOddVertices (I := I) radius hradius hglobal vertices)
        (replaceOddVertices_based
          (I := I) base radius hradius hglobal vertices hbased)
        (replaceOddVertices_fine
          (I := I) radius edgeBound hradius hglobal htwo vertices hfine)
        heven).trans_le
      (replaceOddVertices_length_le_of_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hfine)

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_mapsTo_fine {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius) :
    MapsTo
      (replacementCycleVertices (I := I) radius hradius hglobal)
      (fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound)
      (fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound) := by
  intro vertices hvertices
  exact ⟨replacementCycleVertices_based
      (I := I) base radius hradius hglobal vertices hvertices.1,
    replacementCycleVertices_fine
      (I := I) radius edgeBound hradius hglobal htwo vertices hvertices.2⟩

omit [CompleteSpace E] [Nonempty M] in
theorem continuousOn_replacementCycleVertices_fine {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius) :
    ContinuousOn
      (replacementCycleVertices (I := I) radius hradius hglobal)
      (fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound) := by
  have hodd :=
    continuousOn_replaceOddVertices_fine
      (I := I) (pairCount := pairCount + 1)
        base radius edgeBound hradius hglobal htwo
  have hoddMaps : MapsTo
      (replaceOddVertices (I := I) radius hradius hglobal)
      (fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound)
      (fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound) := by
    intro vertices hvertices
    exact ⟨replaceOddVertices_based
        (I := I) base radius hradius hglobal vertices hvertices.1,
      replaceOddVertices_fine
        (I := I) radius edgeBound hradius hglobal htwo vertices hvertices.2⟩
  change ContinuousOn
    (replaceEvenVertices (I := I) radius hradius hglobal ∘
      replaceOddVertices (I := I) radius hradius hglobal)
    (fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound)
  exact (continuousOn_replaceEvenVertices_fine
    (I := I) base radius edgeBound hradius hglobal htwo).comp hodd hoddMaps

end GlobalReplacement

section AbstractReplacementMinimax

variable
  {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}

structure ReplacementMinimaxSequence
    (compactSet : Set X) (replacement : X → X) (energy : X → ℝ) where
  slice : ℕ → unitInterval → X
  slice_mem : ∀ index parameter, slice index parameter ∈ compactSet
  next : ∀ index parameter,
    slice (index + 1) parameter = replacement (slice index parameter)
  maximum : ℕ → unitInterval
  isMaximum : ∀ index parameter,
    energy (slice index parameter) ≤ energy (slice index (maximum index))

namespace ReplacementMinimaxSequence

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem iterate_mem
    (initial : unitInterval → X)
    (hinitial : ∀ parameter, initial parameter ∈ compactSet)
    (hmaps : MapsTo replacement compactSet compactSet) :
    ∀ index parameter,
      replacement^[index] (initial parameter) ∈ compactSet := by
  intro index
  induction index with
  | zero =>
      intro parameter
      simpa using hinitial parameter
  | succ index induction =>
      intro parameter
      rw [Function.iterate_succ_apply']
      exact hmaps (induction parameter)

omit [FirstCountableTopology X] in
theorem continuous_iterate_comp
    (initial : unitInterval → X)
    (hinitial : ∀ parameter, initial parameter ∈ compactSet)
    (hcontinuousInitial : Continuous initial)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hmaps : MapsTo replacement compactSet compactSet) :
    ∀ index, Continuous (fun parameter =>
      replacement^[index] (initial parameter)) := by
  intro index
  induction index with
  | zero =>
      simpa using hcontinuousInitial
  | succ index induction =>
      rw [show (fun parameter =>
        replacement^[index + 1] (initial parameter)) =
          replacement ∘ (fun parameter =>
            replacement^[index] (initial parameter)) by
        funext parameter
        rw [Function.iterate_succ_apply']
        rfl]
      exact hcontinuousReplacement.comp_continuous induction
        (iterate_mem initial hinitial hmaps index)

noncomputable def ofIterate
    (initial : unitInterval → X)
    (hinitial : ∀ parameter, initial parameter ∈ compactSet)
    (hcontinuousInitial : Continuous initial)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet) :
    ReplacementMinimaxSequence compactSet replacement energy := by
  let slice : ℕ → unitInterval → X := fun index parameter =>
    replacement^[index] (initial parameter)
  have hsliceMem : ∀ index parameter, slice index parameter ∈ compactSet :=
    iterate_mem initial hinitial hmaps
  have hsliceContinuous : ∀ index, Continuous (slice index) :=
    continuous_iterate_comp initial hinitial hcontinuousInitial
      hcontinuousReplacement hmaps
  have hmaximum : ∀ index, ∃ maximum : unitInterval,
      ∀ parameter, energy (slice index parameter) ≤
        energy (slice index maximum) := by
    intro index
    have henergySlice : Continuous (fun parameter =>
        energy (slice index parameter)) :=
      hcontinuousEnergy.comp_continuous (hsliceContinuous index)
        (hsliceMem index)
    obtain ⟨maximum, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn
        (Set.univ_nonempty : (Set.univ : Set unitInterval).Nonempty)
        henergySlice.continuousOn
    exact ⟨maximum, fun parameter => hmax (Set.mem_univ parameter)⟩
  exact {
    slice := slice
    slice_mem := hsliceMem
    next := by
      intro index parameter
      dsimp only [slice]
      rw [Function.iterate_succ_apply']
    maximum := fun index => Classical.choose (hmaximum index)
    isMaximum := by
      intro index parameter
      exact Classical.choose_spec (hmaximum index) parameter }

noncomputable def width
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (index : ℕ) : ℝ :=
  energy (sequence.slice index (sequence.maximum index))

noncomputable def precritical
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (index : ℕ) : X :=
  sequence.slice index (sequence.maximum (index + 1))

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem width_succ_le
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (index : ℕ) :
    sequence.width (index + 1) ≤ sequence.width index := by
  calc
    sequence.width (index + 1) =
        energy (replacement (sequence.precritical index)) := by
      rw [width, precritical, sequence.next]
    _ ≤ energy (sequence.precritical index) :=
      hnonincreasing _ (sequence.slice_mem _ _)
    _ ≤ sequence.width index :=
      sequence.isMaximum index (sequence.maximum (index + 1))

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem width_antitone
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point) :
    Antitone sequence.width :=
  antitone_nat_of_succ_le (sequence.width_succ_le hnonincreasing)

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem precritical_gap_nonnegative
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (index : ℕ) :
    0 ≤ energy (sequence.precritical index) -
      energy (replacement (sequence.precritical index)) := by
  exact sub_nonneg.mpr
    (hnonincreasing _ (sequence.slice_mem _ _))

omit [TopologicalSpace X] [FirstCountableTopology X] in
theorem precritical_gap_le_width_drop
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (index : ℕ) :
    energy (sequence.precritical index) -
        energy (replacement (sequence.precritical index)) ≤
      sequence.width index - sequence.width (index + 1) := by
  have hprecritical :=
    sequence.isMaximum index (sequence.maximum (index + 1))
  have hprecritical' :
      energy (sequence.precritical index) ≤ sequence.width index := by
    simpa only [precritical, width] using hprecritical
  have hnext :
      energy (replacement (sequence.precritical index)) =
        sequence.width (index + 1) := by
    rw [width, precritical, sequence.next]
  linarith

set_option maxHeartbeats 500000 in
theorem exists_critical_limit
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (lower : ℝ) (hlower : ∀ point ∈ compactSet, lower ≤ energy point)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point) :
    ∃ point ∈ compactSet, critical point := by
  have hwidthAntitone := sequence.width_antitone hnonincreasing
  have hwidthLower : ∀ index, lower ≤ sequence.width index :=
    fun index => hlower _ (sequence.slice_mem _ _)
  have hwidthDrop :
      Tendsto
        (fun index => sequence.width index - sequence.width (index + 1))
        atTop (𝓝 0) :=
    antitone_succ_sub_tendsto_zero
      sequence.width hwidthAntitone lower hwidthLower
  have hgap :
      Tendsto
        (fun index =>
          energy (sequence.precritical index) -
            energy (replacement (sequence.precritical index)))
        atTop (𝓝 0) := by
    exact squeeze_zero
      (sequence.precritical_gap_nonnegative hnonincreasing)
      sequence.precritical_gap_le_width_drop hwidthDrop
  obtain ⟨point, hpoint, subsequence, hsubsequence, hpointLimit⟩ :=
    hcompact.tendsto_subseq (fun index =>
      sequence.slice_mem index (sequence.maximum (index + 1)))
  have hgapSubsequence :
      Tendsto
        (fun index =>
          energy (sequence.precritical (subsequence index)) -
            energy (replacement (sequence.precritical (subsequence index))))
        atTop (𝓝 0) :=
    hgap.comp hsubsequence.tendsto_atTop
  have hgapPoint :
      Tendsto
        (fun index =>
          energy (sequence.precritical (subsequence index)) -
            energy (replacement (sequence.precritical (subsequence index))))
        atTop
        (𝓝 (energy point - energy (replacement point))) := by
    have hgapContinuous : ContinuousOn
        (fun point => energy point - energy (replacement point))
        compactSet :=
      hcontinuousEnergy.sub
        (hcontinuousEnergy.comp hcontinuousReplacement hmaps)
    have hpointLimitWithin :
        Tendsto
          (fun index => sequence.precritical (subsequence index))
          atTop (𝓝[compactSet] point) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hpointLimit, Eventually.of_forall fun index =>
        sequence.slice_mem _ _⟩
    exact (hgapContinuous point hpoint).tendsto.comp hpointLimitWithin
  have hzero :
      energy point - energy (replacement point) = 0 :=
    tendsto_nhds_unique hgapPoint hgapSubsequence
  refine ⟨point, hpoint, ?_⟩
  by_contra hnotCritical
  have hdecrease := hstrict point hpoint hnotCritical
  linarith

theorem exists_critical_limit_of_width_lower
    (sequence : ReplacementMinimaxSequence compactSet replacement energy)
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (lower : ℝ) (hwidthLower : ∀ index, lower ≤ sequence.width index)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point) :
    ∃ point ∈ compactSet, critical point ∧ lower ≤ energy point := by
  have hwidthAntitone := sequence.width_antitone hnonincreasing
  have hwidthDrop :
      Tendsto
        (fun index => sequence.width index - sequence.width (index + 1))
        atTop (𝓝 0) :=
    antitone_succ_sub_tendsto_zero
      sequence.width hwidthAntitone lower hwidthLower
  have hgap :
      Tendsto
        (fun index =>
          energy (sequence.precritical index) -
            energy (replacement (sequence.precritical index)))
        atTop (𝓝 0) := by
    exact squeeze_zero
      (sequence.precritical_gap_nonnegative hnonincreasing)
      sequence.precritical_gap_le_width_drop hwidthDrop
  obtain ⟨point, hpoint, subsequence, hsubsequence, hpointLimit⟩ :=
    hcompact.tendsto_subseq (fun index =>
      sequence.slice_mem index (sequence.maximum (index + 1)))
  have hgapSubsequence :
      Tendsto
        (fun index =>
          energy (sequence.precritical (subsequence index)) -
            energy (replacement (sequence.precritical (subsequence index))))
        atTop (𝓝 0) :=
    hgap.comp hsubsequence.tendsto_atTop
  have hpointLimitWithin :
      Tendsto
        (fun index => sequence.precritical (subsequence index))
        atTop (𝓝[compactSet] point) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hpointLimit, Eventually.of_forall fun index =>
      sequence.slice_mem _ _⟩
  have hgapPoint :
      Tendsto
        (fun index =>
          energy (sequence.precritical (subsequence index)) -
            energy (replacement (sequence.precritical (subsequence index))))
        atTop
        (𝓝 (energy point - energy (replacement point))) := by
    have hgapContinuous : ContinuousOn
        (fun point => energy point - energy (replacement point))
        compactSet :=
      hcontinuousEnergy.sub
        (hcontinuousEnergy.comp hcontinuousReplacement hmaps)
    exact (hgapContinuous point hpoint).tendsto.comp hpointLimitWithin
  have hzero :
      energy point - energy (replacement point) = 0 :=
    tendsto_nhds_unique hgapPoint hgapSubsequence
  have hcriticalPoint : critical point := by
    by_contra hnotCritical
    have hdecrease := hstrict point hpoint hnotCritical
    linarith
  have henergyLimit :
      Tendsto
        (fun index => energy (sequence.precritical (subsequence index)))
        atTop (𝓝 (energy point)) :=
    (hcontinuousEnergy point hpoint).tendsto.comp hpointLimitWithin
  have henergyLower : lower ≤ energy point := by
    apply ge_of_tendsto henergyLimit
    exact Eventually.of_forall fun index => by
      let current := subsequence index
      calc
        lower ≤ sequence.width (current + 1) :=
          hwidthLower (current + 1)
        _ = energy (replacement (sequence.precritical current)) := by
          unfold width precritical
          rw [sequence.next]
        _ ≤ energy (sequence.precritical current) :=
          hnonincreasing _ (sequence.slice_mem _ _)
  exact ⟨point, hpoint, hcriticalPoint, henergyLower⟩

set_option maxHeartbeats 500000 in
theorem exists_critical_of_iterated_replacement
    (initial : unitInterval → X)
    (hinitial : ∀ parameter, initial parameter ∈ compactSet)
    (hcontinuousInitial : Continuous initial)
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (lower : ℝ) (hlower : ∀ point ∈ compactSet, lower ≤ energy point)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point) :
    ∃ point ∈ compactSet, critical point := by
  let sequence :=
    ofIterate initial hinitial hcontinuousInitial
      hcontinuousReplacement hcontinuousEnergy hmaps
  exact sequence.exists_critical_limit
    hcompact hcontinuousReplacement hcontinuousEnergy hmaps
      hnonincreasing lower hlower critical hstrict

set_option maxHeartbeats 500000 in
theorem exists_critical_of_iterated_replacement_fixed
    (initial : unitInterval → X)
    (hinitial : ∀ parameter, initial parameter ∈ compactSet)
    (hcontinuousInitial : Continuous initial)
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (fixedParameter : unitInterval)
    (hfixed : replacement (initial fixedParameter) =
      initial fixedParameter)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point) :
    ∃ point ∈ compactSet,
      critical point ∧ energy (initial fixedParameter) ≤ energy point := by
  let sequence :=
    ofIterate initial hinitial hcontinuousInitial
      hcontinuousReplacement hcontinuousEnergy hmaps
  have hiterateFixed : ∀ index,
      replacement^[index] (initial fixedParameter) =
        initial fixedParameter := by
    intro index
    induction index with
    | zero => rfl
    | succ index induction =>
        rw [Function.iterate_succ_apply', induction, hfixed]
  have hwidthLower : ∀ index,
      energy (initial fixedParameter) ≤ sequence.width index := by
    intro index
    have hmaximum :=
      sequence.isMaximum index fixedParameter
    change energy (replacement^[index] (initial fixedParameter)) ≤
      sequence.width index at hmaximum
    rwa [hiterateFixed index] at hmaximum
  exact sequence.exists_critical_limit_of_width_lower
    hcompact hcontinuousReplacement hcontinuousEnergy hmaps
      hnonincreasing (energy (initial fixedParameter)) hwidthLower
      critical hstrict

end ReplacementMinimaxSequence

end AbstractReplacementMinimax

namespace GlobalReplacement

open AlternatingBasedBrokenLoop

omit [CompleteSpace E] [Nonempty M] in
theorem exists_cycleCritical_of_fine_sweep {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (initial :
      unitInterval → VertexData (M := M) (pairCount + 1))
    (hinitial : ∀ parameter,
      initial parameter ∈
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound)
    (hcontinuousInitial : Continuous initial) :
    ∃ vertices ∈
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound,
      IsCycleCritical (I := I) radius hradius hglobal vertices := by
  apply ReplacementMinimaxSequence.exists_critical_of_iterated_replacement
    (compactSet :=
      fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound)
    (replacement :=
      replacementCycleVertices (I := I) radius hradius hglobal)
    (energy := vertexDataLength (M := M))
    (lower := 0)
    (critical := IsCycleCritical (I := I) radius hradius hglobal)
    initial hinitial hcontinuousInitial
  · exact isCompact_fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  · exact continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  · exact (continuous_vertexDataLength
      (M := M) (pairCount + 1)).continuousOn
  · exact replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  · intro vertices hvertices
    exact replacementCycleVertices_length_le_of_fine
      (I := I) base radius edgeBound hradius hglobal htwo
        vertices hvertices.1 hvertices.2
  · intro vertices _
    unfold vertexDataLength
    exact Finset.sum_nonneg fun index _ =>
      add_nonneg dist_nonneg dist_nonneg
  · intro vertices hvertices hcritical
    exact replacementCycleVertices_length_lt_of_fine_not_critical
      (I := I) base radius edgeBound hradius hglobal htwo
        vertices hvertices.1 hvertices.2 hcritical

omit [CompleteSpace E] [Nonempty M] in
theorem exists_cycleCritical_of_fine_sweep_fixed {pairCount : ℕ}
    (base : M) (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (initial :
      unitInterval → VertexData (M := M) (pairCount + 1))
    (hinitial : ∀ parameter,
      initial parameter ∈
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound)
    (hcontinuousInitial : Continuous initial)
    (fixedParameter : unitInterval)
    (hfixed :
      replacementCycleVertices (I := I) radius hradius hglobal
          (initial fixedParameter) =
        initial fixedParameter) :
    ∃ vertices ∈
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound,
      IsCycleCritical (I := I) radius hradius hglobal vertices ∧
        vertexDataLength (initial fixedParameter) ≤
          vertexDataLength vertices := by
  apply
    ReplacementMinimaxSequence.exists_critical_of_iterated_replacement_fixed
      (compactSet :=
        fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound)
      (replacement :=
        replacementCycleVertices (I := I) radius hradius hglobal)
      (energy := vertexDataLength (M := M))
      (fixedParameter := fixedParameter)
      (critical := IsCycleCritical (I := I) radius hradius hglobal)
      initial hinitial hcontinuousInitial
  · exact isCompact_fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  · exact continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  · exact (continuous_vertexDataLength
      (M := M) (pairCount + 1)).continuousOn
  · exact replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  · intro vertices hvertices
    exact replacementCycleVertices_length_le_of_fine
      (I := I) base radius edgeBound hradius hglobal htwo
        vertices hvertices.1 hvertices.2
  · exact hfixed
  · intro vertices hvertices hcritical
    exact replacementCycleVertices_length_lt_of_fine_not_critical
      (I := I) base radius edgeBound hradius hglobal htwo
        vertices hvertices.1 hvertices.2 hcritical

end GlobalReplacement

namespace FillingSampling

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem geodesic_pathELength_zero_eq_mul_norm
    (p : M) (velocity : TangentSpace I p)
    {time : ℝ} (_htime : 0 ≤ time) :
    Manifold.pathELength I
        (geodesic (I := I) (M := M) p velocity) 0 time =
      ENNReal.ofReal (time * ‖velocity‖) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    (∫⁻ current in Icc (0 : ℝ) time,
        ‖mfderiv 𝓘(ℝ, ℝ) I
          (geodesic (I := I) (M := M) p velocity) current 1‖ₑ) =
        ∫⁻ _current in Icc (0 : ℝ) time,
          ENNReal.ofReal ‖velocity‖ := by
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      intro current _
      change ‖mfderiv 𝓘(ℝ, ℝ) I
        (geodesic (I := I) (M := M) p velocity) current 1‖ₑ =
          ENNReal.ofReal ‖velocity‖
      rw [← ofReal_norm,
        geodesic_mfderiv_one_norm
          (I := I) (M := M) p velocity current]
    _ = ENNReal.ofReal (time * ‖velocity‖) := by
      rw [MeasureTheory.setLIntegral_const,
        Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (norm_nonneg velocity)]
      congr 1
      ring

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem closedGeodesicLoop_period_mul_norm_eq_length
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (p : M) (velocity : TangentSpace I p)
    (hcurve :
      curve = geodesic (I := I) (M := M) p velocity) :
    period * ‖velocity‖ = length := by
  have hpathLength :
      Manifold.pathELength I
          (geodesic (I := I) (M := M) p velocity) 0 period =
        ENNReal.ofReal length := by
    rw [← hcurve]
    exact hloop.2.2.2.2
  have heq :
      ENNReal.ofReal (period * ‖velocity‖) =
        ENNReal.ofReal length := by
    rw [← hpathLength]
    exact (geodesic_pathELength_zero_eq_mul_norm
      (I := I) p velocity hloop.2.1.le).symm
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hloop.2.1.le (norm_nonneg velocity))
    hloop.2.2.1.le).mp heq

omit [CompleteSpace E] [Nonempty M] in
theorem dist_shortOrbit_eq
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (initial : TangentBundle I M) (duration : ℝ)
    (hduration : 0 ≤ duration)
    (hbound : duration * ‖initial.2‖ ≤ radius) :
    dist initial.1
        (globalGeodesicOrbit
          (I := I) (M := M) initial duration).1 =
      duration * ‖initial.2‖ := by
  have htangentBound : ‖duration • initial.2‖ ≤ radius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hduration]
    exact hbound
  let data :=
    expMapRadialBallData_of_lt_globalInjectivityRadius
      (I := I) initial.1 radius hradius hglobal
  have hdistance := data.distance (duration • initial.2) htangentBound
  rw [dist_comm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hduration] at hdistance
  change dist initial.1
      (globalGeodesicOrbit
        (I := I) (M := M) initial duration).1 =
    duration * ‖initial.2‖
  simpa only [expMap_smul, geodesic] using hdistance

omit [CompleteSpace E] [Nonempty M] in
theorem midpointOrFirst_shortOrbit
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (initial : TangentBundle I M) (duration : ℝ)
    (hduration : 0 ≤ duration)
    (hbound : duration * ‖initial.2‖ ≤ radius) :
    ShortEndpointPair.midpointOrFirst
        (I := I) radius hradius hglobal
        (initial.1,
          (globalGeodesicOrbit (I := I) (M := M) initial duration).1) =
      (globalGeodesicOrbit
        (I := I) (M := M) initial (duration / 2)).1 := by
  let endpoint :=
    (globalGeodesicOrbit (I := I) (M := M) initial duration).1
  have hdistance :
      dist initial.1 endpoint ≤ duration * ‖initial.2‖ := by
    have hupper :=
      ShortEndpointPair.dist_expMap_smul_le
        (I := I) (M := M) initial.1 initial.2
          (first := 0) (second := duration) (by norm_num) hduration
    change dist
      (expMap (I := I) (M := M) initial.1 (0 • initial.2))
      (expMap (I := I) (M := M) initial.1
        (duration • initial.2)) ≤
      (duration - 0) * ‖initial.2‖ at hupper
    simpa only [zero_smul, expMap_zero, sub_zero, endpoint,
      expMap_smul, geodesic] using hupper
  have hshort : dist endpoint initial.1 ≤ radius := by
    rw [dist_comm]
    exact hdistance.trans hbound
  let endpoints : ↥(ShortEndpointPair.set (M := M) radius) :=
    ⟨(initial.1, endpoint), hshort⟩
  let scaled :=
    Submission.GeodesicFlow.fiberScale I duration initial
  have hscaledBound :
      scaled ∈ boundedSpeedStates (I := I) (M := M) radius := by
    change ‖duration • initial.2‖ ≤ radius
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hduration]
    exact hbound
  let candidate :
      ↥(boundedSpeedStates (I := I) (M := M) radius) :=
    ⟨scaled, hscaledBound⟩
  have hmap :
      ShortEndpointPair.map
          (I := I) radius hradius hglobal candidate =
        endpoints := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change expMap (I := I) (M := M) initial.1
          (duration • initial.2) = endpoint
      rw [expMap_smul]
      rfl
  rw [ShortEndpointPair.midpointOrFirst_eq
    (I := I) radius hradius hglobal
      (initial.1, endpoint) hshort]
  have hmidpoint :=
    ShortEndpointPair.midpoint_eq_expMap_half_of_map_eq
      (I := I) radius hradius hglobal candidate endpoints hmap
  change ShortEndpointPair.midpoint
      (I := I) radius hradius hglobal endpoints =
    (globalGeodesicOrbit
      (I := I) (M := M) initial (duration / 2)).1
  rw [hmidpoint]
  change expMap (I := I) (M := M) initial.1
      ((1 / 2 : ℝ) • (duration • initial.2)) =
    geodesic (I := I) (M := M) initial.1 initial.2 (duration / 2)
  rw [smul_smul, expMap_smul]
  congr 1
  ring

noncomputable def evenTime (pairCount : ℕ)
    (index : Fin (pairCount + 2)) : unitInterval := by
  let denominator : ℝ := 2 * ((pairCount : ℝ) + 1)
  have hdenominator : 0 < denominator := by
    dsimp only [denominator]
    positivity
  refine ⟨2 * (index : ℝ) / denominator, ?_, ?_⟩
  · positivity
  · apply (div_le_one hdenominator).2
    have hindex : (index : ℕ) ≤ pairCount + 1 := by
      omega
    dsimp only [denominator]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast hindex) (by norm_num)

noncomputable def oddTime (pairCount : ℕ)
    (index : Fin (pairCount + 1)) : unitInterval := by
  let denominator : ℝ := 2 * ((pairCount : ℝ) + 1)
  have hdenominator : 0 < denominator := by
    dsimp only [denominator]
    positivity
  refine ⟨(2 * (index : ℝ) + 1) / denominator, ?_, ?_⟩
  · positivity
  · apply (div_le_one hdenominator).2
    have hindex : 2 * (index : ℕ) + 1 ≤ 2 * (pairCount + 1) := by
      omega
    dsimp only [denominator]
    exact_mod_cast hindex

theorem evenTime_zero (pairCount : ℕ) :
    evenTime pairCount 0 = 0 := by
  apply Subtype.ext
  simp [evenTime]

theorem evenTime_last (pairCount : ℕ) :
    evenTime pairCount (Fin.last (pairCount + 1)) = 1 := by
  apply Subtype.ext
  simp only [evenTime, Fin.val_last, Nat.cast_add, Nat.cast_one,
    Set.Icc.coe_one]
  have hdenominator : (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
    positivity
  field_simp

theorem dist_evenTime_oddTime (pairCount : ℕ)
    (index : Fin (pairCount + 1)) :
    dist (evenTime pairCount index.castSucc)
        (oddTime pairCount index) =
      1 / (2 * ((pairCount : ℝ) + 1)) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [evenTime, oddTime]
  have hdenominator : (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
    positivity
  have hnonnegative :
      0 ≤ (1 : ℝ) / (2 * ((pairCount : ℝ) + 1)) := by
    positivity
  change
    |2 * (index : ℝ) / (2 * ((pairCount : ℝ) + 1)) -
        (2 * (index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1))| =
      1 / (2 * ((pairCount : ℝ) + 1))
  rw [show
    2 * (index : ℝ) / (2 * ((pairCount : ℝ) + 1)) -
        (2 * (index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1)) =
      -(1 / (2 * ((pairCount : ℝ) + 1))) by
        field_simp
        ring,
    abs_neg, abs_of_nonneg hnonnegative]

theorem dist_oddTime_evenTime_succ (pairCount : ℕ)
    (index : Fin (pairCount + 1)) :
    dist (oddTime pairCount index)
        (evenTime pairCount index.succ) =
      1 / (2 * ((pairCount : ℝ) + 1)) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [evenTime, oddTime]
  have hnonnegative :
      0 ≤ (1 : ℝ) / (2 * ((pairCount : ℝ) + 1)) := by
    positivity
  have hsucc :
      ((index.succ : Fin (pairCount + 2)) : ℝ) =
        (index : ℝ) + 1 := by
    norm_num [Fin.val_succ]
  rw [hsucc]
  change
    |(2 * (index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1)) -
        2 * ((index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1))| =
      1 / (2 * ((pairCount : ℝ) + 1))
  rw [show
    (2 * (index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1)) -
        2 * ((index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1)) =
      -(1 / (2 * ((pairCount : ℝ) + 1))) by
        have hdenominator :
            (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
          positivity
        field_simp
        ring,
    abs_neg, abs_of_nonneg hnonnegative]

theorem oddTime_eq_evenTime_add_halfStep (pairCount : ℕ)
    (index : Fin (pairCount + 1)) :
    (oddTime pairCount index : ℝ) =
      (evenTime pairCount index.castSucc : ℝ) +
        1 / (2 * ((pairCount : ℝ) + 1)) := by
  simp only [oddTime, evenTime]
  have hcast :
      ((index.castSucc : Fin (pairCount + 2)) : ℝ) =
        (index : ℝ) := by
    rfl
  rw [hcast]
  have hdenominator : (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
    positivity
  field_simp

theorem evenTime_succ_eq_add_step (pairCount : ℕ)
    (index : Fin (pairCount + 1)) :
    (evenTime pairCount index.succ : ℝ) =
      (evenTime pairCount index.castSucc : ℝ) +
        1 / ((pairCount : ℝ) + 1) := by
  simp only [evenTime]
  have hsucc :
      ((index.succ : Fin (pairCount + 2)) : ℝ) =
        (index : ℝ) + 1 := by
    norm_num [Fin.val_succ]
  have hcast :
      ((index.castSucc : Fin (pairCount + 2)) : ℝ) =
        (index : ℝ) := by
    rfl
  rw [hsucc, hcast]
  have hdenominator : (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
    positivity
  field_simp

theorem oddTime_succ_eq_add_step (pairCount : ℕ)
    (index : Fin pairCount) :
    (oddTime pairCount index.succ : ℝ) =
      (oddTime pairCount index.castSucc : ℝ) +
        1 / ((pairCount : ℝ) + 1) := by
  simp only [oddTime]
  have hsucc :
      ((index.succ : Fin (pairCount + 1)) : ℝ) =
        (index : ℝ) + 1 := by
    norm_num [Fin.val_succ]
  have hcast :
      ((index.castSucc : Fin (pairCount + 1)) : ℝ) =
        (index : ℝ) := by
    rfl
  rw [hsucc, hcast]
  have hdenominator : (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
    positivity
  field_simp
  ring

theorem evenTime_interior_eq_oddTime_add_halfStep
    (pairCount : ℕ) (index : Fin pairCount) :
    (evenTime pairCount index.castSucc.succ : ℝ) =
      (oddTime pairCount index.castSucc : ℝ) +
        1 / (2 * ((pairCount : ℝ) + 1)) := by
  simp only [evenTime, oddTime]
  have hsucc :
      ((index.castSucc.succ : Fin (pairCount + 2)) : ℝ) =
        (index : ℝ) + 1 := by
    norm_num [Fin.val_succ]
  have hcast :
      ((index.castSucc : Fin (pairCount + 1)) : ℝ) =
        (index : ℝ) := by
    rfl
  rw [hsucc, hcast]
  have hdenominator : (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
    positivity
  field_simp
  ring

noncomputable def geodesicVertexData (pairCount : ℕ)
    (p : M) (velocity : TangentSpace I p) (period : ℝ) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  (fun index =>
      geodesic (I := I) (M := M) p velocity
        (period * (evenTime pairCount index : ℝ)),
    fun index =>
      geodesic (I := I) (M := M) p velocity
        (period * (oddTime pairCount index : ℝ)))

omit [CompleteSpace E] [Nonempty M] in
theorem replaceOddVertices_geodesicVertexData
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius) :
    GlobalReplacement.replaceOddVertices
        (I := I) radius hradius hglobal
        (geodesicVertexData pairCount p velocity period) =
      geodesicVertexData pairCount p velocity period := by
  apply Prod.ext
  · rfl
  · funext index
    let baseInitial : TangentBundle I M := ⟨p, velocity⟩
    let firstTime :=
      period * (evenTime pairCount index.castSucc : ℝ)
    let duration := period / ((pairCount : ℝ) + 1)
    let initial :=
      globalGeodesicOrbit
        (I := I) (M := M) baseInitial firstTime
    have hduration : 0 ≤ duration := by
      dsimp only [duration]
      positivity
    have hinitialNorm : ‖initial.2‖ = ‖velocity‖ := by
      exact globalGeodesicOrbit_snd_norm
        (I := I) (M := M) baseInitial firstTime
    have hdurationBound : duration * ‖initial.2‖ ≤ radius := by
      rw [hinitialNorm]
      calc
        duration * ‖velocity‖ =
            period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
          dsimp only [duration]
          ring
        _ ≤ radius := hsegment
    have hmidpoint :=
      midpointOrFirst_shortOrbit
        (I := I) radius hradius hglobal initial duration
          hduration hdurationBound
    have hfirst :
        geodesic (I := I) (M := M) p velocity
            (period * (evenTime pairCount index.castSucc : ℝ)) =
          initial.1 := by
      rfl
    have hlast :
        geodesic (I := I) (M := M) p velocity
            (period * (evenTime pairCount index.succ : ℝ)) =
          (globalGeodesicOrbit
            (I := I) (M := M) initial duration).1 := by
      change
        (globalGeodesicOrbit
          (I := I) (M := M) baseInitial
            (period * (evenTime pairCount index.succ : ℝ))).1 =
        (globalGeodesicOrbit
          (I := I) (M := M) initial duration).1
      rw [globalGeodesicOrbit_add]
      congr 2
      dsimp only [duration, firstTime]
      rw [evenTime_succ_eq_add_step]
      field_simp
      ring
    change ShortEndpointPair.midpointOrFirst
        (I := I) radius hradius hglobal
        (geodesic (I := I) (M := M) p velocity
            (period * (evenTime pairCount index.castSucc : ℝ)),
          geodesic (I := I) (M := M) p velocity
            (period * (evenTime pairCount index.succ : ℝ))) =
      geodesic (I := I) (M := M) p velocity
        (period * (oddTime pairCount index : ℝ))
    calc
      ShortEndpointPair.midpointOrFirst
          (I := I) radius hradius hglobal
          (geodesic (I := I) (M := M) p velocity
              (period * (evenTime pairCount index.castSucc : ℝ)),
            geodesic (I := I) (M := M) p velocity
              (period * (evenTime pairCount index.succ : ℝ))) =
          ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (initial.1,
                (globalGeodesicOrbit
                  (I := I) (M := M) initial duration).1) := by
            rw [hfirst, hlast]
      _ = (globalGeodesicOrbit
          (I := I) (M := M) initial (duration / 2)).1 :=
        hmidpoint
      _ = geodesic (I := I) (M := M) p velocity
          (period * (oddTime pairCount index : ℝ)) := by
        change
          (globalGeodesicOrbit
            (I := I) (M := M) initial (duration / 2)).1 =
          (globalGeodesicOrbit
            (I := I) (M := M) baseInitial
              (period * (oddTime pairCount index : ℝ))).1
        rw [globalGeodesicOrbit_add]
        congr 2
        dsimp only [duration, firstTime]
        rw [oddTime_eq_evenTime_add_halfStep]
        field_simp
        ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaceEvenVertices_geodesicVertexData
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius) :
    GlobalReplacement.replaceEvenVertices
        (I := I) radius hradius hglobal
        (geodesicVertexData pairCount p velocity period) =
      geodesicVertexData pairCount p velocity period := by
  apply Prod.ext
  · funext index
    refine Fin.cases ?_
      (fun tail => Fin.lastCases ?_ (fun interior => ?_) tail) index
    · simp only [GlobalReplacement.replaceEvenVertices,
        GlobalReplacement.replacementEvenVertices, Fin.cases_zero]
    · simp only [GlobalReplacement.replaceEvenVertices,
        GlobalReplacement.replacementEvenVertices,
        Fin.cases_succ, Fin.lastCases_last]
      congr 2
    · let baseInitial : TangentBundle I M := ⟨p, velocity⟩
      let firstTime :=
        period * (oddTime pairCount interior.castSucc : ℝ)
      let duration := period / ((pairCount : ℝ) + 1)
      let initial :=
        globalGeodesicOrbit
          (I := I) (M := M) baseInitial firstTime
      have hduration : 0 ≤ duration := by
        dsimp only [duration]
        positivity
      have hinitialNorm : ‖initial.2‖ = ‖velocity‖ := by
        exact globalGeodesicOrbit_snd_norm
          (I := I) (M := M) baseInitial firstTime
      have hdurationBound : duration * ‖initial.2‖ ≤ radius := by
        rw [hinitialNorm]
        calc
          duration * ‖velocity‖ =
              period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
            dsimp only [duration]
            ring
          _ ≤ radius := hsegment
      have hmidpoint :=
        midpointOrFirst_shortOrbit
          (I := I) radius hradius hglobal initial duration
            hduration hdurationBound
      have hfirst :
          geodesic (I := I) (M := M) p velocity
              (period * (oddTime pairCount interior.castSucc : ℝ)) =
            initial.1 := by
        rfl
      have hlast :
          geodesic (I := I) (M := M) p velocity
              (period * (oddTime pairCount interior.succ : ℝ)) =
            (globalGeodesicOrbit
              (I := I) (M := M) initial duration).1 := by
        change
          (globalGeodesicOrbit
            (I := I) (M := M) baseInitial
              (period * (oddTime pairCount interior.succ : ℝ))).1 =
          (globalGeodesicOrbit
            (I := I) (M := M) initial duration).1
        rw [globalGeodesicOrbit_add]
        congr 2
        dsimp only [duration, firstTime]
        rw [oddTime_succ_eq_add_step]
        field_simp
        ring
      simp only [GlobalReplacement.replaceEvenVertices,
        GlobalReplacement.replacementEvenVertices,
        Fin.cases_succ, Fin.lastCases_castSucc]
      change ShortEndpointPair.midpointOrFirst
          (I := I) radius hradius hglobal
          (geodesic (I := I) (M := M) p velocity
              (period * (oddTime pairCount interior.castSucc : ℝ)),
            geodesic (I := I) (M := M) p velocity
              (period * (oddTime pairCount interior.succ : ℝ))) =
        geodesic (I := I) (M := M) p velocity
          (period *
            (evenTime pairCount interior.castSucc.succ : ℝ))
      calc
        ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
            (geodesic (I := I) (M := M) p velocity
                (period * (oddTime pairCount interior.castSucc : ℝ)),
              geodesic (I := I) (M := M) p velocity
                (period * (oddTime pairCount interior.succ : ℝ))) =
            ShortEndpointPair.midpointOrFirst
              (I := I) radius hradius hglobal
                (initial.1,
                  (globalGeodesicOrbit
                    (I := I) (M := M) initial duration).1) := by
              rw [hfirst, hlast]
        _ = (globalGeodesicOrbit
            (I := I) (M := M) initial (duration / 2)).1 :=
          hmidpoint
        _ = geodesic (I := I) (M := M) p velocity
            (period *
              (evenTime pairCount interior.castSucc.succ : ℝ)) := by
          change
            (globalGeodesicOrbit
              (I := I) (M := M) initial (duration / 2)).1 =
            (globalGeodesicOrbit
              (I := I) (M := M) baseInitial
                (period *
                  (evenTime pairCount interior.castSucc.succ : ℝ))).1
          rw [globalGeodesicOrbit_add]
          congr 2
          dsimp only [duration, firstTime]
          rw [evenTime_interior_eq_oddTime_add_halfStep]
          field_simp
          ring
  · rfl

omit [CompleteSpace E] [Nonempty M] in
theorem replacementCycleVertices_geodesicVertexData
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius) :
    GlobalReplacement.replacementCycleVertices
        (I := I) radius hradius hglobal
        (geodesicVertexData pairCount p velocity period) =
      geodesicVertexData pairCount p velocity period := by
  unfold GlobalReplacement.replacementCycleVertices
  rw [replaceOddVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod
        hradius hglobal hsegment,
    replaceEvenVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod
        hradius hglobal hsegment]

omit [CompleteSpace E] [Nonempty M] in
theorem geodesicVertexData_even_skip_distance
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius)
    (index : Fin (pairCount + 1)) :
    dist
        ((geodesicVertexData pairCount p velocity period).1 index.castSucc)
        ((geodesicVertexData pairCount p velocity period).1 index.succ) =
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
  let baseInitial : TangentBundle I M := ⟨p, velocity⟩
  let firstTime :=
    period * (evenTime pairCount index.castSucc : ℝ)
  let duration := period / ((pairCount : ℝ) + 1)
  let initial :=
    globalGeodesicOrbit
      (I := I) (M := M) baseInitial firstTime
  have hduration : 0 ≤ duration := by
    dsimp only [duration]
    positivity
  have hinitialNorm : ‖initial.2‖ = ‖velocity‖ := by
    exact globalGeodesicOrbit_snd_norm
      (I := I) (M := M) baseInitial firstTime
  have hdurationBound : duration * ‖initial.2‖ ≤ radius := by
    rw [hinitialNorm]
    calc
      duration * ‖velocity‖ =
          period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
        dsimp only [duration]
        ring
      _ ≤ radius := hsegment
  have hlast :
      geodesic (I := I) (M := M) p velocity
          (period * (evenTime pairCount index.succ : ℝ)) =
        (globalGeodesicOrbit
          (I := I) (M := M) initial duration).1 := by
    change
      (globalGeodesicOrbit
        (I := I) (M := M) baseInitial
          (period * (evenTime pairCount index.succ : ℝ))).1 =
      (globalGeodesicOrbit
        (I := I) (M := M) initial duration).1
    rw [globalGeodesicOrbit_add]
    congr 2
    dsimp only [duration, firstTime]
    rw [evenTime_succ_eq_add_step]
    field_simp
    ring
  change dist
      (geodesic (I := I) (M := M) p velocity
        (period * (evenTime pairCount index.castSucc : ℝ)))
      (geodesic (I := I) (M := M) p velocity
        (period * (evenTime pairCount index.succ : ℝ))) =
    period * ‖velocity‖ / ((pairCount : ℝ) + 1)
  rw [hlast]
  calc
    dist initial.1
        (globalGeodesicOrbit
          (I := I) (M := M) initial duration).1 =
      duration * ‖initial.2‖ :=
        dist_shortOrbit_eq
          (I := I) radius hradius hglobal initial duration
            hduration hdurationBound
    _ = period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
      rw [hinitialNorm]
      dsimp only [duration]
      ring

omit [CompleteSpace E] [Nonempty M] in
theorem geodesicVertexData_pairLength_eq
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius)
    (index : Fin (pairCount + 1)) :
    dist
        ((geodesicVertexData pairCount p velocity period).1 index.castSucc)
        ((geodesicVertexData pairCount p velocity period).2 index) +
      dist
        ((geodesicVertexData pairCount p velocity period).2 index)
        ((geodesicVertexData pairCount p velocity period).1 index.succ) =
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
  let vertices := geodesicVertexData pairCount p velocity period
  have hskipDistance :=
    geodesicVertexData_even_skip_distance
      (I := I) pairCount p velocity period radius hperiod
        hradius hglobal hsegment index
  have hshort :
      dist (vertices.1 index.succ) (vertices.1 index.castSucc) ≤ radius := by
    rw [dist_comm, hskipDistance]
    exact hsegment
  obtain ⟨hleftRaw, hrightRaw⟩ :=
    ShortEndpointPair.midpointOrFirst_half_distances
      (I := I) radius hradius hglobal
        (vertices.1 index.castSucc, vertices.1 index.succ) hshort
  have hleft :
      dist (vertices.1 index.castSucc)
          (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.1 index.castSucc, vertices.1 index.succ)) =
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 := by
    simpa only [Prod.fst, Prod.snd] using hleftRaw
  have hright :
      dist
          (ShortEndpointPair.midpointOrFirst
            (I := I) radius hradius hglobal
              (vertices.1 index.castSucc, vertices.1 index.succ))
          (vertices.1 index.succ) =
        dist (vertices.1 index.castSucc) (vertices.1 index.succ) / 2 := by
    simpa only [Prod.fst, Prod.snd] using hrightRaw
  have hfixed :=
    congrArg (fun data => data.2 index)
      (replaceOddVertices_geodesicVertexData
        (I := I) pairCount p velocity period radius hperiod
          hradius hglobal hsegment)
  have hreplacement :
      (GlobalReplacement.replaceOddVertices
        (I := I) radius hradius hglobal vertices).2 index =
        ShortEndpointPair.midpointOrFirst
          (I := I) radius hradius hglobal
            (vertices.1 index.castSucc, vertices.1 index.succ) := by
    rfl
  change dist (vertices.1 index.castSucc) (vertices.2 index) +
      dist (vertices.2 index) (vertices.1 index.succ) =
    period * ‖velocity‖ / ((pairCount : ℝ) + 1)
  rw [← hfixed, hreplacement, hleft, hright, hskipDistance]
  linarith

omit [CompleteSpace E] in
omit [Nonempty M] in
theorem geodesicVertexData_length_eq_period_mul_norm
    (pairCount : ℕ) (p : M) (velocity : TangentSpace I p)
    (period radius : ℝ) (hperiod : 0 ≤ period)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius) :
    AlternatingBasedBrokenLoop.vertexDataLength
        (geodesicVertexData pairCount p velocity period) =
      period * ‖velocity‖ := by
  unfold AlternatingBasedBrokenLoop.vertexDataLength
  calc
    (∑ index : Fin (pairCount + 1),
      (dist
          ((geodesicVertexData pairCount p velocity period).1 index.castSucc)
          ((geodesicVertexData pairCount p velocity period).2 index) +
        dist
          ((geodesicVertexData pairCount p velocity period).2 index)
          ((geodesicVertexData pairCount p velocity period).1 index.succ))) =
        ∑ _index : Fin (pairCount + 1),
          period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro index _
      exact geodesicVertexData_pairLength_eq
        (I := I) pairCount p velocity period radius hperiod
          hradius hglobal hsegment index
    _ = period * ‖velocity‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
      field_simp

noncomputable def vertexSweep (pairCount : ℕ)
    (sweep : unitInterval × unitInterval → M)
    (parameter : unitInterval) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  (fun index => sweep (parameter, evenTime pairCount index),
    fun index => sweep (parameter, oddTime pairCount index))

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_vertexSweep (pairCount : ℕ)
    {sweep : unitInterval × unitInterval → M}
    (hsweep : Continuous sweep) :
    Continuous (vertexSweep (M := M) pairCount sweep) := by
  apply Continuous.prodMk
  · exact continuous_pi fun index =>
      hsweep.comp (continuous_id.prodMk continuous_const)
  · exact continuous_pi fun index =>
      hsweep.comp (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [Nonempty M] [I.Boundaryless] [MetricSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem vertexSweep_based (pairCount : ℕ) (base : M)
    (sweep : unitInterval × unitInterval → M)
    (hsource : ∀ parameter, sweep (parameter, 0) = base)
    (htarget : ∀ parameter, sweep (parameter, 1) = base)
    (parameter : unitInterval) :
    AlternatingBasedBrokenLoop.IsBasedVertexData base
      (vertexSweep pairCount sweep parameter) := by
  constructor
  · change sweep (parameter, evenTime pairCount 0) = base
    rw [evenTime_zero]
    exact hsource parameter
  · change sweep
      (parameter, evenTime pairCount (Fin.last (pairCount + 1))) = base
    rw [evenTime_last]
    exact htarget parameter

omit [T2Space M] [CompactSpace M] [Nonempty M] in
theorem exists_fine_vertexSweep
    (base : M) (edgeBound : ℝ) (hedgeBound : 0 < edgeBound)
    (minimumCount : ℕ)
    (sweep : unitInterval × unitInterval → M)
    (hsweep : Continuous sweep)
    (hsource : ∀ parameter, sweep (parameter, 0) = base)
    (htarget : ∀ parameter, sweep (parameter, 1) = base) :
    ∃ pairCount : ℕ, minimumCount ≤ pairCount ∧
      Continuous (vertexSweep (M := M) pairCount sweep) ∧
        ∀ parameter,
          vertexSweep pairCount sweep parameter ∈
            GlobalReplacement.fineBasedVertexData
              (M := M) (pairCount + 1) base edgeBound := by
  have hcompact :
      IsCompact (Set.univ :
        Set (unitInterval × unitInterval)) :=
    isCompact_univ
  have huniform : UniformContinuousOn sweep Set.univ :=
    hcompact.uniformContinuousOn_of_continuous hsweep.continuousOn
  obtain ⟨delta, hdelta, hcontrol⟩ :=
    (Metric.uniformContinuousOn_iff.mp huniform)
      edgeBound hedgeBound
  obtain ⟨mesh, hmesh⟩ := exists_nat_one_div_lt hdelta
  let pairCount := mesh + minimumCount
  have hmeshPositive : 0 < (mesh : ℝ) + 1 := by positivity
  have hpairCountPositive : 0 < (pairCount : ℝ) + 1 := by positivity
  have hreciprocal :
      1 / ((pairCount : ℝ) + 1) ≤
        1 / ((mesh : ℝ) + 1) := by
    apply one_div_le_one_div_of_le hmeshPositive
    dsimp only [pairCount]
    have hcount : mesh + 1 ≤ mesh + minimumCount + 1 := by
      omega
    exact_mod_cast hcount
  have hstep :
      1 / (2 * ((pairCount : ℝ) + 1)) < delta := by
    calc
      1 / (2 * ((pairCount : ℝ) + 1)) <
          1 / ((pairCount : ℝ) + 1) := by
        rw [show
          1 / (2 * ((pairCount : ℝ) + 1)) =
            (1 / ((pairCount : ℝ) + 1)) / 2 by
              field_simp]
        have honeDiv : 0 < 1 / ((pairCount : ℝ) + 1) :=
          one_div_pos.mpr hpairCountPositive
        linarith
      _ ≤ 1 / ((mesh : ℝ) + 1) := hreciprocal
      _ < delta := hmesh
  refine ⟨pairCount, ?_, continuous_vertexSweep pairCount hsweep, ?_⟩
  · dsimp only [pairCount]
    omega
  intro parameter
  refine ⟨vertexSweep_based
    pairCount base sweep hsource htarget parameter, ?_⟩
  intro index
  constructor
  · change dist
      (sweep (parameter, evenTime pairCount index.castSucc))
      (sweep (parameter, oddTime pairCount index)) ≤ edgeBound
    apply (hcontrol _ (Set.mem_univ _) _ (Set.mem_univ _) ?_).le
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hdelta,
      by simpa only [dist_evenTime_oddTime] using hstep⟩
  · change dist
      (sweep (parameter, oddTime pairCount index))
      (sweep (parameter, evenTime pairCount index.succ)) ≤ edgeBound
    apply (hcontrol _ (Set.mem_univ _) _ (Set.mem_univ _) ?_).le
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hdelta,
      by simpa only [dist_oddTime_evenTime_succ] using hstep⟩

omit [CompleteSpace E] [Nonempty M] in
theorem exists_cycleCritical_of_closedGeodesicLoop
    [SimplyConnectedSpace M]
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    ∃ (pairCount : ℕ)
        (vertices :
          AlternatingBasedBrokenLoop.VertexData
            (M := M) (pairCount + 1)),
      vertices ∈
          GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) (curve 0) (radius / 4) ∧
        GlobalReplacement.IsCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        length ≤ AlternatingBasedBrokenLoop.vertexDataLength vertices := by
  obtain ⟨p, velocity, hcurve⟩ := hloop.1
  have hperiodSpeed :
      period * ‖velocity‖ = length :=
    closedGeodesicLoop_period_mul_norm_eq_length
      (I := I) hloop p velocity hcurve
  have hlengthPos : 0 < length := hloop.2.2.1
  have hratioPos : 0 < radius / length :=
    div_pos hradius hlengthPos
  obtain ⟨minimumCount, hminimumCount⟩ :=
    exists_nat_one_div_lt hratioPos
  have hminimumStep :
      length / ((minimumCount : ℝ) + 1) < radius := by
    calc
      length / ((minimumCount : ℝ) + 1) =
          length * (1 / ((minimumCount : ℝ) + 1)) := by ring
      _ < length * (radius / length) :=
        mul_lt_mul_of_pos_left hminimumCount hlengthPos
      _ = radius := by
        field_simp
  obtain ⟨sweep, hsweep, hsource, htarget, hzero, _hone⟩ :=
    exists_closedGeodesicLoop_fillingSweep (I := I) hloop
  obtain ⟨pairCount, hminimum, hvertexSweepContinuous, hvertexSweepFine⟩ :=
    exists_fine_vertexSweep
      (M := M) (curve 0) (radius / 4) (by positivity)
        minimumCount sweep hsweep hsource htarget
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
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius := by
    rw [hperiodSpeed]
    have hstrict : length / ((pairCount : ℝ) + 1) < radius := by
      calc
        length / ((pairCount : ℝ) + 1) =
            length * (1 / ((pairCount : ℝ) + 1)) := by ring
        _ ≤ length * (1 / ((minimumCount : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hreciprocal hlengthPos.le
        _ = length / ((minimumCount : ℝ) + 1) := by ring
        _ < radius := hminimumStep
    exact hstrict.le
  have hinitial :
      vertexSweep pairCount sweep 0 =
        geodesicVertexData pairCount p velocity period := by
    apply Prod.ext
    · funext index
      change sweep (0, evenTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (evenTime pairCount index : ℝ))
      rw [hzero, hcurve]
    · funext index
      change sweep (0, oddTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (oddTime pairCount index : ℝ))
      rw [hzero, hcurve]
  have hfixed :
      GlobalReplacement.replacementCycleVertices
          (I := I) radius hradius hglobal
          (vertexSweep pairCount sweep 0) =
        vertexSweep pairCount sweep 0 := by
    rw [hinitial]
    exact replacementCycleVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hloop.2.1.le
        hradius hglobal hsegment
  obtain ⟨vertices, hvertices, hcritical, hwidth⟩ :=
    GlobalReplacement.exists_cycleCritical_of_fine_sweep_fixed
      (I := I) (curve 0) radius (radius / 4) hradius hglobal
        (by linarith)
        (vertexSweep pairCount sweep) hvertexSweepFine
        hvertexSweepContinuous 0 hfixed
  refine ⟨pairCount, vertices, hvertices, hcritical, ?_⟩
  calc
    length = period * ‖velocity‖ := hperiodSpeed.symm
    _ = AlternatingBasedBrokenLoop.vertexDataLength
        (geodesicVertexData pairCount p velocity period) :=
      (geodesicVertexData_length_eq_period_mul_norm
        (I := I) pairCount p velocity period radius hloop.2.1.le
          hradius hglobal hsegment).symm
    _ = AlternatingBasedBrokenLoop.vertexDataLength
        (vertexSweep pairCount sweep 0) := by rw [hinitial]
    _ ≤ AlternatingBasedBrokenLoop.vertexDataLength vertices := hwidth

end FillingSampling

namespace KlingenbergIndex

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_two_orthonormal_normals
    (hdim : 3 ≤ Module.finrank ℝ E) (p : M)
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    ∃ first second : TangentSpace I p,
      ‖first‖ = 1 ∧ ‖second‖ = 1 ∧
        inner ℝ first velocity = 0 ∧
        inner ℝ second velocity = 0 ∧
        inner ℝ first second = 0 := by
  have hvelocityNe : velocity ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hvelocity
    norm_num at hvelocity
  let normalRank := Module.finrank ℝ (TangentSpace I p) - 1
  have htangentRank :
      Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E := by
    rfl
  have hnormalRank :
      Module.finrank ℝ (TangentSpace I p) = normalRank + 1 := by
    dsimp only [normalRank]
    omega
  letI : Fact
      (Module.finrank ℝ (TangentSpace I p) = normalRank + 1) :=
    ⟨hnormalRank⟩
  have htwo : 2 ≤ normalRank := by
    dsimp only [normalRank]
    omega
  let basis : OrthonormalBasis
      (Fin normalRank) ℝ ((ℝ ∙ velocity)ᗮ) :=
    OrthonormalBasis.fromOrthogonalSpanSingleton normalRank hvelocityNe
  let firstIndex : Fin normalRank := ⟨0, by omega⟩
  let secondIndex : Fin normalRank := ⟨1, by omega⟩
  let firstNormal := basis firstIndex
  let secondNormal := basis secondIndex
  let first : TangentSpace I p := firstNormal
  let second : TangentSpace I p := secondNormal
  have hfirstUnit : ‖first‖ = 1 := by
    exact basis.norm_eq_one firstIndex
  have hsecondUnit : ‖second‖ = 1 := by
    exact basis.norm_eq_one secondIndex
  have hfirstVelocity : inner ℝ first velocity = 0 := by
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      firstNormal.property
  have hsecondVelocity : inner ℝ second velocity = 0 := by
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      secondNormal.property
  have hfirstSecond : inner ℝ first second = 0 := by
    change inner ℝ (basis firstIndex) (basis secondIndex) = 0
    rw [OrthonormalBasis.inner_eq_ite]
    have hindices : firstIndex ≠ secondIndex := by
      intro hequal
      have hvalues := congrArg Fin.val hequal
      dsimp only [firstIndex, secondIndex] at hvalues
      omega
    simp only [hindices, ↓reduceIte]
  exact ⟨first, second, hfirstUnit, hsecondUnit,
    hfirstVelocity, hsecondVelocity, hfirstSecond⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_two_orthonormal_parallel_normal_fields
    (hdim : 3 ≤ Module.finrank ℝ E) (p : M)
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M) p velocity),
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M) p velocity) first ∧
        IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M) p velocity) second ∧
        (∀ time, inner ℝ (first time) (first time) = 1) ∧
        (∀ time, inner ℝ (second time) (second time) = 1) ∧
        (∀ time, inner ℝ (first time)
          (curveVelocity (I := I)
            (geodesic (I := I) (M := M) p velocity) time) = 0) ∧
        (∀ time, inner ℝ (second time)
          (curveVelocity (I := I)
            (geodesic (I := I) (M := M) p velocity) time) = 0) ∧
        ∀ time, inner ℝ (first time) (second time) = 0 := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity
  have hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong (I := I) (M := M) p velocity
  have hvelocityZero : ‖curveVelocity (I := I) curve 0‖ = 1 := by
    rw [show ‖curveVelocity (I := I) curve 0‖ = ‖velocity‖ by
      exact geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) p velocity 0, hvelocity]
  obtain ⟨firstInitial, secondInitial, hfirstInitial, hsecondInitial,
      hfirstVelocity, hsecondVelocity, hfirstSecond⟩ :=
    exists_two_orthonormal_normals
      (I := I) hdim (curve 0) (curveVelocity (I := I) curve 0) hvelocityZero
  have hfinrank : 0 < Module.finrank ℝ E := by omega
  let first := parallelTransportField
    (I := I) (M := M) curve 0 hcurve hfinrank hposition firstInitial
  let second := parallelTransportField
    (I := I) (M := M) curve 0 hcurve hfinrank hposition secondInitial
  let velocityTransport := parallelTransportField
    (I := I) (M := M) curve 0 hcurve hfinrank hposition
      (curveVelocity (I := I) curve 0)
  have hfirstParallel : IsParallelAlong (I := I) (M := M) curve first :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve 0 hcurve hfinrank hposition firstInitial
  have hsecondParallel : IsParallelAlong (I := I) (M := M) curve second :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve 0 hcurve hfinrank hposition secondInitial
  have hvelocityTransport :
      velocityTransport = curveVelocity (I := I) curve := by
    apply parallelFieldAlong_unique
      (I := I) (M := M) curve 0 hcurve hfinrank hposition
        velocityTransport (curveVelocity (I := I) curve)
        (parallelTransportField_isParallelAlong
          (I := I) (M := M) curve 0 hcurve hfinrank hposition
            (curveVelocity (I := I) curve 0))
        hvelocityParallel
    simp only [velocityTransport, parallelTransportField_source]
  refine ⟨first, second, hfirstParallel, hsecondParallel, ?_, ?_, ?_, ?_, ?_⟩
  · intro time
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition firstInitial)
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition firstInitial) = 1
    rw [parallelTransport_inner, real_inner_self_eq_norm_sq, hfirstInitial]
    norm_num
  · intro time
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition secondInitial)
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition secondInitial) = 1
    rw [parallelTransport_inner, real_inner_self_eq_norm_sq, hsecondInitial]
    norm_num
  · intro time
    rw [← congrFun hvelocityTransport time]
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition firstInitial)
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition
          (curveVelocity (I := I) curve 0)) = 0
    rw [parallelTransport_inner, hfirstVelocity]
  · intro time
    rw [← congrFun hvelocityTransport time]
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition secondInitial)
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition
          (curveVelocity (I := I) curve 0)) = 0
    rw [parallelTransport_inner, hsecondVelocity]
  · intro time
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition firstInitial)
      (parallelTransport (I := I) (M := M) curve 0 time
        hcurve hfinrank hposition secondInitial) = 0
    rw [parallelTransport_inner, hfirstSecond]

noncomputable def twoBonnetSineField
    (source last : ℝ) (curve : ℝ → M)
    (first second : FieldAlong (I := I) curve)
    (firstCoefficient secondCoefficient : ℝ) :
    FieldAlong (I := I) curve :=
  bonnetSineField (I := I) source last curve
    (fun time =>
      firstCoefficient • first time + secondCoefficient • second time)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem twoBonnetSineField_eq_linearCombination
    (source last : ℝ) (curve : ℝ → M)
    (first second : FieldAlong (I := I) curve)
    (firstCoefficient secondCoefficient : ℝ) :
    twoBonnetSineField (I := I) source last curve first second
        firstCoefficient secondCoefficient =
      fun time =>
        firstCoefficient •
            bonnetSineField (I := I) source last curve first time +
          secondCoefficient •
            bonnetSineField (I := I) source last curve second time := by
  funext time
  unfold twoBonnetSineField bonnetSineField
  module

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [IsRiemannianManifold I M] in
theorem linearCombination_isParallelAlong
    (curve : ℝ → M)
    (first second : FieldAlong (I := I) curve)
    (hcurve : Continuous curve)
    (hfirst : IsParallelAlong (I := I) (M := M) curve first)
    (hsecond : IsParallelAlong (I := I) (M := M) curve second)
    (firstCoefficient secondCoefficient : ℝ) :
    IsParallelAlong (I := I) (M := M) curve
      (fun time =>
        firstCoefficient • first time +
          secondCoefficient • second time) := by
  rw [isParallelAlong_iff]
  intro time
  apply isParallelAt_add
    (I := I) (M := M) curve
      (fun current => firstCoefficient • first current)
      (fun current => secondCoefficient • second current)
      time hcurve
  · exact isParallelAt_const_smul
      (I := I) (M := M) curve first firstCoefficient time hcurve
        (hfirst time (Set.mem_univ time))
  · exact isParallelAt_const_smul
      (I := I) (M := M) curve second secondCoefficient time hcurve
        (hsecond time (Set.mem_univ time))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem linearCombination_inner_self
    (curve : ℝ → M)
    (first second : FieldAlong (I := I) curve)
    (hfirstUnit : ∀ time, inner ℝ (first time) (first time) = 1)
    (hsecondUnit : ∀ time, inner ℝ (second time) (second time) = 1)
    (horthogonal : ∀ time, inner ℝ (first time) (second time) = 0)
    (firstCoefficient secondCoefficient time : ℝ) :
    inner ℝ
        (firstCoefficient • first time + secondCoefficient • second time)
        (firstCoefficient • first time + secondCoefficient • second time) =
      firstCoefficient ^ 2 + secondCoefficient ^ 2 := by
  have horthogonalReverse :
      inner ℝ (second time) (first time) = 0 := by
    rw [real_inner_comm]
    exact horthogonal time
  simp only [inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    hfirstUnit time, hsecondUnit time, horthogonal time,
    horthogonalReverse]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem linearCombination_inner_velocity
    (curve : ℝ → M)
    (first second : FieldAlong (I := I) curve)
    (hfirstNormal : ∀ time,
      inner ℝ (first time) (curveVelocity (I := I) curve time) = 0)
    (hsecondNormal : ∀ time,
      inner ℝ (second time) (curveVelocity (I := I) curve time) = 0)
    (firstCoefficient secondCoefficient time : ℝ) :
    inner ℝ
        (firstCoefficient • first time + secondCoefficient • second time)
        (curveVelocity (I := I) curve time) = 0 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hfirstNormal time, hsecondNormal time]
  ring

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem indexForm_const_smul_self
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (source last : ℝ) (field : FieldAlong (I := I) curve)
    (scalar : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc source last,
      CurveDifferentiableAt (I := I) curve time)
    (hfield : ∀ time ∈ uIcc source last,
      FieldAlongDifferentiableAt (I := I) curve field time) :
    indexForm (I := I) (M := M) cov htor curve source last
        (fun time => scalar • field time)
        (fun time => scalar • field time) =
      scalar ^ 2 *
        indexForm (I := I) (M := M) cov htor curve source last
          field field := by
  rw [indexForm_smul_left
      (I := I) (M := M) cov htor curve source last field
        (fun time => scalar • field time) scalar
        hcurve hcurveDifferentiable hfield,
    indexForm_smul_right
      (I := I) (M := M) cov htor curve source last field field scalar
        hcurve hcurveDifferentiable hfield]
  simp only [smul_eq_mul]
  ring

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem twoBonnetSineField_indexForm_le_modelGap_mul_coeff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve)
    {curvature last : ℝ} (hlast : 0 < last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc 0 last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityDifferentiable : ∀ time ∈ Icc 0 last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hfirstParallel : IsParallelAlong (I := I) (M := M) curve first)
    (hsecondParallel : IsParallelAlong (I := I) (M := M) curve second)
    (hvelocity : ∀ time ∈ Icc 0 last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hfirstNormal : ∀ time,
      inner ℝ (first time) (curveVelocity (I := I) curve time) = 0)
    (hsecondNormal : ∀ time,
      inner ℝ (second time) (curveVelocity (I := I) curve time) = 0)
    (hfirstUnit : ∀ time, inner ℝ (first time) (first time) = 1)
    (hsecondUnit : ∀ time, inner ℝ (second time) (second time) = 1)
    (horthogonal : ∀ time, inner ℝ (first time) (second time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (firstCoefficient secondCoefficient : ℝ)
    (hcoefficients :
      firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0) :
    indexForm (I := I) (M := M) cov htor curve 0 last
        (twoBonnetSineField (I := I) 0 last curve first second
          firstCoefficient secondCoefficient)
        (twoBonnetSineField (I := I) 0 last curve first second
          firstCoefficient secondCoefficient) ≤
      -(curvature - bonnetSineCurvature 0 last) *
          (∫ time in 0..last,
            (sn (bonnetSineCurvature 0 last) time) ^ 2) *
        (firstCoefficient ^ 2 + secondCoefficient ^ 2) := by
  let coefficientSquare :=
    firstCoefficient ^ 2 + secondCoefficient ^ 2
  have hcoefficientSquare : 0 < coefficientSquare := by
    dsimp only [coefficientSquare]
    rcases hcoefficients with hfirstCoefficient | hsecondCoefficient
    · nlinarith [sq_pos_of_ne_zero hfirstCoefficient,
        sq_nonneg secondCoefficient]
    · nlinarith [sq_nonneg firstCoefficient,
        sq_pos_of_ne_zero hsecondCoefficient]
  let coefficientNorm := Real.sqrt coefficientSquare
  have hcoefficientNorm : 0 < coefficientNorm :=
    Real.sqrt_pos.2 hcoefficientSquare
  have hcoefficientNormNe : coefficientNorm ≠ 0 :=
    ne_of_gt hcoefficientNorm
  let unitParallel : FieldAlong (I := I) curve := fun time =>
    (coefficientNorm⁻¹ * firstCoefficient) • first time +
      (coefficientNorm⁻¹ * secondCoefficient) • second time
  have hunitParallel :
      IsParallelAlong (I := I) (M := M) curve unitParallel := by
    exact linearCombination_isParallelAlong
      (I := I) curve first second hcurve hfirstParallel hsecondParallel
        (coefficientNorm⁻¹ * firstCoefficient)
        (coefficientNorm⁻¹ * secondCoefficient)
  have hunitNormal : ∀ time,
      inner ℝ (unitParallel time)
        (curveVelocity (I := I) curve time) = 0 := by
    intro time
    exact linearCombination_inner_velocity
      (I := I) curve first second hfirstNormal hsecondNormal
        (coefficientNorm⁻¹ * firstCoefficient)
        (coefficientNorm⁻¹ * secondCoefficient) time
  have hunitUnit : ∀ time,
      inner ℝ (unitParallel time) (unitParallel time) = 1 := by
    intro time
    rw [linearCombination_inner_self
      (I := I) curve first second hfirstUnit hsecondUnit horthogonal
        (coefficientNorm⁻¹ * firstCoefficient)
        (coefficientNorm⁻¹ * secondCoefficient) time]
    have hnormSquare :
        coefficientNorm ^ 2 = coefficientSquare := by
      exact Real.sq_sqrt hcoefficientSquare.le
    field_simp [hcoefficientNormNe]
    nlinarith
  let unitField :=
    bonnetSineField (I := I) 0 last curve unitParallel
  have hintegrable :
      IndexFormIntegrable (I := I) (M := M) cov htor curve 0 last
        unitField unitField := by
    apply bonnetSineField_indexFormIntegrable
      (I := I) (M := M) cov htor hmet curve unitParallel
        hlast hcurve
    · exact hposition
    · exact hvelocityDifferentiable
    · exact hunitParallel
  have hunitBound :
      indexForm (I := I) (M := M) cov htor curve 0 last
          unitField unitField ≤
        -(curvature - bonnetSineCurvature 0 last) *
          ∫ time in 0..last,
            (sn (bonnetSineCurvature 0 last) time) ^ 2 := by
    have hbound :=
      bonnetSineField_indexForm_le_modelGap
      (I := I) (M := M) (curvature := curvature)
        cov htor curve unitParallel
        hlast hcurve hunitParallel hvelocity
        (fun time _ => hunitNormal time)
        (fun time _ => hunitUnit time)
        hsectional hintegrable
    simpa only [unitField, sub_zero] using hbound
  have hfieldScale :
      twoBonnetSineField (I := I) 0 last curve first second
          firstCoefficient secondCoefficient =
        fun time => coefficientNorm • unitField time := by
    funext time
    simp only [twoBonnetSineField, bonnetSineField, unitField,
      unitParallel, smul_add, smul_smul]
    have hfirstScale :
        coefficientNorm *
            (bonnetSineScalar 0 last time *
              (coefficientNorm⁻¹ * firstCoefficient)) =
          bonnetSineScalar 0 last time * firstCoefficient := by
      field_simp
    have hsecondScale :
        coefficientNorm *
            (bonnetSineScalar 0 last time *
              (coefficientNorm⁻¹ * secondCoefficient)) =
          bonnetSineScalar 0 last time * secondCoefficient := by
      field_simp
    rw [hfirstScale, hsecondScale]
  have hcurveDifferentiable : ∀ time ∈ uIcc 0 last,
      CurveDifferentiableAt (I := I) curve time := by
    intro time _
    exact (hunitParallel time (Set.mem_univ time)).1
  have hunitFieldDifferentiable : ∀ time ∈ uIcc 0 last,
      FieldAlongDifferentiableAt (I := I) curve unitField time := by
    intro time _
    exact (bonnetSineField_twiceDifferentiableAt
      (I := I) (M := M) curve unitParallel hlast time hcurve
        hunitParallel).1
  rw [hfieldScale,
    indexForm_const_smul_self
      (I := I) (M := M) cov htor curve 0 last unitField coefficientNorm
        hcurve hcurveDifferentiable hunitFieldDifferentiable]
  have hnormSquare : coefficientNorm ^ 2 = coefficientSquare :=
    Real.sq_sqrt hcoefficientSquare.le
  rw [hnormSquare]
  calc
    coefficientSquare *
        indexForm (I := I) (M := M) cov htor curve 0 last
          unitField unitField ≤
        coefficientSquare *
          (-(curvature - bonnetSineCurvature 0 last) *
            ∫ time in 0..last,
              (sn (bonnetSineCurvature 0 last) time) ^ 2) :=
      mul_le_mul_of_nonneg_left hunitBound hcoefficientSquare.le
    _ = -(curvature - bonnetSineCurvature 0 last) *
          (∫ time in 0..last,
            (sn (bonnetSineCurvature 0 last) time) ^ 2) *
        (firstCoefficient ^ 2 + secondCoefficient ^ 2) := by
      dsimp only [coefficientSquare]
      ring

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem twoBonnetSineField_indexForm_neg
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve)
    {curvature last : ℝ} (hlast : 0 < last)
    (hmodelCurvature : bonnetSineCurvature 0 last < curvature)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc 0 last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityDifferentiable : ∀ time ∈ Icc 0 last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hfirstParallel : IsParallelAlong (I := I) (M := M) curve first)
    (hsecondParallel : IsParallelAlong (I := I) (M := M) curve second)
    (hvelocity : ∀ time ∈ Icc 0 last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hfirstNormal : ∀ time,
      inner ℝ (first time) (curveVelocity (I := I) curve time) = 0)
    (hsecondNormal : ∀ time,
      inner ℝ (second time) (curveVelocity (I := I) curve time) = 0)
    (hfirstUnit : ∀ time, inner ℝ (first time) (first time) = 1)
    (hsecondUnit : ∀ time, inner ℝ (second time) (second time) = 1)
    (horthogonal : ∀ time, inner ℝ (first time) (second time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (firstCoefficient secondCoefficient : ℝ)
    (hcoefficients :
      firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0) :
    indexForm (I := I) (M := M) cov htor curve 0 last
        (twoBonnetSineField (I := I) 0 last curve first second
          firstCoefficient secondCoefficient)
        (twoBonnetSineField (I := I) 0 last curve first second
          firstCoefficient secondCoefficient) < 0 := by
  have hbound :=
    twoBonnetSineField_indexForm_le_modelGap_mul_coeff
      (I := I) cov htor hmet curve first second hlast hcurve
        hposition hvelocityDifferentiable hfirstParallel hsecondParallel
        hvelocity hfirstNormal hsecondNormal hfirstUnit hsecondUnit
        horthogonal hsectional firstCoefficient secondCoefficient
        hcoefficients
  have hsquareContinuous : Continuous (fun time =>
      (sn (bonnetSineCurvature 0 last) time) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro time
    have hsn : ContinuousAt
        (fun current => sn (bonnetSineCurvature 0 last) current) time := by
      simpa only [sub_zero] using
        (hasDerivAt_sn_sub_source
          (bonnetSineCurvature_pos hlast) 0 time).continuousAt
    change ContinuousAt
      ((fun current => sn (bonnetSineCurvature 0 last) current) ^ 2) time
    exact hsn.pow 2
  have hsquarePositive :
      0 < ∫ time in 0..last,
        (sn (bonnetSineCurvature 0 last) time) ^ 2 := by
    apply intervalIntegral.integral_pos hlast hsquareContinuous.continuousOn
    · intro time _
      exact sq_nonneg _
    · refine ⟨last / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simpa only [bonnetSineScalar, sub_zero, zero_add] using
        sq_pos_of_pos (bonnetSineScalar_midpoint_pos hlast)
  have hcoefficientSquare :
      0 < firstCoefficient ^ 2 + secondCoefficient ^ 2 := by
    rcases hcoefficients with hfirstCoefficient | hsecondCoefficient
    · nlinarith [sq_pos_of_ne_zero hfirstCoefficient,
        sq_nonneg secondCoefficient]
    · nlinarith [sq_nonneg firstCoefficient,
        sq_pos_of_ne_zero hsecondCoefficient]
  have hgap :
      0 < curvature - bonnetSineCurvature 0 last :=
    sub_pos.mpr hmodelCurvature
  exact hbound.trans_lt
    (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hgap) hsquarePositive)
      hcoefficientSquare)

omit [IsRiemannianManifold I M] in
theorem exists_twoDimensionalNegativeIndexFamily
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    (p : M) (velocity : TangentSpace I p)
    (hvelocityUnit : ‖velocity‖ = 1)
    {last : ℝ} (hlast : 0 < last) (hpi : Real.pi ≤ last) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M) p velocity),
      ∃ margin : ℝ,
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M) p velocity) first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M) p velocity) second ∧
      0 < margin ∧
      (∀ firstCoefficient secondCoefficient,
        twoBonnetSineField (I := I) 0 last
          (geodesic (I := I) (M := M) p velocity)
          first second firstCoefficient secondCoefficient 0 = 0) ∧
      (∀ firstCoefficient secondCoefficient,
        twoBonnetSineField (I := I) 0 last
          (geodesic (I := I) (M := M) p velocity)
          first second firstCoefficient secondCoefficient last = 0) ∧
      (∀ firstCoefficient secondCoefficient,
        firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0 →
        indexForm (I := I) (M := M) cov htor
            (geodesic (I := I) (M := M) p velocity) 0 last
            (twoBonnetSineField (I := I) 0 last
              (geodesic (I := I) (M := M) p velocity)
              first second firstCoefficient secondCoefficient)
            (twoBonnetSineField (I := I) 0 last
              (geodesic (I := I) (M := M) p velocity)
              first second firstCoefficient secondCoefficient) ≤
          -margin *
            (firstCoefficient ^ 2 + secondCoefficient ^ 2)) ∧
      ∀ firstCoefficient secondCoefficient,
        firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0 →
        indexForm (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M) p velocity) 0 last
          (twoBonnetSineField (I := I) 0 last
            (geodesic (I := I) (M := M) p velocity)
            first second firstCoefficient secondCoefficient)
          (twoBonnetSineField (I := I) 0 last
            (geodesic (I := I) (M := M) p velocity)
            first second firstCoefficient secondCoefficient) < 0 := by
  let curve := geodesic (I := I) (M := M) p velocity
  obtain ⟨first, second, hfirstParallel, hsecondParallel,
      hfirstUnit, hsecondUnit, hfirstNormal, hsecondNormal,
      horthogonal⟩ :=
    exists_two_orthonormal_parallel_normal_fields
      (I := I) hdim p velocity hvelocityUnit
  have hdimTwo : 2 ≤ Module.finrank ℝ E := by omega
  let curvature := pinchingConstant
    (I := I) (M := M) hdimTwo cov htor
  have hcurvature : 1 < curvature := by
    exact one_lt_pinchingConstant
      (I := I) (M := M) hdimTwo cov htor hpinch
  have hratioNonnegative : 0 ≤ Real.pi / last :=
    div_nonneg Real.pi_pos.le hlast.le
  have hratio : Real.pi / last ≤ 1 :=
    (div_le_one hlast).2 hpi
  have hratioSquare : (Real.pi / last) ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      (sq_le_sq₀ hratioNonnegative (by norm_num : (0 : ℝ) ≤ 1)).2 hratio
  have hmodelCurvature :
      bonnetSineCurvature 0 last < curvature := by
    unfold bonnetSineCurvature
    simpa only [sub_zero] using hratioSquare.trans_lt hcurvature
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong
      (I := I) (M := M) p velocity
  have hposition : ∀ time ∈ Icc 0 last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time := by
    intro time _
    exact geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity time
  have hvelocityDifferentiable : ∀ time ∈ Icc 0 last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time := by
    intro time _
    exact (hvelocityParallel time (Set.mem_univ time)).2.1
  have hvelocity : ∀ time ∈ Icc 0 last,
      ‖curveVelocity (I := I) curve time‖ = 1 := by
    intro time _
    rw [show ‖curveVelocity (I := I) curve time‖ = ‖velocity‖ by
      exact geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) p velocity time, hvelocityUnit]
  have hsectional :
      ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
        curvature ≤ sectionalCurvature (I := I) cov htor frame := by
    intro frame
    exact pinchingConstant_le_sectionalCurvature
      (I := I) (M := M) hdimTwo cov htor frame
  let margin :=
    (curvature - bonnetSineCurvature 0 last) *
      ∫ time in 0..last,
        (sn (bonnetSineCurvature 0 last) time) ^ 2
  have hsquareContinuous : Continuous (fun time =>
      (sn (bonnetSineCurvature 0 last) time) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro time
    have hsn : ContinuousAt
        (fun current => sn (bonnetSineCurvature 0 last) current) time := by
      simpa only [sub_zero] using
        (hasDerivAt_sn_sub_source
          (bonnetSineCurvature_pos hlast) 0 time).continuousAt
    change ContinuousAt
      ((fun current => sn (bonnetSineCurvature 0 last) current) ^ 2) time
    exact hsn.pow 2
  have hsquarePositive :
      0 < ∫ time in 0..last,
        (sn (bonnetSineCurvature 0 last) time) ^ 2 := by
    apply intervalIntegral.integral_pos hlast hsquareContinuous.continuousOn
    · intro time _
      exact sq_nonneg _
    · refine ⟨last / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simpa only [bonnetSineScalar, sub_zero, zero_add] using
        sq_pos_of_pos (bonnetSineScalar_midpoint_pos hlast)
  have hmargin : 0 < margin := by
    exact mul_pos (sub_pos.mpr hmodelCurvature) hsquarePositive
  refine ⟨first, second, margin, hfirstParallel, hsecondParallel,
    hmargin, ?_, ?_, ?_, ?_⟩
  · intro firstCoefficient secondCoefficient
    exact bonnetSineField_source (I := I) 0 last curve
      (fun time =>
        firstCoefficient • first time + secondCoefficient • second time)
  · intro firstCoefficient secondCoefficient
    exact bonnetSineField_last (I := I) hlast curve
      (fun time =>
        firstCoefficient • first time + secondCoefficient • second time)
  · intro firstCoefficient secondCoefficient hcoefficients
    have hbound :=
      twoBonnetSineField_indexForm_le_modelGap_mul_coeff
        (I := I) cov htor hmet curve first second hlast hcurve
          hposition hvelocityDifferentiable hfirstParallel hsecondParallel
          hvelocity hfirstNormal hsecondNormal hfirstUnit hsecondUnit
          horthogonal hsectional firstCoefficient secondCoefficient
          hcoefficients
    calc
      indexForm (I := I) (M := M) cov htor curve 0 last
          (twoBonnetSineField (I := I) 0 last curve first second
            firstCoefficient secondCoefficient)
          (twoBonnetSineField (I := I) 0 last curve first second
            firstCoefficient secondCoefficient) ≤
        -(curvature - bonnetSineCurvature 0 last) *
            (∫ time in 0..last,
              (sn (bonnetSineCurvature 0 last) time) ^ 2) *
          (firstCoefficient ^ 2 + secondCoefficient ^ 2) :=
        hbound
      _ = -margin *
          (firstCoefficient ^ 2 + secondCoefficient ^ 2) := by
        dsimp only [margin]
        ring
  · intro firstCoefficient secondCoefficient hcoefficients
    exact twoBonnetSineField_indexForm_neg
      (I := I) cov htor hmet curve first second hlast hmodelCurvature
        hcurve hposition hvelocityDifferentiable hfirstParallel hsecondParallel
        hvelocity hfirstNormal hsecondNormal hfirstUnit hsecondUnit
        horthogonal hsectional firstCoefficient secondCoefficient
        hcoefficients

noncomputable def HasBasedMorseIndexAtMostOne
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (source last : ℝ) : Prop :=
  ∀ first second : FieldAlong (I := I) curve,
    first source = 0 → first last = 0 →
    second source = 0 → second last = 0 →
    ∃ firstCoefficient secondCoefficient : ℝ,
      (firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0) ∧
        0 ≤ indexForm (I := I) (M := M) cov htor curve source last
          (fun time =>
            firstCoefficient • first time +
              secondCoefficient • second time)
          (fun time =>
            firstCoefficient • first time +
              secondCoefficient • second time)

omit [IsRiemannianManifold I M] in
theorem not_hasBasedMorseIndexAtMostOne_of_pi_le
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    (p : M) (velocity : TangentSpace I p)
    (hvelocityUnit : ‖velocity‖ = 1)
    {last : ℝ} (hlast : 0 < last) (hpi : Real.pi ≤ last) :
    ¬HasBasedMorseIndexAtMostOne
      (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M) p velocity) 0 last := by
  obtain ⟨firstParallel, secondParallel, _margin, _hfirstParallel,
      _hsecondParallel, _hmargin, hsource, hlastZero, _hbound,
      hnegative⟩ :=
    exists_twoDimensionalNegativeIndexFamily
      (I := I) hdim cov htor hmet hpinch p velocity
        hvelocityUnit hlast hpi
  let curve := geodesic (I := I) (M := M) p velocity
  let firstField :=
    bonnetSineField (I := I) 0 last curve firstParallel
  let secondField :=
    bonnetSineField (I := I) 0 last curve secondParallel
  intro hindex
  obtain ⟨firstCoefficient, secondCoefficient, hcoefficients,
      hnonnegative⟩ :=
    hindex firstField secondField
      (bonnetSineField_source
        (I := I) 0 last curve firstParallel)
      (bonnetSineField_last
        (I := I) hlast curve firstParallel)
      (bonnetSineField_source
        (I := I) 0 last curve secondParallel)
      (bonnetSineField_last
        (I := I) hlast curve secondParallel)
  have hfield :
      (fun time =>
        firstCoefficient • firstField time +
          secondCoefficient • secondField time) =
      twoBonnetSineField (I := I) 0 last curve
        firstParallel secondParallel firstCoefficient secondCoefficient := by
    exact (twoBonnetSineField_eq_linearCombination
      (I := I) 0 last curve firstParallel secondParallel
        firstCoefficient secondCoefficient).symm
  rw [hfield] at hnonnegative
  exact (not_lt_of_ge hnonnegative)
    (hnegative firstCoefficient secondCoefficient hcoefficients)

end KlingenbergIndex

end Submission.SphereTheorem
