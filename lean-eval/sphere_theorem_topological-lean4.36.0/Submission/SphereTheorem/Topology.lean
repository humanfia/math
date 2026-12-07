import Submission.SphereTheorem.CriticalPoint
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.UniformSpace.Dini

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Interval Manifold Topology
open Bundle Set CovariantDerivative Metric Filter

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

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem sphereHomeomorph_of_puncturedTangentEmbedding
    (p q : M) (radialMap : TangentSpace I p → M)
    (hembedding : Topology.IsEmbedding radialMap)
    (hrange : Set.range radialMap = {q}ᶜ) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  have hfinrank : Module.finrank ℝ (TangentSpace I p) + 1 =
      Fintype.card (Fin (Module.finrank ℝ E + 1)) := by
    rw [(Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq]
    simp
  let puncturedHomeomorph : M ≃ₜ OnePoint (TangentSpace I p) :=
    (OnePoint.equivOfIsEmbeddingOfRangeEq q radialMap hembedding hrange).symm
  let sphereHomeomorph : OnePoint (TangentSpace I p) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1 :=
    onePointEquivSphereOfFinrankEq hfinrank
  exact ⟨puncturedHomeomorph.trans sphereHomeomorph⟩


omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def puncturedRadialMap (p q : M) (radialMap : TangentSpace I p → M)
    (havoid : ∀ tangent, radialMap tangent ≠ q) :
    TangentSpace I p → {point : M // point ≠ q} :=
  fun tangent => ⟨radialMap tangent, havoid tangent⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem radialMap_isEmbedding_of_puncturedProper
    (p q : M) (radialMap : TangentSpace I p → M)
    (havoid : ∀ tangent, radialMap tangent ≠ q)
    (hproper : IsProperMap
      (puncturedRadialMap (I := I) p q radialMap havoid))
    (hinjective : Function.Injective radialMap) :
    Topology.IsEmbedding radialMap := by
  let puncturedMap := puncturedRadialMap (I := I) p q radialMap havoid
  have hpuncturedInjective : Function.Injective puncturedMap := by
    intro first second hequal
    apply hinjective
    exact congrArg Subtype.val hequal
  have hclosed : Topology.IsClosedEmbedding puncturedMap :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hproper.continuous hpuncturedInjective hproper.isClosedMap
  have hcomposition : radialMap =
      ((fun point : {point : M // point ≠ q} => (point : M)) ∘ puncturedMap) := by
    rfl
  rw [hcomposition]
  exact Topology.IsEmbedding.subtypeVal.comp hclosed.isEmbedding

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem radialMap_range_eq_compl_singleton
    (p q : M) (radialMap : TangentSpace I p → M)
    (havoid : ∀ tangent, radialMap tangent ≠ q)
    (hcover : ∀ point, point ≠ q → ∃ tangent, radialMap tangent = point) :
    Set.range radialMap = {q}ᶜ := by
  ext point
  constructor
  · rintro ⟨tangent, rfl⟩
    exact havoid tangent
  · intro hpoint
    exact hcover point hpoint

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem sphereHomeomorph_of_properPuncturedTangentMap
    (p q : M) (radialMap : TangentSpace I p → M)
    (havoid : ∀ tangent, radialMap tangent ≠ q)
    (hproper : IsProperMap
      (puncturedRadialMap (I := I) p q radialMap havoid))
    (hinjective : Function.Injective radialMap)
    (hcover : ∀ point, point ≠ q → ∃ tangent, radialMap tangent = point) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_puncturedTangentEmbedding (I := I) p q radialMap
  · exact radialMap_isEmbedding_of_puncturedProper
      (I := I) p q radialMap havoid hproper hinjective
  · exact radialMap_range_eq_compl_singleton
      (I := I) p q radialMap havoid hcover


omit [CompleteSpace E] [IsManifold I ∞ M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem puncturedRadialMap_isProper_of_norm_escape
    (p q : M) (radialMap : TangentSpace I p → M)
    (hcontinuous : Continuous radialMap)
    (havoid : ∀ tangent, radialMap tangent ≠ q)
    (hescape : ∀ neighborhood ∈ 𝓝 q, ∃ radius : ℝ,
      ∀ tangent, radius ≤ ‖tangent‖ → radialMap tangent ∈ neighborhood) :
    IsProperMap (puncturedRadialMap (I := I) p q radialMap havoid) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  let puncturedMap := puncturedRadialMap (I := I) p q radialMap havoid
  have hpuncturedContinuous : Continuous puncturedMap :=
    hcontinuous.subtype_mk havoid
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hpuncturedContinuous, ?_⟩
  intro compactSet hcompactSet
  have hcompactValues : IsCompact
      ((fun point : {point : M // point ≠ q} => (point : M)) '' compactSet) :=
    hcompactSet.image continuous_subtype_val
  have hqOutside : q ∉
      (fun point : {point : M // point ≠ q} => (point : M)) '' compactSet := by
    rintro ⟨point, _, hpoint⟩
    exact point.property hpoint
  have hcomplementNeighborhood :
      ((fun point : {point : M // point ≠ q} => (point : M)) '' compactSet)ᶜ ∈
        𝓝 q :=
    hcompactValues.isClosed.isOpen_compl.mem_nhds hqOutside
  obtain ⟨radius, hradius⟩ := hescape _ hcomplementNeighborhood
  have hpreimageClosed : IsClosed (puncturedMap ⁻¹' compactSet) :=
    hcompactSet.isClosed.preimage hpuncturedContinuous
  have hpreimageBounded : Bornology.IsBounded (puncturedMap ⁻¹' compactSet) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : TangentSpace I p)]
    refine ⟨radius, ?_⟩
    intro tangent htangent
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnorm
    have hfar := hradius tangent (le_of_not_ge hnorm)
    apply hfar
    exact ⟨puncturedMap tangent, htangent, rfl⟩
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hpreimageClosed, hpreimageBounded⟩

omit [CompleteSpace E] [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem sphereHomeomorph_of_radialMap_norm_escape
    (p q : M) (radialMap : TangentSpace I p → M)
    (hcontinuous : Continuous radialMap)
    (havoid : ∀ tangent, radialMap tangent ≠ q)
    (hinjective : Function.Injective radialMap)
    (hcover : ∀ point, point ≠ q → ∃ tangent, radialMap tangent = point)
    (hescape : ∀ neighborhood ∈ 𝓝 q, ∃ radius : ℝ,
      ∀ tangent, radius ≤ ‖tangent‖ → radialMap tangent ∈ neighborhood) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_properPuncturedTangentMap
    (I := I) p q radialMap havoid
  · exact puncturedRadialMap_isProper_of_norm_escape
      (I := I) p q radialMap hcontinuous havoid hescape
  · exact hinjective
  · exact hcover


noncomputable def flowRadialBoundaryMap
    (p : M) (radius : ℝ) (tangent : TangentSpace I p) : M :=
  expMap (I := I) (M := M) p
    ((radius / max radius ‖tangent‖) • tangent)

noncomputable def flowRadialMap
    (p : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (tangent : TangentSpace I p) : M :=
  if ‖tangent‖ ≤ radius then
    expMap (I := I) (M := M) p tangent
  else
    compactFieldFlow (I := I) field hfield
      (flowRadialBoundaryMap (I := I) p radius tangent)
      (‖tangent‖ - radius)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem flowRadialBoundaryMap_continuous
    (p : M) (radius : ℝ) (hradius : 0 < radius) :
    Continuous (flowRadialBoundaryMap (I := I) p radius) := by
  have hdenominator : Continuous (fun tangent : TangentSpace I p =>
      max radius ‖tangent‖) :=
    continuous_const.max continuous_norm
  have hdenominatorNe : ∀ tangent : TangentSpace I p,
      max radius ‖tangent‖ ≠ 0 := by
    intro tangent
    exact ne_of_gt (hradius.trans_le (le_max_left radius ‖tangent‖))
  have hscale : Continuous (fun tangent : TangentSpace I p =>
      radius / max radius ‖tangent‖) :=
    continuous_const.div hdenominator hdenominatorNe
  have hscaled : Continuous (fun tangent : TangentSpace I p =>
      (radius / max radius ‖tangent‖) • tangent) :=
    hscale.smul continuous_id
  exact (expMapFiber_contMDiff_two (I := I) (M := M) p).continuous.comp hscaled

omit [IsRiemannianManifold I M] in
theorem flowRadialMap_continuous
    (p : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) (hradius : 0 < radius) :
    Continuous (flowRadialMap (I := I) p field hfield radius) := by
  have hinner : Continuous (fun tangent : TangentSpace I p =>
      expMap (I := I) (M := M) p tangent) :=
    (expMapFiber_contMDiff_two (I := I) (M := M) p).continuous
  have hboundary := flowRadialBoundaryMap_continuous
    (I := I) p radius hradius
  have htime : Continuous (fun tangent : TangentSpace I p =>
      ‖tangent‖ - radius) := continuous_norm.sub continuous_const
  have houter : Continuous (fun tangent : TangentSpace I p =>
      compactFieldFlow (I := I) field hfield
        (flowRadialBoundaryMap (I := I) p radius tangent)
        (‖tangent‖ - radius)) :=
    (compactFieldFlow_continuous (I := I) field hfield).comp
      (hboundary.prodMk htime)
  apply Continuous.if_le hinner houter continuous_norm continuous_const
  intro tangent htangent
  have hradiusNe : radius ≠ 0 := ne_of_gt hradius
  simp only [flowRadialBoundaryMap, htangent, max_self,
    div_self hradiusNe, one_smul, sub_self, compactFieldFlow_zero]


omit [IsRiemannianManifold I M] in
theorem flowRadialMap_norm_escape
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) (hradius : 0 < radius)
    (hflowEscape : ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
      ∀ boundary : TangentSpace I p,
        boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
          minimumTime ≤ time →
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p boundary) time ∈ neighborhood) :
    ∀ neighborhood ∈ 𝓝 q, ∃ minimumNorm : ℝ,
      ∀ tangent : TangentSpace I p, minimumNorm ≤ ‖tangent‖ →
        flowRadialMap (I := I) p field hfield radius tangent ∈ neighborhood := by
  intro neighborhood hneighborhood
  obtain ⟨minimumTime, hminimumTime⟩ :=
    hflowEscape neighborhood hneighborhood
  let minimumNorm := radius + max minimumTime 1
  refine ⟨minimumNorm, ?_⟩
  intro tangent htangent
  have hmaxPos : 0 < max minimumTime 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right minimumTime 1)
  have hnormRadius : radius < ‖tangent‖ := by
    dsimp only [minimumNorm] at htangent
    linarith
  have hnormPos : 0 < ‖tangent‖ := hradius.trans hnormRadius
  let boundary : TangentSpace I p :=
    (radius / max radius ‖tangent‖) • tangent
  have hboundaryNorm : ‖boundary‖ = radius := by
    dsimp only [boundary]
    rw [norm_smul, Real.norm_eq_abs, max_eq_right hnormRadius.le,
      abs_of_pos (div_pos hradius hnormPos), div_mul_cancel₀ radius hnormPos.ne']
  have hboundarySphere : boundary ∈ Metric.sphere 0 radius := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hboundaryNorm
  have htime : minimumTime ≤ ‖tangent‖ - radius := by
    dsimp only [minimumNorm] at htangent
    have hminimumLe : minimumTime ≤ max minimumTime 1 :=
      le_max_left minimumTime 1
    linarith
  have houter := hminimumTime boundary hboundarySphere
    (‖tangent‖ - radius) htime
  rw [flowRadialMap, if_neg (not_le_of_gt hnormRadius)]
  change compactFieldFlow (I := I) field hfield
    (expMap (I := I) (M := M) p boundary) (‖tangent‖ - radius) ∈ neighborhood
  exact houter


omit [IsRiemannianManifold I M] in
theorem sphereHomeomorph_of_flowRadialMap
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) (hradius : 0 < radius)
    (havoid : ∀ tangent,
      flowRadialMap (I := I) p field hfield radius tangent ≠ q)
    (hinjective : Function.Injective
      (flowRadialMap (I := I) p field hfield radius))
    (hcover : ∀ point, point ≠ q → ∃ tangent,
      flowRadialMap (I := I) p field hfield radius tangent = point)
    (hflowEscape : ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
      ∀ boundary : TangentSpace I p,
        boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
          minimumTime ≤ time →
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p boundary) time ∈ neighborhood) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_radialMap_norm_escape
    (I := I) p q (flowRadialMap (I := I) p field hfield radius)
  · exact flowRadialMap_continuous (I := I) p field hfield radius hradius
  · exact havoid
  · exact hinjective
  · exact hcover
  · exact flowRadialMap_norm_escape
      (I := I) p q field hfield radius hradius hflowEscape


set_option maxHeartbeats 10000000 in
theorem flowRadialMap_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) (hradius : 0 < radius)
    (hinnerDistance : ∀ tangent : TangentSpace I p,
      ‖tangent‖ ≤ radius →
        dist (expMap (I := I) (M := M) p tangent) p = ‖tangent‖)
    (hinnerInjective : Set.InjOn (expMap (I := I) (M := M) p)
      {tangent : TangentSpace I p | ‖tangent‖ ≤ radius})
    (hexteriorGood : ∀ boundary : TangentSpace I p,
      ‖boundary‖ = radius → ∀ time : ℝ, 0 ≤ time →
        let point := compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time
        point ≠ p ∧ IsStrictlyDecreasingDirection
          (I := I) p point (field point)) :
    Function.Injective (flowRadialMap (I := I) p field hfield radius) := by
  have hboundaryNorm (tangent : TangentSpace I p)
      (htangent : radius < ‖tangent‖) :
      ‖(radius / max radius ‖tangent‖) • tangent‖ = radius := by
    have hnormPos : 0 < ‖tangent‖ := hradius.trans htangent
    rw [norm_smul, Real.norm_eq_abs, max_eq_right htangent.le,
      abs_of_pos (div_pos hradius hnormPos),
      div_mul_cancel₀ radius hnormPos.ne']
  have hboundaryDistance (tangent : TangentSpace I p)
      (htangent : radius < ‖tangent‖) :
      dist (flowRadialBoundaryMap (I := I) p radius tangent) p = radius := by
    rw [flowRadialBoundaryMap]
    calc
      dist (expMap (I := I) (M := M) p
          ((radius / max radius ‖tangent‖) • tangent)) p =
          ‖(radius / max radius ‖tangent‖) • tangent‖ :=
        hinnerDistance _ (hboundaryNorm tangent htangent).le
      _ = radius := hboundaryNorm tangent htangent
  have hstrict (boundary : TangentSpace I p) (hboundary : ‖boundary‖ = radius)
      (maximumTime : ℝ) (hmaximumTime : 0 ≤ maximumTime) :
      StrictMonoOn (fun time : ℝ =>
        dist (compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time) p)
        (Icc 0 maximumTime) := by
    apply compactFieldFlow_dist_strictMonoOn
      (I := I) (M := M) cov htor hmet hpinch p
        (expMap (I := I) (M := M) p boundary) field hfield hmaximumTime
    intro time htime
    exact hexteriorGood boundary hboundary time htime.1
  have houterDistance (tangent : TangentSpace I p)
      (htangent : radius < ‖tangent‖) :
      radius < dist (flowRadialMap (I := I) p field hfield radius tangent) p := by
    let boundary : TangentSpace I p :=
      (radius / max radius ‖tangent‖) • tangent
    let time := ‖tangent‖ - radius
    have htime : 0 < time := sub_pos.mpr htangent
    have hmono := hstrict boundary (hboundaryNorm tangent htangent) time htime.le
    have hrise := hmono (left_mem_Icc.mpr htime.le)
      (right_mem_Icc.mpr htime.le) htime
    change dist (compactFieldFlow (I := I) field hfield
      (expMap (I := I) (M := M) p boundary) 0) p <
        dist (compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time) p at hrise
    rw [compactFieldFlow_zero] at hrise
    change radius < dist (flowRadialMap (I := I) p field hfield radius tangent) p
    rw [flowRadialMap, if_neg (not_le_of_gt htangent)]
    change radius < dist (compactFieldFlow (I := I) field hfield
      (expMap (I := I) (M := M) p boundary) time) p
    have hbaseDistance := hboundaryDistance tangent htangent
    change dist (expMap (I := I) (M := M) p boundary) p = radius at hbaseDistance
    exact hbaseDistance.symm.trans_lt hrise
  intro first second hequal
  by_cases hfirst : ‖first‖ ≤ radius
  · by_cases hsecond : ‖second‖ ≤ radius
    · apply hinnerInjective hfirst hsecond
      simpa only [flowRadialMap, hfirst, hsecond, if_pos] using hequal
    · have hsecondOuter : radius < ‖second‖ := lt_of_not_ge hsecond
      have hfirstBound := hinnerDistance first hfirst
      have hsecondBound := houterDistance second hsecondOuter
      rw [← hequal, flowRadialMap, if_pos hfirst, hfirstBound] at hsecondBound
      linarith
  · have hfirstOuter : radius < ‖first‖ := lt_of_not_ge hfirst
    by_cases hsecond : ‖second‖ ≤ radius
    · have hfirstBound := houterDistance first hfirstOuter
      have hsecondBound := hinnerDistance second hsecond
      rw [hequal, flowRadialMap, if_pos hsecond, hsecondBound] at hfirstBound
      linarith
    · have hsecondOuter : radius < ‖second‖ := lt_of_not_ge hsecond
      let firstBoundary : TangentSpace I p :=
        (radius / max radius ‖first‖) • first
      let secondBoundary : TangentSpace I p :=
        (radius / max radius ‖second‖) • second
      let firstTime := ‖first‖ - radius
      let secondTime := ‖second‖ - radius
      have hfirstTime : 0 < firstTime := sub_pos.mpr hfirstOuter
      have hsecondTime : 0 < secondTime := sub_pos.mpr hsecondOuter
      have hendpoint : compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p firstBoundary) firstTime =
        compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p secondBoundary) secondTime := by
        simpa only [flowRadialMap, hfirst, hsecond, if_false,
          flowRadialBoundaryMap, firstBoundary, secondBoundary,
          firstTime, secondTime] using hequal
      have hnotLt : ¬ firstTime < secondTime := by
        intro htime
        have horbit := congrArg
          (fun point : M => compactFieldFlow (I := I) field hfield point (-firstTime))
          hendpoint
        have hfirstBack : compactFieldFlow (I := I) field hfield
            (compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p firstBoundary) firstTime)
                (-firstTime) = expMap (I := I) (M := M) p firstBoundary :=
          compactFieldFlow_neg (I := I) field hfield
            (expMap (I := I) (M := M) p firstBoundary) firstTime
        have hsecondShift : compactFieldFlow (I := I) field hfield
            (compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p secondBoundary) secondTime)
                (-firstTime) =
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p secondBoundary)
                (secondTime - firstTime) := by
          rw [← compactFieldFlow_add]
          congr 1
          ring
        rw [hfirstBack, hsecondShift] at horbit
        have hmono := hstrict secondBoundary
          (hboundaryNorm second hsecondOuter) (secondTime - firstTime)
            (sub_nonneg.mpr htime.le)
        have hrise := hmono
          (left_mem_Icc.mpr (sub_nonneg.mpr htime.le))
          (right_mem_Icc.mpr (sub_nonneg.mpr htime.le)) (sub_pos.mpr htime)
        change dist (compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p secondBoundary) 0) p <
            dist (compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p secondBoundary)
                (secondTime - firstTime)) p at hrise
        rw [compactFieldFlow_zero, ← horbit] at hrise
        have hfirstBoundaryDistance := hboundaryDistance first hfirstOuter
        have hsecondBoundaryDistance := hboundaryDistance second hsecondOuter
        change dist (expMap (I := I) (M := M) p firstBoundary) p = radius at hfirstBoundaryDistance
        change dist (expMap (I := I) (M := M) p secondBoundary) p = radius at hsecondBoundaryDistance
        rw [hfirstBoundaryDistance, hsecondBoundaryDistance] at hrise
        exact (lt_irrefl radius hrise)
      have hnotGt : ¬ secondTime < firstTime := by
        intro htime
        have horbit := congrArg
          (fun point : M => compactFieldFlow (I := I) field hfield point (-secondTime))
          hendpoint.symm
        have hsecondBack : compactFieldFlow (I := I) field hfield
            (compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p secondBoundary) secondTime)
                (-secondTime) = expMap (I := I) (M := M) p secondBoundary :=
          compactFieldFlow_neg (I := I) field hfield
            (expMap (I := I) (M := M) p secondBoundary) secondTime
        have hfirstShift : compactFieldFlow (I := I) field hfield
            (compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p firstBoundary) firstTime)
                (-secondTime) =
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p firstBoundary)
                (firstTime - secondTime) := by
          rw [← compactFieldFlow_add]
          congr 1
          ring
        rw [hsecondBack, hfirstShift] at horbit
        have hmono := hstrict firstBoundary
          (hboundaryNorm first hfirstOuter) (firstTime - secondTime)
            (sub_nonneg.mpr htime.le)
        have hrise := hmono
          (left_mem_Icc.mpr (sub_nonneg.mpr htime.le))
          (right_mem_Icc.mpr (sub_nonneg.mpr htime.le)) (sub_pos.mpr htime)
        change dist (compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p firstBoundary) 0) p <
            dist (compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p firstBoundary)
                (firstTime - secondTime)) p at hrise
        rw [compactFieldFlow_zero, ← horbit] at hrise
        have hfirstBoundaryDistance := hboundaryDistance first hfirstOuter
        have hsecondBoundaryDistance := hboundaryDistance second hsecondOuter
        change dist (expMap (I := I) (M := M) p firstBoundary) p = radius at hfirstBoundaryDistance
        change dist (expMap (I := I) (M := M) p secondBoundary) p = radius at hsecondBoundaryDistance
        rw [hfirstBoundaryDistance, hsecondBoundaryDistance] at hrise
        exact (lt_irrefl radius hrise)
      have htimeEq : firstTime = secondTime := le_antisymm
        (le_of_not_gt hnotGt) (le_of_not_gt hnotLt)
      have hboundaryEndpoint :
          expMap (I := I) (M := M) p firstBoundary =
            expMap (I := I) (M := M) p secondBoundary := by
        apply (compactFieldFlow_time_bijective
          (I := I) field hfield firstTime).1
        simpa only [htimeEq] using hendpoint
      have hboundaryEq : firstBoundary = secondBoundary :=
        hinnerInjective (hboundaryNorm first hfirstOuter).le
          (hboundaryNorm second hsecondOuter).le hboundaryEndpoint
      have hnormEq : ‖first‖ = ‖second‖ := by
        dsimp only [firstTime, secondTime] at htimeEq
        linarith
      have hscaledEq : (radius / ‖first‖) • first =
          (radius / ‖first‖) • second := by
        simpa only [firstBoundary, secondBoundary,
          max_eq_right hfirstOuter.le, max_eq_right hsecondOuter.le,
          hnormEq] using hboundaryEq
      have hscaleNe : radius / ‖first‖ ≠ 0 :=
        div_ne_zero hradius.ne' (hradius.trans hfirstOuter).ne'
      exact smul_right_injective (TangentSpace I p) hscaleNe hscaledEq


omit [IsRiemannianManifold I M] in
theorem flowRadialMap_cover
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) (hradius : 0 < radius)
    (hinnerCover : ∀ point : M, dist point p ≤ radius →
      ∃ tangent : TangentSpace I p, ‖tangent‖ ≤ radius ∧
        expMap (I := I) (M := M) p tangent = point)
    (houterCover : ∀ point : M, radius < dist point p → point ≠ q →
      ∃ boundary : TangentSpace I p, ‖boundary‖ = radius ∧
        ∃ time : ℝ, 0 < time ∧
          compactFieldFlow (I := I) field hfield
            (expMap (I := I) (M := M) p boundary) time = point) :
    ∀ point, point ≠ q → ∃ tangent,
      flowRadialMap (I := I) p field hfield radius tangent = point := by
  intro point hpoint
  rcases le_or_gt (dist point p) radius with hinner | houter
  · obtain ⟨tangent, htangent, hendpoint⟩ := hinnerCover point hinner
    exact ⟨tangent, by
      rw [flowRadialMap, if_pos htangent]
      exact hendpoint⟩
  · obtain ⟨boundary, hboundary, time, htime, hendpoint⟩ :=
      houterCover point houter hpoint
    let tangent : TangentSpace I p := ((radius + time) / radius) • boundary
    have hscalePos : 0 < (radius + time) / radius :=
      div_pos (by linarith) hradius
    have htangentNorm : ‖tangent‖ = radius + time := by
      dsimp only [tangent]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscalePos, hboundary]
      field_simp [hradius.ne']
    have htangentOuter : radius < ‖tangent‖ := by
      rw [htangentNorm]
      linarith
    have hboundaryVector :
        (radius / max radius ‖tangent‖) • tangent = boundary := by
      rw [max_eq_right htangentOuter.le, htangentNorm]
      dsimp only [tangent]
      rw [smul_smul]
      have hsumNe : radius + time ≠ 0 := ne_of_gt (by linarith)
      field_simp [hradius.ne', hsumNe]
      simp
    refine ⟨tangent, ?_⟩
    rw [flowRadialMap, if_neg (not_le_of_gt htangentOuter),
      flowRadialBoundaryMap, hboundaryVector, htangentNorm]
    simpa only [add_sub_cancel_left] using hendpoint


omit [IsRiemannianManifold I M] in
theorem flowRadialMap_avoids
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) (hradius : 0 < radius)
    (hseparation : radius < dist q p)
    (hinnerDistance : ∀ tangent : TangentSpace I p,
      ‖tangent‖ ≤ radius →
        dist (expMap (I := I) (M := M) p tangent) p = ‖tangent‖)
    (hexteriorAvoid : ∀ boundary : TangentSpace I p,
      ‖boundary‖ = radius → ∀ time : ℝ, 0 < time →
        compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time ≠ q) :
    ∀ tangent, flowRadialMap (I := I) p field hfield radius tangent ≠ q := by
  intro tangent
  by_cases htangent : ‖tangent‖ ≤ radius
  · rw [flowRadialMap, if_pos htangent]
    intro hendpoint
    have hdistance := hinnerDistance tangent htangent
    rw [hendpoint] at hdistance
    linarith
  · have htangentOuter : radius < ‖tangent‖ := lt_of_not_ge htangent
    have hnormPos : 0 < ‖tangent‖ := hradius.trans htangentOuter
    let boundary : TangentSpace I p :=
      (radius / max radius ‖tangent‖) • tangent
    have hboundary : ‖boundary‖ = radius := by
      dsimp only [boundary]
      rw [norm_smul, Real.norm_eq_abs, max_eq_right htangentOuter.le,
        abs_of_pos (div_pos hradius hnormPos),
        div_mul_cancel₀ radius hnormPos.ne']
    rw [flowRadialMap, if_neg htangent]
    change compactFieldFlow (I := I) field hfield
      (expMap (I := I) (M := M) p boundary) (‖tangent‖ - radius) ≠ q
    exact hexteriorAvoid boundary hboundary (‖tangent‖ - radius)
      (sub_pos.mpr htangentOuter)


structure CompactFieldRadialData
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) : Prop where
  radius_pos : 0 < radius
  separation : radius < dist q p
  innerDistance : ∀ tangent : TangentSpace I p,
    ‖tangent‖ ≤ radius →
      dist (expMap (I := I) (M := M) p tangent) p = ‖tangent‖
  innerInjective : Set.InjOn (expMap (I := I) (M := M) p)
    {tangent : TangentSpace I p | ‖tangent‖ ≤ radius}
  innerCover : ∀ point : M, dist point p ≤ radius →
    ∃ tangent : TangentSpace I p, ‖tangent‖ ≤ radius ∧
      expMap (I := I) (M := M) p tangent = point
  exteriorGood : ∀ boundary : TangentSpace I p,
    ‖boundary‖ = radius → ∀ time : ℝ, 0 ≤ time →
      let point := compactFieldFlow (I := I) field hfield
        (expMap (I := I) (M := M) p boundary) time
      point ≠ p ∧ IsStrictlyDecreasingDirection
        (I := I) p point (field point)
  exteriorAvoid : ∀ boundary : TangentSpace I p,
    ‖boundary‖ = radius → ∀ time : ℝ, 0 < time →
      compactFieldFlow (I := I) field hfield
        (expMap (I := I) (M := M) p boundary) time ≠ q
  exteriorCover : ∀ point : M, radius < dist point p → point ≠ q →
    ∃ boundary : TangentSpace I p, ‖boundary‖ = radius ∧
      ∃ time : ℝ, 0 < time ∧
        compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time = point
  flowEscape : ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
    ∀ boundary : TangentSpace I p,
      boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
        minimumTime ≤ time →
          compactFieldFlow (I := I) field hfield
            (expMap (I := I) (M := M) p boundary) time ∈ neighborhood

theorem sphereHomeomorph_of_compactFieldRadialData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (data : CompactFieldRadialData
      (I := I) p q field hfield radius) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_flowRadialMap
    (I := I) p q field hfield radius data.radius_pos
  · exact flowRadialMap_avoids
      (I := I) p q field hfield radius data.radius_pos data.separation
        data.innerDistance data.exteriorAvoid
  · exact flowRadialMap_injective
      (I := I) cov htor hmet hpinch p field hfield radius data.radius_pos
        data.innerDistance data.innerInjective data.exteriorGood
  · exact flowRadialMap_cover
      (I := I) p q field hfield radius data.radius_pos
        data.innerCover data.exteriorCover
  · exact data.flowEscape



structure CompactFieldExteriorRadialData
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ) : Prop where
  separation : radius < dist q p
  good : ∀ boundary : TangentSpace I p,
    ‖boundary‖ = radius → ∀ time : ℝ, 0 ≤ time →
      let point := compactFieldFlow (I := I) field hfield
        (expMap (I := I) (M := M) p boundary) time
      point ≠ p ∧ IsStrictlyDecreasingDirection
        (I := I) p point (field point)
  avoids : ∀ boundary : TangentSpace I p,
    ‖boundary‖ = radius → ∀ time : ℝ, 0 < time →
      compactFieldFlow (I := I) field hfield
        (expMap (I := I) (M := M) p boundary) time ≠ q
  cover : ∀ point : M, radius < dist point p → point ≠ q →
    ∃ boundary : TangentSpace I p, ‖boundary‖ = radius ∧
      ∃ time : ℝ, 0 < time ∧
        compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time = point
  escape : ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
    ∀ boundary : TangentSpace I p,
      boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
        minimumTime ≤ time →
          compactFieldFlow (I := I) field hfield
            (expMap (I := I) (M := M) p boundary) time ∈ neighborhood

omit [IsRiemannianManifold I M] in
theorem compactFieldRadialData_of_inner_exterior
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (inner : ExpMapRadialBallData (I := I) p radius)
    (exterior : CompactFieldExteriorRadialData
      (I := I) p q field hfield radius) :
    CompactFieldRadialData (I := I) p q field hfield radius := by
  exact ⟨inner.radius_pos, exterior.separation, inner.distance,
    inner.injective, inner.cover, exterior.good, exterior.avoids,
    exterior.cover, exterior.escape⟩

theorem sphereHomeomorph_of_compactFieldExteriorRadialData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (exterior : CompactFieldExteriorRadialData
      (I := I) p q field hfield radius) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_compactFieldRadialData
    (I := I) cov htor hmet hpinch p q field hfield radius
  apply compactFieldRadialData_of_inner_exterior
  · exact expMapRadialBallData_of_lt_globalInjectivityRadius
      (I := I) p radius hradius hglobal
  · exact exterior


omit [IsRiemannianManifold I M] in
theorem compactFieldExteriorRadialData_of_field_zero
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (inner : ExpMapRadialBallData (I := I) p radius)
    (hseparation : radius < dist q p) (hqZero : field q = 0)
    (hgood : ∀ boundary : TangentSpace I p,
      ‖boundary‖ = radius → ∀ time : ℝ, 0 ≤ time →
        let point := compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time
        point ≠ p ∧ IsStrictlyDecreasingDirection
          (I := I) p point (field point))
    (hcover : ∀ point : M, radius < dist point p → point ≠ q →
      ∃ boundary : TangentSpace I p, ‖boundary‖ = radius ∧
        ∃ time : ℝ, 0 < time ∧
          compactFieldFlow (I := I) field hfield
            (expMap (I := I) (M := M) p boundary) time = point)
    (hescape : ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
      ∀ boundary : TangentSpace I p,
        boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
          minimumTime ≤ time →
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p boundary) time ∈ neighborhood) :
    CompactFieldExteriorRadialData
      (I := I) p q field hfield radius := by
  refine ⟨hseparation, hgood, ?_, hcover, hescape⟩
  intro boundary hboundary time htime
  have hboundaryNe : expMap (I := I) (M := M) p boundary ≠ q := by
    intro hendpoint
    have hdistance := inner.distance boundary hboundary.le
    rw [hendpoint, hboundary] at hdistance
    linarith
  exact compactFieldFlow_ne_fixed_of_ne
    (I := I) field hfield q
      (expMap (I := I) (M := M) p boundary) hqZero hboundaryNe time


omit [IsRiemannianManifold I M] in
theorem compactFieldExteriorRadialData_of_pole_flow
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (inner : ExpMapRadialBallData (I := I) p radius)
    (hseparation : radius < dist q p)
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point))
    (hcover : ∀ point : M, radius < dist point p → point ≠ q →
      ∃ boundary : TangentSpace I p, ‖boundary‖ = radius ∧
        ∃ time : ℝ, 0 < time ∧
          compactFieldFlow (I := I) field hfield
            (expMap (I := I) (M := M) p boundary) time = point)
    (hescape : ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
      ∀ boundary : TangentSpace I p,
        boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
          minimumTime ≤ time →
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p boundary) time ∈ neighborhood) :
    CompactFieldExteriorRadialData
      (I := I) p q field hfield radius := by
  apply compactFieldExteriorRadialData_of_field_zero
    (I := I) p q field hfield radius inner hseparation hqZero
  · intro boundary hboundary time htime
    have hinitialNeP : expMap (I := I) (M := M) p boundary ≠ p := by
      intro hendpoint
      have hdistance := inner.distance boundary hboundary.le
      rw [hendpoint, dist_self, hboundary] at hdistance
      linarith [inner.radius_pos]
    have hinitialNeQ : expMap (I := I) (M := M) p boundary ≠ q := by
      intro hendpoint
      have hdistance := inner.distance boundary hboundary.le
      rw [hendpoint, hboundary] at hdistance
      linarith
    let point := compactFieldFlow (I := I) field hfield
      (expMap (I := I) (M := M) p boundary) time
    have hpointNeP : point ≠ p :=
      compactFieldFlow_ne_fixed_of_ne
        (I := I) field hfield p
          (expMap (I := I) (M := M) p boundary) hpZero hinitialNeP time
    have hpointNeQ : point ≠ q :=
      compactFieldFlow_ne_fixed_of_ne
        (I := I) field hfield q
          (expMap (I := I) (M := M) p boundary) hqZero hinitialNeQ time
    exact ⟨hpointNeP, hstrict point hpointNeP hpointNeQ⟩
  · exact hcover
  · exact hescape


set_option maxHeartbeats 5000000 in
theorem compactFieldFlow_dist_strictMono_of_poles
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point))
    (hinitialP : initial ≠ p) (hinitialQ : initial ≠ q) :
    StrictMono (fun time : ℝ =>
      dist (compactFieldFlow (I := I) field hfield initial time) p) := by
  intro first last hfirstLast
  let restarted := compactFieldFlow (I := I) field hfield initial first
  have hrestartedP : restarted ≠ p :=
    compactFieldFlow_ne_fixed_of_ne
      (I := I) field hfield p initial hpZero hinitialP first
  have hrestartedQ : restarted ≠ q :=
    compactFieldFlow_ne_fixed_of_ne
      (I := I) field hfield q initial hqZero hinitialQ first
  have hduration : 0 ≤ last - first := sub_nonneg.mpr hfirstLast.le
  have hincrease : ∀ time ∈ Icc (0 : ℝ) (last - first),
      let point := compactFieldFlow (I := I) field hfield restarted time
      point ≠ p ∧ IsStrictlyDecreasingDirection
        (I := I) p point (field point) := by
    intro time _
    have hpointP : compactFieldFlow (I := I) field hfield restarted time ≠ p :=
      compactFieldFlow_ne_fixed_of_ne
        (I := I) field hfield p restarted hpZero hrestartedP time
    have hpointQ : compactFieldFlow (I := I) field hfield restarted time ≠ q :=
      compactFieldFlow_ne_fixed_of_ne
        (I := I) field hfield q restarted hqZero hrestartedQ time
    exact ⟨hpointP, hstrict _ hpointP hpointQ⟩
  have hmono := compactFieldFlow_dist_strictMonoOn
    (I := I) cov htor hmet hpinch p restarted field hfield hduration hincrease
  have hzero : (0 : ℝ) ∈ Icc 0 (last - first) := ⟨le_rfl, hduration⟩
  have hlast : last - first ∈ Icc (0 : ℝ) (last - first) :=
    ⟨hduration, le_rfl⟩
  have hlt := hmono hzero hlast (sub_pos.mpr hfirstLast)
  dsimp only [restarted] at hlt
  rw [compactFieldFlow_zero] at hlt
  rw [← compactFieldFlow_add] at hlt
  simpa only [sub_add_cancel] using hlt


set_option maxHeartbeats 5000000 in
theorem tendsto_compactFieldFlow_atTop_of_poles
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point))
    (hinitialP : initial ≠ p) (hinitialQ : initial ≠ q) :
    Tendsto (compactFieldFlow (I := I) field hfield initial) atTop (𝓝 q) := by
  let orbit : ℝ → M := compactFieldFlow (I := I) field hfield initial
  let distanceAlong : ℝ → ℝ := fun time => dist (orbit time) p
  have hstrictMono : StrictMono distanceAlong := by
    exact compactFieldFlow_dist_strictMono_of_poles
      (I := I) cov htor hmet hpinch p q initial field hfield
        hpZero hqZero hstrict hinitialP hinitialQ
  have hpointDistance : Continuous (fun point : M => dist point p) :=
    continuous_id.dist continuous_const
  have hbounded : BddAbove (Set.range distanceAlong) := by
    apply (isCompact_range hpointDistance).bddAbove.mono
    intro value hvalue
    obtain ⟨time, rfl⟩ := hvalue
    exact ⟨orbit time, rfl⟩
  let limitDistance : ℝ := ⨆ time : ℝ, distanceAlong time
  have hdistanceTendsto : Tendsto distanceAlong atTop (𝓝 limitDistance) := by
    exact tendsto_atTop_ciSup hstrictMono.monotone hbounded
  have cluster_eq_limit {g : ℝ → ℝ} {value : ℝ}
      (hcluster : MapClusterPt value atTop g)
      (htendsto : Tendsto g atTop (𝓝 limitDistance)) :
      value = limitDistance := by
    obtain ⟨indices, hvalue, hindices⟩ := hcluster.exists_seq_tendsto
    exact tendsto_nhds_unique hvalue (htendsto.comp hindices)
  apply tendsto_nhds_of_unique_mapClusterPt
  intro point hpointCluster
  have hpointDistanceCluster :
      MapClusterPt (dist point p) atTop distanceAlong := by
    simpa only [distanceAlong, orbit, Function.comp_def] using
      MapClusterPt.continuousAt_comp
        hpointDistance.continuousAt hpointCluster
  have hpointLimit : dist point p = limitDistance :=
    cluster_eq_limit hpointDistanceCluster hdistanceTendsto
  have hflowOneContinuous : Continuous (fun point : M =>
      compactFieldFlow (I := I) field hfield point 1) := by
    exact (compactFieldFlow_continuous (I := I) field hfield).comp
      (continuous_id.prodMk continuous_const)
  have hshiftDistanceContinuous : Continuous (fun point : M =>
      dist (compactFieldFlow (I := I) field hfield point 1) p) :=
    hflowOneContinuous.dist continuous_const
  have hshiftDistanceCluster : MapClusterPt
      (dist (compactFieldFlow (I := I) field hfield point 1) p) atTop
      ((fun point : M =>
        dist (compactFieldFlow (I := I) field hfield point 1) p) ∘ orbit) :=
    MapClusterPt.continuousAt_comp
      hshiftDistanceContinuous.continuousAt hpointCluster
  have hshiftAtTop : Tendsto (fun time : ℝ => 1 + time) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hshiftDistanceTendsto : Tendsto
      ((fun point : M =>
        dist (compactFieldFlow (I := I) field hfield point 1) p) ∘ orbit)
      atTop (𝓝 limitDistance) := by
    have hshifted := hdistanceTendsto.comp hshiftAtTop
    have heq :
        ((fun point : M =>
          dist (compactFieldFlow (I := I) field hfield point 1) p) ∘ orbit) =
        distanceAlong ∘ (fun time : ℝ => 1 + time) := by
      funext time
      simp only [distanceAlong, orbit, Function.comp_apply]
      rw [compactFieldFlow_add]
    rw [heq]
    exact hshifted
  have hflowOneLimit :
      dist (compactFieldFlow (I := I) field hfield point 1) p = limitDistance :=
    cluster_eq_limit hshiftDistanceCluster hshiftDistanceTendsto
  have hpointNeP : point ≠ p := by
    intro hpointP
    rw [hpointP, dist_self] at hpointLimit
    have hinitialDistance : 0 < distanceAlong 0 := by
      simp only [distanceAlong, orbit, compactFieldFlow_zero, dist_pos]
      exact hinitialP
    have hlower : distanceAlong 0 ≤ limitDistance := le_ciSup hbounded 0
    linarith
  by_cases hpointQ : point = q
  · exact hpointQ
  · have hpointStrict := compactFieldFlow_dist_strictMono_of_poles
      (I := I) cov htor hmet hpinch p q point field hfield
        hpZero hqZero hstrict hpointNeP hpointQ
    have hlt := hpointStrict (show (0 : ℝ) < 1 by norm_num)
    dsimp only at hlt
    rw [compactFieldFlow_zero, hpointLimit, hflowOneLimit] at hlt
    exact (lt_irrefl limitDistance hlt).elim


set_option maxHeartbeats 5000000 in
theorem tendsto_compactFieldFlow_atBot_of_poles
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q initial : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point))
    (hinitialP : initial ≠ p) (hinitialQ : initial ≠ q) :
    Tendsto (compactFieldFlow (I := I) field hfield initial) atBot (𝓝 p) := by
  let orbit : ℝ → M := compactFieldFlow (I := I) field hfield initial
  let distanceAlong : ℝ → ℝ := fun time => dist (orbit time) p
  have hstrictMono : StrictMono distanceAlong := by
    exact compactFieldFlow_dist_strictMono_of_poles
      (I := I) cov htor hmet hpinch p q initial field hfield
        hpZero hqZero hstrict hinitialP hinitialQ
  have hpointDistance : Continuous (fun point : M => dist point p) :=
    continuous_id.dist continuous_const
  have htop := tendsto_compactFieldFlow_atTop_of_poles
    (I := I) cov htor hmet hpinch p q initial field hfield
      hpZero hqZero hstrict hinitialP hinitialQ
  have hdistanceTop : Tendsto distanceAlong atTop (𝓝 (dist q p)) := by
    simpa only [distanceAlong, orbit, Function.comp_def] using
      hpointDistance.continuousAt.tendsto.comp htop
  have hinitialLtQ : distanceAlong 0 < dist q p := by
    have hfirst := hstrictMono (show (0 : ℝ) < 1 by norm_num)
    have hlast := hstrictMono.monotone.ge_of_tendsto hdistanceTop 1
    exact hfirst.trans_le hlast
  have hbounded : BddBelow (Set.range distanceAlong) := by
    refine ⟨0, ?_⟩
    intro value hvalue
    obtain ⟨time, rfl⟩ := hvalue
    exact dist_nonneg
  let limitDistance : ℝ := ⨅ time : ℝ, distanceAlong time
  have hdistanceTendsto : Tendsto distanceAlong atBot (𝓝 limitDistance) := by
    exact tendsto_atBot_ciInf hstrictMono.monotone hbounded
  have cluster_eq_limit {g : ℝ → ℝ} {value : ℝ}
      (hcluster : MapClusterPt value atBot g)
      (htendsto : Tendsto g atBot (𝓝 limitDistance)) :
      value = limitDistance := by
    obtain ⟨indices, hvalue, hindices⟩ := hcluster.exists_seq_tendsto
    exact tendsto_nhds_unique hvalue (htendsto.comp hindices)
  apply tendsto_nhds_of_unique_mapClusterPt
  intro point hpointCluster
  have hpointDistanceCluster :
      MapClusterPt (dist point p) atBot distanceAlong := by
    simpa only [distanceAlong, orbit, Function.comp_def] using
      MapClusterPt.continuousAt_comp
        hpointDistance.continuousAt hpointCluster
  have hpointLimit : dist point p = limitDistance :=
    cluster_eq_limit hpointDistanceCluster hdistanceTendsto
  have hflowOneContinuous : Continuous (fun point : M =>
      compactFieldFlow (I := I) field hfield point 1) := by
    exact (compactFieldFlow_continuous (I := I) field hfield).comp
      (continuous_id.prodMk continuous_const)
  have hshiftDistanceContinuous : Continuous (fun point : M =>
      dist (compactFieldFlow (I := I) field hfield point 1) p) :=
    hflowOneContinuous.dist continuous_const
  have hshiftDistanceCluster : MapClusterPt
      (dist (compactFieldFlow (I := I) field hfield point 1) p) atBot
      ((fun point : M =>
        dist (compactFieldFlow (I := I) field hfield point 1) p) ∘ orbit) :=
    MapClusterPt.continuousAt_comp
      hshiftDistanceContinuous.continuousAt hpointCluster
  have hshiftAtBot : Tendsto (fun time : ℝ => 1 + time) atBot atBot :=
    Filter.tendsto_atBot_add_const_left atBot 1 tendsto_id
  have hshiftDistanceTendsto : Tendsto
      ((fun point : M =>
        dist (compactFieldFlow (I := I) field hfield point 1) p) ∘ orbit)
      atBot (𝓝 limitDistance) := by
    have hshifted := hdistanceTendsto.comp hshiftAtBot
    have heq :
        ((fun point : M =>
          dist (compactFieldFlow (I := I) field hfield point 1) p) ∘ orbit) =
        distanceAlong ∘ (fun time : ℝ => 1 + time) := by
      funext time
      simp only [distanceAlong, orbit, Function.comp_apply]
      rw [compactFieldFlow_add]
    rw [heq]
    exact hshifted
  have hflowOneLimit :
      dist (compactFieldFlow (I := I) field hfield point 1) p = limitDistance :=
    cluster_eq_limit hshiftDistanceCluster hshiftDistanceTendsto
  by_cases hpointP : point = p
  · exact hpointP
  · have hpointNeQ : point ≠ q := by
      intro hpointQ
      rw [hpointQ] at hpointLimit
      have hupper : limitDistance ≤ distanceAlong 0 := ciInf_le hbounded 0
      linarith
    have hpointStrict := compactFieldFlow_dist_strictMono_of_poles
      (I := I) cov htor hmet hpinch p q point field hfield
        hpZero hqZero hstrict hpointP hpointNeQ
    have hlt := hpointStrict (show (0 : ℝ) < 1 by norm_num)
    dsimp only at hlt
    rw [compactFieldFlow_zero, hpointLimit, hflowOneLimit] at hlt
    exact (lt_irrefl limitDistance hlt).elim


theorem dist_lt_pole_distance_of_ne
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q : M) (hpq : p ≠ q)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point))
    (point : M) (hpointQ : point ≠ q) :
    dist point p < dist q p := by
  by_cases hpointP : point = p
  · rw [hpointP, dist_self]
    exact dist_pos.mpr hpq.symm
  · have hmono := compactFieldFlow_dist_strictMono_of_poles
      (I := I) cov htor hmet hpinch p q point field hfield
        hpZero hqZero hstrict hpointP hpointQ
    have htop := tendsto_compactFieldFlow_atTop_of_poles
      (I := I) cov htor hmet hpinch p q point field hfield
        hpZero hqZero hstrict hpointP hpointQ
    have hdistanceTop : Tendsto
        (fun time : ℝ =>
          dist (compactFieldFlow (I := I) field hfield point time) p)
        atTop (𝓝 (dist q p)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp htop
    have hfirst := hmono (show (0 : ℝ) < 1 by norm_num)
    dsimp only at hfirst
    rw [compactFieldFlow_zero] at hfirst
    exact hfirst.trans_le (hmono.monotone.ge_of_tendsto hdistanceTop 1)


set_option maxHeartbeats 5000000 in
theorem exists_compactFieldFlow_exterior_crossing
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q : M)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (radius : ℝ) (inner : ExpMapRadialBallData (I := I) p radius)
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point))
    (point : M) (hpointExterior : radius < dist point p) (hpointQ : point ≠ q) :
    ∃ boundary : TangentSpace I p, ‖boundary‖ = radius ∧
      ∃ time : ℝ, 0 < time ∧
        compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time = point := by
  have hpointP : point ≠ p := by
    intro hpointP
    rw [hpointP, dist_self] at hpointExterior
    linarith [inner.radius_pos]
  have hback := tendsto_compactFieldFlow_atBot_of_poles
    (I := I) cov htor hmet hpinch p q point field hfield
      hpZero hqZero hstrict hpointP hpointQ
  have heventuallyBall : ∀ᶠ time in atBot,
      compactFieldFlow (I := I) field hfield point time ∈
        Metric.ball p radius :=
    hback.eventually (Metric.ball_mem_nhds p inner.radius_pos)
  obtain ⟨threshold, hthreshold⟩ :=
    Filter.eventually_atBot.mp heventuallyBall
  let maximumTime : ℝ := max 1 (-threshold)
  have hmaximumTime : 0 < maximumTime :=
    lt_of_lt_of_le (by norm_num) (le_max_left 1 (-threshold))
  have hnegativeTime : -maximumTime ≤ threshold := by
    dsimp only [maximumTime]
    linarith [le_max_right 1 (-threshold)]
  have hterminalBall := hthreshold (-maximumTime) hnegativeTime
  have hterminal :
      dist (compactFieldFlow (I := I) field hfield point (-maximumTime)) p ≤
        radius :=
    (Metric.mem_ball.mp hterminalBall).le
  have hdecrease : ∀ time ∈ Icc (0 : ℝ) maximumTime,
      let current := compactFieldFlow (I := I) field hfield point (-time)
      current ≠ p ∧ IsStrictlyDecreasingDirection
        (I := I) p current (field current) := by
    intro time _
    have hcurrentP :
        compactFieldFlow (I := I) field hfield point (-time) ≠ p :=
      compactFieldFlow_ne_fixed_of_ne
        (I := I) field hfield p point hpZero hpointP (-time)
    have hcurrentQ :
        compactFieldFlow (I := I) field hfield point (-time) ≠ q :=
      compactFieldFlow_ne_fixed_of_ne
        (I := I) field hfield q point hqZero hpointQ (-time)
    exact ⟨hcurrentP, hstrict _ hcurrentP hcurrentQ⟩
  obtain ⟨time, htime, _⟩ := existsUnique_compactFieldFlow_level_time
    (I := I) cov htor hmet hpinch p point field hfield
      (dist point p) radius maximumTime hpointExterior hmaximumTime rfl
        hterminal hdecrease
  have htimePos : 0 < time := by
    rcases htime.1 with ⟨htimeNonneg, _⟩
    exact lt_of_le_of_ne htimeNonneg fun htimeZero => by
      rw [← htimeZero, neg_zero, compactFieldFlow_zero] at htime
      linarith
  let boundaryPoint := compactFieldFlow (I := I) field hfield point (-time)
  have hboundaryDistance : dist boundaryPoint p = radius := htime.2
  obtain ⟨boundary, hboundaryNorm, hboundaryExp⟩ :=
    inner.cover boundaryPoint hboundaryDistance.le
  have hboundaryExact : ‖boundary‖ = radius := by
    have hdistance := inner.distance boundary hboundaryNorm
    rw [hboundaryExp, hboundaryDistance] at hdistance
    exact hdistance.symm
  refine ⟨boundary, hboundaryExact, time, htimePos, ?_⟩
  rw [hboundaryExp]
  simpa only [neg_neg] using compactFieldFlow_neg
    (I := I) field hfield point (-time)


set_option maxHeartbeats 5000000 in
theorem exists_compactFieldFlow_uniform_escape
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q : M) (hpq : p ≠ q)
    (field : (y : M) → TangentSpace I y) (hfield : CMDiff 1 (T% field))
    (radius : ℝ) (inner : ExpMapRadialBallData (I := I) p radius)
    (hseparation : radius < dist q p)
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point)) :
    ∀ neighborhood ∈ 𝓝 q, ∃ minimumTime : ℝ,
      ∀ boundary : TangentSpace I p,
        boundary ∈ Metric.sphere 0 radius → ∀ time : ℝ,
          minimumTime ≤ time →
            compactFieldFlow (I := I) field hfield
              (expMap (I := I) (M := M) p boundary) time ∈ neighborhood := by
  let level := DistanceLevel p radius
  let flowDistance : ℝ → level → ℝ := fun time initial =>
    dist (compactFieldFlow (I := I) field hfield initial time) p
  have hlevelNeP (initial : level) : (initial : M) ≠ p := by
    intro hinitial
    have hlevel := initial.property
    rw [hinitial, dist_self] at hlevel
    linarith [inner.radius_pos]
  have hlevelNeQ (initial : level) : (initial : M) ≠ q := by
    intro hinitial
    have hlevel := initial.property
    rw [hinitial] at hlevel
    linarith
  have hflowDistanceContinuous (time : ℝ) : Continuous (flowDistance time) := by
    have hflowContinuous : Continuous (fun initial : level =>
        compactFieldFlow (I := I) field hfield initial time) :=
      (compactFieldFlow_continuous (I := I) field hfield).comp
        (continuous_subtype_val.prodMk continuous_const)
    exact hflowContinuous.dist continuous_const
  have hflowDistanceMonotone : Monotone flowDistance := by
    intro first last hfirstLast initial
    by_cases heq : first = last
    · rw [heq]
    · exact (compactFieldFlow_dist_strictMono_of_poles
        (I := I) cov htor hmet hpinch p q initial field hfield
          hpZero hqZero hstrict (hlevelNeP initial) (hlevelNeQ initial))
            (lt_of_le_of_ne hfirstLast heq) |>.le
  have hflowDistanceTendsto (initial : level) : Tendsto
      (fun time => flowDistance time initial) atTop (𝓝 (dist q p)) := by
    have horbit := tendsto_compactFieldFlow_atTop_of_poles
      (I := I) cov htor hmet hpinch p q initial field hfield
        hpZero hqZero hstrict (hlevelNeP initial) (hlevelNeQ initial)
    exact (continuous_id.dist continuous_const).continuousAt.tendsto.comp horbit
  have huniform : TendstoUniformly flowDistance (fun _ : level => dist q p) atTop :=
    hflowDistanceMonotone.tendstoUniformly_of_forall_tendsto
      hflowDistanceContinuous continuous_const hflowDistanceTendsto
  intro neighborhood hneighborhood
  obtain ⟨openSet, hopenSubset, hopen, hqOpen⟩ :=
    _root_.mem_nhds_iff.mp hneighborhood
  let targetSet : Set M := openSet ∩ {p}ᶜ
  have htargetOpen : IsOpen targetSet := hopen.inter isOpen_compl_singleton
  have hqTarget : q ∈ targetSet := ⟨hqOpen, hpq.symm⟩
  have htargetSubset : targetSet ⊆ neighborhood :=
    fun point hpoint => hopenSubset hpoint.1
  have htargetComplCompact : IsCompact targetSetᶜ :=
    htargetOpen.isClosed_compl.isCompact
  have htargetComplNonempty : targetSetᶜ.Nonempty := by
    refine ⟨p, ?_⟩
    simp [targetSet]
  obtain ⟨maximumPoint, hmaximumCompl, hmaximum⟩ :=
    htargetComplCompact.exists_isMaxOn htargetComplNonempty
      (continuous_id.dist continuous_const).continuousOn
  have hmaximumNeQ : maximumPoint ≠ q := by
    intro hmaximumQ
    subst maximumPoint
    exact hmaximumCompl hqTarget
  have hmaximumLt : dist maximumPoint p < dist q p :=
    dist_lt_pole_distance_of_ne
      (I := I) cov htor hmet hpinch p q hpq field hfield
        hpZero hqZero hstrict maximumPoint hmaximumNeQ
  let epsilon := dist q p - dist maximumPoint p
  have hepsilon : 0 < epsilon := sub_pos.mpr hmaximumLt
  have huniformEventually : ∀ᶠ time in atTop,
      ∀ initial : level,
        dist (dist q p) (flowDistance time initial) < epsilon :=
    Metric.tendstoUniformly_iff.mp huniform epsilon hepsilon
  obtain ⟨minimumTime, hminimumTime⟩ :=
    Filter.eventually_atTop.mp huniformEventually
  refine ⟨minimumTime, ?_⟩
  intro boundary hboundary time htime
  have hboundaryNorm : ‖boundary‖ = radius := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hboundary
  have hboundaryDistance :
      dist (expMap (I := I) (M := M) p boundary) p = radius := by
    rw [inner.distance boundary hboundaryNorm.le, hboundaryNorm]
  let initial : level :=
    ⟨expMap (I := I) (M := M) p boundary, hboundaryDistance⟩
  have hclose := hminimumTime time htime initial
  have hdistanceAbove : dist maximumPoint p < flowDistance time initial := by
    rw [Real.dist_eq] at hclose
    have habs := abs_lt.mp hclose
    dsimp only [epsilon] at habs
    linarith
  have hflowTarget :
      compactFieldFlow (I := I) field hfield
        (expMap (I := I) (M := M) p boundary) time ∈ targetSet := by
    by_contra hnotTarget
    have hflowCompl :
        compactFieldFlow (I := I) field hfield
          (expMap (I := I) (M := M) p boundary) time ∈ targetSetᶜ :=
      hnotTarget
    have hboundedDistance := hmaximum hflowCompl
    exact (not_lt_of_ge hboundedDistance) hdistanceAbove
  exact htargetSubset hflowTarget


set_option maxHeartbeats 5000000 in
theorem compactFieldExteriorRadialData_of_global_pole_flow
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p q : M) (field : (y : M) → TangentSpace I y)
    (hfield : CMDiff 1 (T% field)) (radius : ℝ)
    (inner : ExpMapRadialBallData (I := I) p radius)
    (hseparation : radius < dist q p)
    (hpZero : field p = 0) (hqZero : field q = 0)
    (hstrict : ∀ point, point ≠ p → point ≠ q →
      IsStrictlyDecreasingDirection (I := I) p point (field point)) :
    CompactFieldExteriorRadialData
      (I := I) p q field hfield radius := by
  have hpq : p ≠ q := by
    intro hpq
    subst q
    rw [dist_self] at hseparation
    linarith [inner.radius_pos]
  apply compactFieldExteriorRadialData_of_pole_flow
    (I := I) p q field hfield radius inner hseparation hpZero hqZero hstrict
  · intro point hpointExterior hpointQ
    exact exists_compactFieldFlow_exterior_crossing
      (I := I) cov htor hmet hpinch p q field hfield radius inner
        hpZero hqZero hstrict point hpointExterior hpointQ
  · exact exists_compactFieldFlow_uniform_escape
      (I := I) cov htor hmet hpinch p q hpq field hfield radius inner
        hseparation hpZero hqZero hstrict


set_option maxHeartbeats 7000000 in
theorem sphereHomeomorph_of_globalHingeComparison
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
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
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  obtain ⟨field, hfield, hpZero, hqZero, hstrict⟩ :=
    exists_smooth_twoPole_strictlyDecreasingField
      (I := I) hdim cov htor hpinch p q hpq hdiameter hthreshold
        hglobal hcomparison
  let radius := min (globalInjectivityRadius (I := I) (M := M)) (dist q p) / 2
  have hdistance : 0 < dist q p := dist_pos.mpr hpq.symm
  have hminimum : 0 < min
      (globalInjectivityRadius (I := I) (M := M)) (dist q p) :=
    lt_min hglobal hdistance
  have hradius : 0 < radius := by
    dsimp only [radius]
    positivity
  have hradiusGlobal : radius < globalInjectivityRadius (I := I) (M := M) := by
    dsimp only [radius]
    have hle := min_le_left
      (globalInjectivityRadius (I := I) (M := M)) (dist q p)
    linarith
  have hseparation : radius < dist q p := by
    dsimp only [radius]
    have hle := min_le_right
      (globalInjectivityRadius (I := I) (M := M)) (dist q p)
    linarith
  let inner := expMapRadialBallData_of_lt_globalInjectivityRadius
    (I := I) p radius hradius hradiusGlobal
  have exterior := compactFieldExteriorRadialData_of_global_pole_flow
    (I := I) cov htor hmet hpinch p q field hfield radius inner hseparation
      hpZero hqZero hstrict
  exact sphereHomeomorph_of_compactFieldExteriorRadialData
    (I := I) cov htor hmet hpinch p q field hfield radius hradius
      hradiusGlobal exterior



set_option maxHeartbeats 7000000 in
theorem sphereHomeomorph_of_injectivity_of_globalHingeComparison
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hinjectivity : Real.pi / 2 ≤
      globalInjectivityRadius (I := I) (M := M))
    (hcomparison : GlobalWeakHingeComparison (I := I) (M := M)
      (pinchingConstant (I := I) hdim cov htor)) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  obtain ⟨p, q, hpqDiameter⟩ := manifoldDiameter_attained (M := M)
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hsqrt : 1 < Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [one_pow] using
      one_lt_pinchingConstant (I := I) hdim cov htor hpinch
  have hdenominator : 0 <
      2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
    positivity
  have hscaled : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) <
        Real.pi / 2 := by
    apply (div_lt_div_iff_of_pos_left Real.pi_pos hdenominator (by norm_num)).2
    nlinarith
  have hthreshold : Real.pi /
      (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) < dist p q := by
    apply hscaled.trans_le
    exact (hinjectivity.trans
      (globalInjectivityRadius_le_manifoldDiameter (I := I) (M := M) hdim)).trans_eq
        hpqDiameter.symm
  have hpq : p ≠ q := by
    intro hpq
    subst q
    rw [dist_self] at hthreshold
    have hscaledPositive : 0 < Real.pi /
        (2 * Real.sqrt (pinchingConstant (I := I) hdim cov htor)) := by
      positivity
    linarith
  have hglobal : 0 < globalInjectivityRadius (I := I) (M := M) := by
    linarith [Real.pi_pos]
  apply sphereHomeomorph_of_globalHingeComparison
    (I := I) hdim cov htor hmet hpinch p q hpq
      (fun first last => (dist_le_manifoldDiameter (M := M) first last).trans_eq
        hpqDiameter.symm)
      hthreshold hglobal
  intro point hpointP hpointQ first last hfirst hlast
  exact hcomparison point p q first last hfirst.1 hlast.1 hfirst.2 hlast.2

set_option maxHeartbeats 7000000 in
theorem sphereHomeomorph_of_noShortLoop_of_globalHingeComparison
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hnoShortLoop : HasNoClosedGeodesicLoopBelowPi (I := I) (M := M))
    (hcomparison : GlobalWeakHingeComparison (I := I) (M := M)
      (pinchingConstant (I := I) hdim cov htor)) :
    Nonempty
      (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  exact sphereHomeomorph_of_injectivity_of_globalHingeComparison
    (I := I) hdim cov htor hmet hpinch
      (pi_div_two_le_globalInjectivityRadius_of_no_short_loop
        (I := I) (M := M) hdim cov htor hmet hpinch hnoShortLoop)
      hcomparison


end Submission.SphereTheorem
