import Submission.SphereTheorem.Comparison
import Submission.SphereTheorem.MinimizingGeodesic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ImplicitContDiff

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Interval Manifold Topology
open Bundle MeasureTheory Set CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

noncomputable def RadialMinimizesTo
    (p : M) (velocity : TangentSpace I p) (time : ℝ) : Prop :=
  0 ≤ time ∧ ∀ current ∈ Icc (0 : ℝ) time,
    dist p (geodesic (I := I) (M := M) p velocity current) = current

noncomputable def cutTimeSet (p : M) (velocity : TangentSpace I p) : Set ℝ :=
  {time | RadialMinimizesTo (I := I) (M := M) p velocity time}

noncomputable def cutTime (p : M) (velocity : TangentSpace I p) : ℝ :=
  sSup (cutTimeSet (I := I) (M := M) p velocity)

noncomputable def injectivityRadiusAt (p : M) : ℝ :=
  sInf {radius | ∃ velocity : TangentSpace I p,
    ‖velocity‖ = 1 ∧ radius = cutTime (I := I) (M := M) p velocity}

noncomputable def globalInjectivityRadius : ℝ :=
  sInf {radius | ∃ p : M, ∃ velocity : TangentSpace I p,
    ‖velocity‖ = 1 ∧ radius = cutTime (I := I) (M := M) p velocity}

noncomputable def unitTangentStateSet : Set (TangentBundle I M) :=
  {state | ‖state.2‖ = 1}

noncomputable abbrev UnitTangentState := ↥(unitTangentStateSet (I := I) (M := M))

noncomputable def cutTimeState (state : TangentBundle I M) : ℝ :=
  cutTime (I := I) (M := M) state.1 state.2

omit [CompleteSpace E] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem unitTangentStateSet_isCompact :
    IsCompact (unitTangentStateSet (I := I) (M := M)) := by
  have hclosed : IsClosed (unitTangentStateSet (I := I) (M := M)) :=
    isClosed_eq (tangentNorm_continuous (I := I) (M := M)) continuous_const
  apply (boundedSpeedStates_isCompact (I := I) (M := M) 1).of_isClosed_subset hclosed
  intro state hstate
  exact hstate.le

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_unitTangentState_isMinOn_cutTimeState
    (hnonempty : (unitTangentStateSet (I := I) (M := M)).Nonempty)
    (hsemicontinuous : LowerSemicontinuousOn
      (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M))) :
    ∃ state ∈ unitTangentStateSet (I := I) (M := M),
      IsMinOn (cutTimeState (I := I) (M := M))
        (unitTangentStateSet (I := I) (M := M)) state := by
  apply hsemicontinuous.exists_isMinOn
  · exact hnonempty
  · exact unitTangentStateSet_isCompact (I := I) (M := M)

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem unitTangentStateSet_nonempty [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) :
    (unitTangentStateSet (I := I) (M := M)).Nonempty := by
  let p : M := Classical.choice inferInstance
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  have htangentDim : 0 < Module.finrank ℝ (TangentSpace I p) := by
    rw [(Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq]
    exact hdim
  letI : Nontrivial (TangentSpace I p) := Module.finrank_pos_iff.mp htangentDim
  obtain ⟨velocity, hvelocity⟩ := exists_norm_eq (TangentSpace I p) zero_le_one
  exact ⟨⟨p, velocity⟩, hvelocity⟩

noncomputable def IsRadiallyConjugate
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (p : M) (velocity : TangentSpace I p) (time : ℝ) : Prop :=
  IsConjugateTime (I := I) (M := M) cov htor
    (geodesic (I := I) (M := M) p velocity) 0 time

noncomputable def IsScaledRadiallyConjugate
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (p : M) (velocity : TangentSpace I p) (time : ℝ) : Prop :=
  IsConjugateTime (I := I) (M := M) cov htor
    (geodesic (I := I) (M := M) p (time • velocity)) 0 1

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_expMap_injective_nhds_of_tangentMap_injective
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ∃ source ∈ 𝓝 tangent,
      Set.InjOn (fun w => expMap (I := I) (M := M) p w) source := by
  let endpoint := expMap (I := I) (M := M) p tangent
  let coordinateExp : TangentSpace I p → E := fun w =>
    extChartAt I endpoint (expMap (I := I) (M := M) p w)
  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp := (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp tangent
      ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘ fun w => expMap (I := I) (M := M) p w) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
      (fun w => expMap (I := I) (M := M) p w) tangent :=
    ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt).mdifferentiableAt
      (by norm_num)
  have hendpointSource : endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (w : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent w =
        Submission.GeodesicODE.modelToTangent I endpoint endpoint (derivative w) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun u => expMap (I := I) (M := M) p u) tangent w
      hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  have hkernel : derivative.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hderivativeInjective
  have hrange : derivative.range = ⊤ :=
    LinearMap.range_eq_top.mpr hderivativeSurjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative hkernel hrange
  have hhasDerivative : HasFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent := by
    simpa only [derivativeEquiv, ContinuousLinearEquiv.coe_ofBijective] using
      (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt
  let localInverse := hcoordinateExp.toOpenPartialHomeomorph
    coordinateExp hhasDerivative (by norm_num)
  have htangentSource : tangent ∈ localInverse.source :=
    hcoordinateExp.mem_toOpenPartialHomeomorph_source
      hhasDerivative (by norm_num)
  refine ⟨localInverse.source, localInverse.open_source.mem_nhds htangentSource, ?_⟩
  intro first hfirst second hsecond hequal
  apply localInverse.injOn hfirst hsecond
  change coordinateExp first = coordinateExp second
  exact congrArg (extChartAt I endpoint) hequal

noncomputable def IsMinimizingExpMapVector (p : M) (tangent : TangentSpace I p) : Prop :=
  ‖tangent‖ = dist p (expMap (I := I) (M := M) p tangent)

private theorem eventually_lt_zero_of_hasDerivAt_neg
    {function : ℝ → ℝ} {derivative : ℝ}
    (hderivative : HasDerivAt function derivative 0) (hnegative : derivative < 0) :
    ∀ᶠ time in 𝓝[>] (0 : ℝ), function time < function 0 := by
  have hslope : Tendsto (slope function 0) (𝓝[>] (0 : ℝ)) (𝓝 derivative) := by
    apply tendsto_nhdsWithin_mono_left
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ by
        intro time htime
        simpa only [mem_compl_iff, mem_singleton_iff] using htime.ne')
    exact hderivative.tendsto_slope
  have hslopeNegative : ∀ᶠ time in 𝓝[>] (0 : ℝ), slope function 0 time < 0 :=
    (tendsto_order.mp hslope).2 0 hnegative
  filter_upwards [hslopeNegative, eventually_mem_nhdsWithin] with time hslopeTime htime
  have htimePos : 0 < time := htime
  have hinversePos : 0 < time⁻¹ := inv_pos.mpr htimePos
  simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul] at hslopeTime
  nlinarith

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_expMap_inverse_variation
    (p q : M) (tangent : TangentSpace I p)
    (htangentEndpoint : expMap (I := I) (M := M) p tangent = q)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent))
    (endpointDirection : TangentSpace I q) :
    ∃ (variation : ℝ → TangentSpace I p) (direction : TangentSpace I p),
      variation 0 = tangent ∧
      ((inner ℝ tangent direction + inner ℝ direction tangent < 0) →
        ∀ᶠ time in 𝓝[>] (0 : ℝ),
          inner ℝ (variation time) (variation time) < inner ℝ tangent tangent) ∧
      (∀ test : TangentSpace I p,
        ContinuousAt (fun time => inner ℝ (variation time) test) 0) ∧
      htangentEndpoint ▸
          expMapTangentMap (I := I) (M := M) p tangent direction =
        endpointDirection ∧
      ∀ᶠ time in 𝓝 0,
        expMap (I := I) (M := M) p (variation time) =
          (extChartAt I q).symm
            (extChartAt I q q + time •
              ((trivializationAt E (TangentSpace I) q) ⟨q, endpointDirection⟩).2) := by
  subst q
  let endpoint := expMap (I := I) (M := M) p tangent
  let coordinateExp : TangentSpace I p → E := fun w =>
    extChartAt I endpoint (expMap (I := I) (M := M) p w)
  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp := (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp tangent
      ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘ fun w => expMap (I := I) (M := M) p w) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
      (fun w => expMap (I := I) (M := M) p w) tangent :=
    ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt).mdifferentiableAt
      (by norm_num)
  have hendpointSource : endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (w : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent w =
        Submission.GeodesicODE.modelToTangent I endpoint endpoint (derivative w) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun u => expMap (I := I) (M := M) p u) tangent w
      hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  have hkernel : derivative.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hderivativeInjective
  have hrange : derivative.range = ⊤ :=
    LinearMap.range_eq_top.mpr hderivativeSurjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative hkernel hrange
  have hhasDerivative : HasFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent := by
    simpa only [derivativeEquiv, ContinuousLinearEquiv.coe_ofBijective] using
      (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt
  have hstrictDerivative : HasStrictFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent :=
    hcoordinateExp.hasStrictFDerivAt' hhasDerivative (by norm_num)
  let endpointCoordinate : E := extChartAt I endpoint endpoint
  let endpointDirectionCoordinate : E :=
    ((trivializationAt E (TangentSpace I) endpoint) ⟨endpoint, endpointDirection⟩).2
  let coordinateCurve : ℝ → E := fun time =>
    endpointCoordinate + time • endpointDirectionCoordinate
  let variation : ℝ → TangentSpace I p := fun time =>
    hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
      (coordinateCurve time)
  let direction : TangentSpace I p :=
    derivativeEquiv.symm endpointDirectionCoordinate
  have hcoordinateAtTangent : coordinateExp tangent = endpointCoordinate := rfl
  have hcoordinateCurveZero : coordinateCurve 0 = coordinateExp tangent := by
    simp only [coordinateCurve, zero_smul, add_zero, hcoordinateAtTangent]
  have hvariationZero : variation 0 = tangent := by
    dsimp only [variation]
    rw [hcoordinateCurveZero]
    exact hstrictDerivative.localInverse_apply_image
  have hcoordinateCurveDerivative :
      HasDerivAt coordinateCurve endpointDirectionCoordinate 0 := by
    simpa only [coordinateCurve, id_eq, one_smul] using
      ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const endpointDirectionCoordinate).const_add
        endpointCoordinate
  have hvariationDerivative := by
    have hlocalInverseDerivative : HasFDerivAt
        (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent)
        (derivativeEquiv.symm : E →L[ℝ] TangentSpace I p) (coordinateCurve 0) := by
      rw [hcoordinateCurveZero]
      exact hstrictDerivative.to_localInverse.hasFDerivAt
    have hlocalInverseDerivative :=
      hlocalInverseDerivative.comp_hasDerivAt
        0 hcoordinateCurveDerivative
    exact hlocalInverseDerivative
  have hnormDecrease
      (hnegative : inner ℝ tangent direction + inner ℝ direction tangent < 0) :
      ∀ᶠ time in 𝓝[>] (0 : ℝ),
        inner ℝ (variation time) (variation time) < inner ℝ tangent tangent := by
    have hnormDerivative := hvariationDerivative.inner ℝ hvariationDerivative
    have hnegativeRaw :
        inner ℝ
            (((hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent) ∘
              coordinateCurve) 0)
            (derivativeEquiv.symm endpointDirectionCoordinate) +
          inner ℝ (derivativeEquiv.symm endpointDirectionCoordinate)
            (((hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent) ∘
              coordinateCurve) 0) < 0 := by
      have hzeroRaw :
          hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
            (coordinateCurve 0) = tangent := hvariationZero
      rw [Function.comp_apply, hzeroRaw]
      simpa only [direction] using hnegative
    have hdecrease :=
      eventually_lt_zero_of_hasDerivAt_neg hnormDerivative hnegativeRaw
    simpa only [Function.comp_apply, variation, hvariationZero] using hdecrease
  have hpairingContinuous (test : TangentSpace I p) :
      ContinuousAt (fun time => inner ℝ (variation time) test) 0 := by
    have hcontinuous := hvariationDerivative.continuousAt.inner (𝕜 := ℝ)
      (show ContinuousAt (fun _ : ℝ => test) 0 from continuousAt_const)
    simpa only [Function.comp_apply, variation] using hcontinuous
  have hdirectionMap :
      expMapTangentMap (I := I) (M := M) p tangent direction =
        endpointDirection := by
    rw [htangentMap]
    have hderivativeDirection : derivative direction = endpointDirectionCoordinate := by
      change derivativeEquiv (derivativeEquiv.symm endpointDirectionCoordinate) =
        endpointDirectionCoordinate
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hderivativeDirection]
    exact modelToTangent_self_coordinate (I := I) (M := M) endpoint endpointDirection
  have hrightInverse : ∀ᶠ time in 𝓝 0,
      coordinateExp (variation time) = coordinateCurve time := by
    have hright := hstrictDerivative.eventually_right_inverse
    have hcoordinateCurveTendsto : Tendsto coordinateCurve (𝓝 0)
        (𝓝 (coordinateExp tangent)) := by
      rw [← hcoordinateCurveZero]
      exact hcoordinateCurveDerivative.continuousAt
    exact hcoordinateCurveTendsto.eventually hright
  have hexpSource : ∀ᶠ time in 𝓝 0,
      expMap (I := I) (M := M) p (variation time) ∈
        (extChartAt I endpoint).source := by
    have hexpContinuous : ContinuousAt
        (fun w => expMap (I := I) (M := M) p w) tangent :=
      ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt).continuousAt
    have hexpContinuousAtVariationZero : ContinuousAt
        (fun w => expMap (I := I) (M := M) p w)
          (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
            (coordinateCurve 0)) := by
      rw [show hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
        (coordinateCurve 0) = tangent from hvariationZero]
      exact hexpContinuous
    have hexpVariationContinuous :=
      ContinuousAt.comp (x := (0 : ℝ))
        hexpContinuousAtVariationZero hvariationDerivative.continuousAt
    have hsourceAtZero :
        expMap (I := I) (M := M) p
            (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
              (coordinateCurve 0)) ∈
          (extChartAt I endpoint).source := by
      have hzeroEq :
          hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
            (coordinateCurve 0) = tangent := hvariationZero
      have hexpZero :
          expMap (I := I) (M := M) p
              (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
                (coordinateCurve 0)) = endpoint :=
        congrArg (fun w => expMap (I := I) (M := M) p w) hzeroEq
      exact hexpZero ▸ hendpointSource
    have hsourceTimes := hexpVariationContinuous.preimage_mem_nhds
      ((isOpen_extChartAt_source endpoint).mem_nhds hsourceAtZero)
    filter_upwards [hsourceTimes] with time htime
    exact htime
  refine ⟨variation, direction, hvariationZero,
    hnormDecrease, hpairingContinuous, hdirectionMap, ?_⟩
  filter_upwards [hrightInverse, hexpSource] with time hright hsource
  change expMap (I := I) (M := M) p (variation time) =
    (extChartAt I endpoint).symm (coordinateCurve time)
  rw [← hright]
  exact ((extChartAt I endpoint).left_inv hsource).symm
omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_expMap_inverse_variation_of_hasDerivAt
    (p q : M) (tangent : TangentSpace I p)
    (htangentEndpoint : expMap (I := I) (M := M) p tangent = q)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent))
    (endpointDirection : TangentSpace I q)
    (coordinateCurve : ℝ → E)
    (hcoordinateCurveZero : coordinateCurve 0 = extChartAt I q q)
    (hcoordinateCurveDerivative : HasDerivAt coordinateCurve
      ((trivializationAt E (TangentSpace I) q) ⟨q, endpointDirection⟩).2 0) :
    ∃ (variation : ℝ → TangentSpace I p) (direction : TangentSpace I p),
      variation 0 = tangent ∧
      ((inner ℝ tangent direction + inner ℝ direction tangent < 0) →
        ∀ᶠ time in 𝓝[>] (0 : ℝ),
          inner ℝ (variation time) (variation time) < inner ℝ tangent tangent) ∧
      (∀ test : TangentSpace I p,
        ContinuousAt (fun time => inner ℝ (variation time) test) 0) ∧
      htangentEndpoint ▸
          expMapTangentMap (I := I) (M := M) p tangent direction =
        endpointDirection ∧
      ∀ᶠ time in 𝓝 0,
        expMap (I := I) (M := M) p (variation time) =
          (extChartAt I q).symm (coordinateCurve time) := by
  subst q
  let endpoint := expMap (I := I) (M := M) p tangent
  let coordinateExp : TangentSpace I p → E := fun w =>
    extChartAt I endpoint (expMap (I := I) (M := M) p w)
  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp := (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp tangent
      ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘ fun w => expMap (I := I) (M := M) p w) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
      (fun w => expMap (I := I) (M := M) p w) tangent :=
    ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt).mdifferentiableAt
      (by norm_num)
  have hendpointSource : endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (w : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent w =
        Submission.GeodesicODE.modelToTangent I endpoint endpoint (derivative w) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun u => expMap (I := I) (M := M) p u) tangent w
      hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  have hkernel : derivative.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hderivativeInjective
  have hrange : derivative.range = ⊤ :=
    LinearMap.range_eq_top.mpr hderivativeSurjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative hkernel hrange
  have hhasDerivative : HasFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent := by
    simpa only [derivativeEquiv, ContinuousLinearEquiv.coe_ofBijective] using
      (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt
  have hstrictDerivative : HasStrictFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent :=
    hcoordinateExp.hasStrictFDerivAt' hhasDerivative (by norm_num)
  let endpointDirectionCoordinate : E :=
    ((trivializationAt E (TangentSpace I) endpoint) ⟨endpoint, endpointDirection⟩).2
  let variation : ℝ → TangentSpace I p := fun time =>
    hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
      (coordinateCurve time)
  let direction : TangentSpace I p :=
    derivativeEquiv.symm endpointDirectionCoordinate
  have hcoordinateCurveZero' : coordinateCurve 0 = coordinateExp tangent := by
    exact hcoordinateCurveZero
  have hvariationZero : variation 0 = tangent := by
    dsimp only [variation]
    rw [hcoordinateCurveZero']
    exact hstrictDerivative.localInverse_apply_image
  have hcoordinateCurveDerivative' :
      HasDerivAt coordinateCurve endpointDirectionCoordinate 0 := by
    simpa only [endpointDirectionCoordinate] using hcoordinateCurveDerivative
  have hvariationDerivative := by
    have hlocalInverseDerivative : HasFDerivAt
        (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent)
        (derivativeEquiv.symm : E →L[ℝ] TangentSpace I p) (coordinateCurve 0) := by
      rw [hcoordinateCurveZero']
      exact hstrictDerivative.to_localInverse.hasFDerivAt
    have hlocalInverseDerivative :=
      hlocalInverseDerivative.comp_hasDerivAt
        0 hcoordinateCurveDerivative'
    exact hlocalInverseDerivative
  have hnormDecrease
      (hnegative : inner ℝ tangent direction + inner ℝ direction tangent < 0) :
      ∀ᶠ time in 𝓝[>] (0 : ℝ),
        inner ℝ (variation time) (variation time) < inner ℝ tangent tangent := by
    have hnormDerivative := hvariationDerivative.inner ℝ hvariationDerivative
    have hnegativeRaw :
        inner ℝ
            (((hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent) ∘
              coordinateCurve) 0)
            (derivativeEquiv.symm endpointDirectionCoordinate) +
          inner ℝ (derivativeEquiv.symm endpointDirectionCoordinate)
            (((hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent) ∘
              coordinateCurve) 0) < 0 := by
      have hzeroRaw :
          hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
            (coordinateCurve 0) = tangent := hvariationZero
      rw [Function.comp_apply, hzeroRaw]
      simpa only [direction] using hnegative
    have hdecrease :=
      eventually_lt_zero_of_hasDerivAt_neg hnormDerivative hnegativeRaw
    simpa only [Function.comp_apply, variation, hvariationZero] using hdecrease
  have hpairingContinuous (test : TangentSpace I p) :
      ContinuousAt (fun time => inner ℝ (variation time) test) 0 := by
    have hcontinuous := hvariationDerivative.continuousAt.inner (𝕜 := ℝ)
      (show ContinuousAt (fun _ : ℝ => test) 0 from continuousAt_const)
    simpa only [Function.comp_apply, variation] using hcontinuous
  have hdirectionMap :
      expMapTangentMap (I := I) (M := M) p tangent direction =
        endpointDirection := by
    rw [htangentMap]
    have hderivativeDirection : derivative direction = endpointDirectionCoordinate := by
      change derivativeEquiv (derivativeEquiv.symm endpointDirectionCoordinate) =
        endpointDirectionCoordinate
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hderivativeDirection]
    exact modelToTangent_self_coordinate (I := I) (M := M) endpoint endpointDirection
  have hrightInverse : ∀ᶠ time in 𝓝 0,
      coordinateExp (variation time) = coordinateCurve time := by
    have hright := hstrictDerivative.eventually_right_inverse
    have hcoordinateCurveTendsto : Tendsto coordinateCurve (𝓝 0)
        (𝓝 (coordinateExp tangent)) := by
      rw [← hcoordinateCurveZero']
      exact hcoordinateCurveDerivative'.continuousAt
    exact hcoordinateCurveTendsto.eventually hright
  have hexpSource : ∀ᶠ time in 𝓝 0,
      expMap (I := I) (M := M) p (variation time) ∈
        (extChartAt I endpoint).source := by
    have hexpContinuous : ContinuousAt
        (fun w => expMap (I := I) (M := M) p w) tangent :=
      ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt).continuousAt
    have hexpContinuousAtVariationZero : ContinuousAt
        (fun w => expMap (I := I) (M := M) p w)
          (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
            (coordinateCurve 0)) := by
      rw [show hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
        (coordinateCurve 0) = tangent from hvariationZero]
      exact hexpContinuous
    have hexpVariationContinuous :=
      ContinuousAt.comp (x := (0 : ℝ))
        hexpContinuousAtVariationZero hvariationDerivative.continuousAt
    have hsourceAtZero :
        expMap (I := I) (M := M) p
            (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
              (coordinateCurve 0)) ∈
          (extChartAt I endpoint).source := by
      have hzeroEq :
          hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
            (coordinateCurve 0) = tangent := hvariationZero
      have hexpZero :
          expMap (I := I) (M := M) p
              (hstrictDerivative.localInverse coordinateExp derivativeEquiv tangent
                (coordinateCurve 0)) = endpoint :=
        congrArg (fun w => expMap (I := I) (M := M) p w) hzeroEq
      exact hexpZero ▸ hendpointSource
    have hsourceTimes := hexpVariationContinuous.preimage_mem_nhds
      ((isOpen_extChartAt_source endpoint).mem_nhds hsourceAtZero)
    filter_upwards [hsourceTimes] with time htime
    exact htime
  refine ⟨variation, direction, hvariationZero,
    hnormDecrease, hpairingContinuous, hdirectionMap, ?_⟩
  filter_upwards [hrightInverse, hexpSource] with time hright hsource
  change expMap (I := I) (M := M) p (variation time) =
    (extChartAt I endpoint).symm (coordinateCurve time)
  rw [← hright]
  exact ((extChartAt I endpoint).left_inv hsource).symm

omit [IsRiemannianManifold I M] in
theorem inner_direction_tangent_eq_of_expMapTangentMap_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p q : M) (tangent direction : TangentSpace I p)
    (htangentEndpoint : expMap (I := I) (M := M) p tangent = q)
    (endpointDirection : TangentSpace I q)
    (hdirection : htangentEndpoint ▸
        expMapTangentMap (I := I) (M := M) p tangent direction =
      endpointDirection) :
    inner ℝ direction tangent =
      inner ℝ endpointDirection
        (htangentEndpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) 1) := by
  subst q
  simpa only [hdirection] using
    (inner_expMapTangentMap_curveVelocity
      (I := I) (M := M) cov htor hmet p tangent direction).symm

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalGeodesicOrbit_fixedTime_injective (time : ℝ) :
    Function.Injective
      (fun state : TangentBundle I M =>
        globalGeodesicOrbit (I := I) (M := M) state time) := by
  intro first second heq
  have hback := congrArg
    (fun state : TangentBundle I M =>
      globalGeodesicOrbit (I := I) (M := M) state (-time)) heq
  rw [globalGeodesicOrbit_add, globalGeodesicOrbit_add] at hback
  simpa only [neg_add_cancel, globalGeodesicOrbit_initial] using hback

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem initialVelocity_eq_of_endpoint_and_terminalVelocity_eq
    (p q : M) (first second : TangentSpace I p)
    (hfirstEndpoint : expMap (I := I) (M := M) p first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) p second = q)
    (hvelocity :
      ((hfirstEndpoint ▸ curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) 1) : TangentSpace I q) =
      (hsecondEndpoint ▸ curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) 1)) :
    first = second := by
  let firstInitial : TangentBundle I M := ⟨p, first⟩
  let secondInitial : TangentBundle I M := ⟨p, second⟩
  let firstTerminal :=
    globalGeodesicOrbit (I := I) (M := M) firstInitial 1
  let secondTerminal :=
    globalGeodesicOrbit (I := I) (M := M) secondInitial 1
  have hfirstBase : firstTerminal.1 = q := by
    simpa only [firstTerminal, firstInitial, expMap, geodesic] using
      hfirstEndpoint
  have hsecondBase : secondTerminal.1 = q := by
    simpa only [secondTerminal, secondInitial, expMap, geodesic] using
      hsecondEndpoint
  have hfirstVelocity :
      firstTerminal.2 = curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) 1 := by
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) firstInitial 1
  have hsecondVelocity :
      secondTerminal.2 = curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) 1 := by
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) secondInitial 1
  have hterminal : firstTerminal = secondTerminal := by
    apply Bundle.TotalSpace.ext (hfirstBase.trans hsecondBase.symm)
    have hfirstTransport : hfirstBase ▸ firstTerminal.2 =
        hfirstEndpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) p first) 1 := by
      rw [hfirstVelocity]
      congr
    have hsecondTransport : hsecondBase ▸ secondTerminal.2 =
        hsecondEndpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) p second) 1 := by
      rw [hsecondVelocity]
      congr
    have htransportEq : hfirstBase ▸ firstTerminal.2 =
        hsecondBase ▸ secondTerminal.2 :=
      hfirstTransport.trans (hvelocity.trans hsecondTransport.symm)
    exact (eqRec_heq hfirstBase firstTerminal.2).symm.trans
      ((heq_of_eq htransportEq).trans
        (eqRec_heq hsecondBase secondTerminal.2))
  have hinitial :=
    globalGeodesicOrbit_fixedTime_injective
      (I := I) (M := M) (1 : ℝ) hterminal
  exact eq_of_heq (Bundle.TotalSpace.mk.inj hinitial).2

omit [IsRiemannianManifold I M] in
set_option maxHeartbeats 2000000 in
theorem terminalVelocities_eq_neg_of_expMap_injective_ball
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p q : M) (first second : TangentSpace I p) (radius : ℝ)
    (hradius : 0 < radius)
    (hfirstNorm : ‖first‖ = radius) (hsecondNorm : ‖second‖ = radius)
    (hfirstEndpoint : expMap (I := I) (M := M) p first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) p second = q)
    (hdistinct : first ≠ second)
    (hfirstInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p first))
    (hsecondInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p second))
    (hballInjective : Set.InjOn
      (fun tangent => expMap (I := I) (M := M) p tangent)
      (Metric.ball (0 : TangentSpace I p) radius)) :
    ((hfirstEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) (1 : ℝ))) : TangentSpace I q) =
      -((hsecondEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) (1 : ℝ))) : TangentSpace I q) := by
  let firstTerminal : TangentSpace I q :=
    hfirstEndpoint ▸ curveVelocity (I := I)
      (geodesic (I := I) (M := M) p first) 1
  let secondTerminal : TangentSpace I q :=
    hsecondEndpoint ▸ curveVelocity (I := I)
      (geodesic (I := I) (M := M) p second) 1
  change firstTerminal = -secondTerminal
  by_contra hnotOpposite
  have hcurveVelocityNorm (tangent : TangentSpace I p) :
      ‖curveVelocity (I := I)
        (geodesic (I := I) (M := M) p tangent) 1‖ = ‖tangent‖ := by
    let initial : TangentBundle I M := ⟨p, tangent⟩
    let orbit := globalGeodesicOrbit (I := I) (M := M) initial
    have hvelocity := globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) initial 1
    have hnorm := tangentNorm_conservation (I := I) (M := M) orbit
      ((globalGeodesicOrbit_isMIntegralCurve
        (I := I) (M := M) initial).isMIntegralCurveOn (Ioo (-1 : ℝ) 2))
          0 (by constructor <;> norm_num) 1 (by constructor <;> norm_num)
    have hzeroNorm : ‖(orbit 0).2‖ = ‖tangent‖ := by
      exact congrArg (fun state : TangentBundle I M => ‖state.2‖)
        (globalGeodesicOrbit_initial (I := I) (M := M) initial)
    calc
      ‖curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) 1‖ =
          ‖(globalGeodesicOrbit (I := I) (M := M) initial 1).2‖ := by
            exact congrArg norm hvelocity.symm
      _ = ‖(orbit 0).2‖ := by
        simpa only [orbit] using hnorm.symm
      _ = ‖tangent‖ := hzeroNorm
  have htransportNorm {x y : M} (hxy : x = y) (value : TangentSpace I x) :
      ‖hxy ▸ value‖ = ‖value‖ := by
    subst y
    rfl
  have hfirstTerminalNorm : ‖firstTerminal‖ = radius := by
    calc
      ‖firstTerminal‖ =
          ‖curveVelocity (I := I)
            (geodesic (I := I) (M := M) p first) 1‖ :=
        htransportNorm hfirstEndpoint _
      _ = ‖first‖ := hcurveVelocityNorm first
      _ = radius := hfirstNorm
  have hsecondTerminalNorm : ‖secondTerminal‖ = radius := by
    calc
      ‖secondTerminal‖ =
          ‖curveVelocity (I := I)
            (geodesic (I := I) (M := M) p second) 1‖ :=
        htransportNorm hsecondEndpoint _
      _ = ‖second‖ := hcurveVelocityNorm second
      _ = radius := hsecondNorm
  have hsumNe : firstTerminal + secondTerminal ≠ 0 := by
    intro hsum
    exact hnotOpposite (eq_neg_of_add_eq_zero_left hsum)
  have hsumPositive :
      0 < inner ℝ (firstTerminal + secondTerminal)
        (firstTerminal + secondTerminal) :=
    real_inner_self_pos.mpr hsumNe
  have hselfEq : inner ℝ firstTerminal firstTerminal =
      inner ℝ secondTerminal secondTerminal := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hfirstTerminalNorm, hsecondTerminalNorm]
  have hcrossEq : inner ℝ firstTerminal secondTerminal =
      inner ℝ secondTerminal firstTerminal :=
    real_inner_comm secondTerminal firstTerminal
  rw [inner_add_left, inner_add_right, inner_add_right, hselfEq, hcrossEq]
    at hsumPositive
  let endpointDirection : TangentSpace I q :=
    -(firstTerminal + secondTerminal)
  have hfirstPairingNeg : inner ℝ endpointDirection firstTerminal < 0 := by
    dsimp only [endpointDirection]
    rw [inner_neg_left, inner_add_left]
    nlinarith
  have hsecondPairingNeg : inner ℝ endpointDirection secondTerminal < 0 := by
    dsimp only [endpointDirection]
    rw [inner_neg_left, inner_add_left]
    nlinarith
  obtain ⟨firstVariation, firstDirection, hfirstVariationZero,
      hfirstDecrease, hfirstPairingContinuous, hfirstDirection,
      hfirstEndpointCurve⟩ :=
    exists_expMap_inverse_variation
      (I := I) (M := M) p q first hfirstEndpoint hfirstInjective endpointDirection
  obtain ⟨secondVariation, secondDirection, hsecondVariationZero,
      hsecondDecrease, hsecondPairingContinuous, hsecondDirection,
      hsecondEndpointCurve⟩ :=
    exists_expMap_inverse_variation
      (I := I) (M := M) p q second hsecondEndpoint hsecondInjective endpointDirection
  have hfirstDirectionPairing : inner ℝ firstDirection first =
      inner ℝ endpointDirection firstTerminal := by
    exact inner_direction_tangent_eq_of_expMapTangentMap_eq
      (I := I) (M := M) cov htor hmet p q first firstDirection
        hfirstEndpoint endpointDirection hfirstDirection
  have hsecondDirectionPairing : inner ℝ secondDirection second =
      inner ℝ endpointDirection secondTerminal := by
    exact inner_direction_tangent_eq_of_expMapTangentMap_eq
      (I := I) (M := M) cov htor hmet p q second secondDirection
        hsecondEndpoint endpointDirection hsecondDirection
  have hfirstDerivativeNeg :
      inner ℝ first firstDirection + inner ℝ firstDirection first < 0 := by
    rw [show inner ℝ first firstDirection = inner ℝ firstDirection first by
      exact real_inner_comm firstDirection first, hfirstDirectionPairing]
    linarith
  have hsecondDerivativeNeg :
      inner ℝ second secondDirection + inner ℝ secondDirection second < 0 := by
    rw [show inner ℝ second secondDirection = inner ℝ secondDirection second by
      exact real_inner_comm secondDirection second, hsecondDirectionPairing]
    linarith
  have hfirstShort := hfirstDecrease hfirstDerivativeNeg
  have hsecondShort := hsecondDecrease hsecondDerivativeNeg
  let separationVector : TangentSpace I p := first - second
  have hseparationVectorNe : separationVector ≠ 0 := by
    exact sub_ne_zero.mpr hdistinct
  have hseparationContinuous : ContinuousAt
      (fun time => inner ℝ (firstVariation time - secondVariation time)
        separationVector) 0 := by
    rw [show (fun time => inner ℝ (firstVariation time - secondVariation time)
          separationVector) =
        (fun time => inner ℝ (firstVariation time) separationVector) -
          (fun time => inner ℝ (secondVariation time) separationVector) by
      funext time
      exact inner_sub_left _ _ _]
    exact (hfirstPairingContinuous separationVector).sub
      (hsecondPairingContinuous separationVector)
  have hseparationZero :
      0 < inner ℝ (firstVariation 0 - secondVariation 0) separationVector := by
    rw [hfirstVariationZero, hsecondVariationZero]
    exact real_inner_self_pos.mpr hseparationVectorNe
  have hseparationTimes : ∀ᶠ time in 𝓝 0,
      0 < inner ℝ (firstVariation time - secondVariation time)
        separationVector :=
    hseparationContinuous.preimage_mem_nhds
      (Ioi_mem_nhds hseparationZero)
  have hvariationsDistinct : ∀ᶠ time in 𝓝 0,
      firstVariation time ≠ secondVariation time := by
    filter_upwards [hseparationTimes] with time hseparation
    intro hequal
    rw [hequal, sub_self, inner_zero_left] at hseparation
    linarith
  have hfirstEndpointCurveRight : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      expMap (I := I) (M := M) p (firstVariation time) =
        (extChartAt I q).symm
          (extChartAt I q q + time •
            ((trivializationAt E (TangentSpace I) q) ⟨q, endpointDirection⟩).2) :=
    hfirstEndpointCurve.filter_mono inf_le_left
  have hsecondEndpointCurveRight : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      expMap (I := I) (M := M) p (secondVariation time) =
        (extChartAt I q).symm
          (extChartAt I q q + time •
            ((trivializationAt E (TangentSpace I) q) ⟨q, endpointDirection⟩).2) :=
    hsecondEndpointCurve.filter_mono inf_le_left
  have hvariationsDistinctRight : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      firstVariation time ≠ secondVariation time :=
    hvariationsDistinct.filter_mono inf_le_left
  have himpossible : ∀ᶠ _time in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hfirstShort, hsecondShort, hfirstEndpointCurveRight,
      hsecondEndpointCurveRight, hvariationsDistinctRight] with time
      hfirstShortTime hsecondShortTime hfirstEndpointTime hsecondEndpointTime
      hvariationNe
    have hfirstNormLt : ‖firstVariation time‖ < radius := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hfirstNorm]
        at hfirstShortTime
      exact (sq_lt_sq₀ (norm_nonneg _) hradius.le).mp hfirstShortTime
    have hsecondNormLt : ‖secondVariation time‖ < radius := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsecondNorm]
        at hsecondShortTime
      exact (sq_lt_sq₀ (norm_nonneg _) hradius.le).mp hsecondShortTime
    have hfirstBall : firstVariation time ∈
        Metric.ball (0 : TangentSpace I p) radius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hfirstNormLt
    have hsecondBall : secondVariation time ∈
        Metric.ball (0 : TangentSpace I p) radius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hsecondNormLt
    apply hvariationNe
    apply hballInjective hfirstBall hsecondBall
    exact hfirstEndpointTime.trans hsecondEndpointTime.symm
  obtain ⟨_, hfalse⟩ := himpossible.exists
  exact hfalse

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem isClosed_isMinimizingExpMapVector (p : M) :
    IsClosed {tangent : TangentSpace I p |
      IsMinimizingExpMapVector (I := I) (M := M) p tangent} := by
  exact isClosed_eq continuous_norm
    (continuous_const.dist
      (expMapFiber_contMDiff_two (I := I) (M := M) p).continuous)

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_nhds_minimizingExpMapVector_subset_source
    (p : M) (tangent : TangentSpace I p)
    {source : Set (TangentSpace I p)} (hsource : source ∈ 𝓝 tangent)
    (hunique : ∀ other : TangentSpace I p,
      IsMinimizingExpMapVector (I := I) (M := M) p other →
      expMap (I := I) (M := M) p other =
        expMap (I := I) (M := M) p tangent →
      other = tangent) :
    ∃ target ∈ 𝓝 (expMap (I := I) (M := M) p tangent),
      ∀ other : TangentSpace I p,
        IsMinimizingExpMapVector (I := I) (M := M) p other →
        ‖other‖ ≤ ‖tangent‖ + 1 →
        expMap (I := I) (M := M) p other ∈ target →
        other ∈ source := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  have hsourceOpen : ∃ openSource ⊆ source, IsOpen openSource ∧ tangent ∈ openSource :=
    mem_nhds_iff.mp hsource
  obtain ⟨openSource, hopenSubset, hopen, htangentOpen⟩ := hsourceOpen
  let compactExcluded : Set (TangentSpace I p) :=
    Metric.closedBall 0 (‖tangent‖ + 1) ∩
      {other | IsMinimizingExpMapVector (I := I) (M := M) p other} ∩ openSourceᶜ
  have hcompactExcluded : IsCompact compactExcluded := by
    exact ((isCompact_closedBall (0 : TangentSpace I p) (‖tangent‖ + 1)).inter_right
      (isClosed_isMinimizingExpMapVector (I := I) (M := M) p)).inter_right
        hopen.isClosed_compl
  let endpoint := expMap (I := I) (M := M) p tangent
  let excludedEndpoints : Set M :=
    (fun other => expMap (I := I) (M := M) p other) '' compactExcluded
  have hclosedEndpoints : IsClosed excludedEndpoints := by
    exact (hcompactExcluded.image
      (expMapFiber_contMDiff_two (I := I) (M := M) p).continuous).isClosed
  have hendpointExcluded : endpoint ∉ excludedEndpoints := by
    rintro ⟨other, hother, hotherEndpoint⟩
    have hotherEq : other = tangent :=
      hunique other hother.1.2 hotherEndpoint
    subst other
    exact hother.2 htangentOpen
  refine ⟨excludedEndpointsᶜ, hclosedEndpoints.compl_mem_nhds hendpointExcluded, ?_⟩
  intro other hotherMin hotherNorm hotherEndpoint
  apply hopenSubset
  by_contra hotherOpen
  apply hotherEndpoint
  refine ⟨other, ?_, rfl⟩
  refine ⟨⟨?_, hotherMin⟩, hotherOpen⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hotherNorm

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem geodesic_contMDiff_two (p : M) (velocity : TangentSpace I p) :
    ContMDiff 𝓘(ℝ, ℝ) I 2
      (geodesic (I := I) (M := M) p velocity) := by
  intro time
  rw [contMDiffAt_iff_target]
  refine ⟨(geodesic_continuous (I := I) (M := M) p velocity).continuousAt, ?_⟩
  change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2
    (curveCoordinate (I := I)
      (geodesic (I := I) (M := M) p velocity time)
      (geodesic (I := I) (M := M) p velocity)) time
  exact (geodesic_curveCoordinate_contDiffAt_two
    (I := I) (M := M) p velocity time).contMDiffAt

omit [CompleteSpace E] [IsRiemannianManifold I M] in
set_option backward.isDefEq.respectTransparency false in
theorem geodesic_mfderiv_one_eq_orbit_snd
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I
        (geodesic (I := I) (M := M) p velocity) time 1 =
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, velocity⟩ : TangentBundle I M) time).2 := by
  let curve := geodesic (I := I) (M := M) p velocity
  let orbit := globalGeodesicOrbit (I := I) (M := M)
    (⟨p, velocity⟩ : TangentBundle I M)
  have hcurveDifferentiable : MDifferentiableAt 𝓘(ℝ, ℝ) I curve time :=
    ((geodesic_contMDiff_two (I := I) (M := M) p velocity) time).mdifferentiableAt
      (by norm_num)
  have hderivative := mfderiv_eq_modelToTangent_fderiv_chart
    (I := I) (curve time) curve time 1 hcurveDifferentiable
      (mem_extChartAt_source (curve time))
  calc
    mfderiv 𝓘(ℝ, ℝ) I curve time 1 =
        Submission.GeodesicODE.modelToTangent I (curve time) (curve time)
          (fderiv ℝ (fun current => extChartAt I (curve time) (curve current)) time 1) :=
      hderivative
    _ = curveVelocityAt (I := I) curve time := by
      unfold curveVelocityAt
      rw [fderiv_apply_one_eq_deriv]
    _ = (orbit time).2 := by
      exact (globalGeodesicOrbit_snd_eq_curveVelocityAt
        (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M) time).symm

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalGeodesicOrbit_snd_norm
    (initial : TangentBundle I M) (time : ℝ) :
    ‖(globalGeodesicOrbit (I := I) (M := M) initial time).2‖ = ‖initial.2‖ := by
  let orbit := globalGeodesicOrbit (I := I) (M := M) initial
  let lower := min 0 time - 1
  let upper := max 0 time + 1
  have hzero : (0 : ℝ) ∈ Ioo lower upper := by
    dsimp only [lower, upper]
    constructor
    · linarith [min_le_left (0 : ℝ) time]
    · linarith [le_max_left (0 : ℝ) time]
  have htime : time ∈ Ioo lower upper := by
    dsimp only [lower, upper]
    constructor
    · linarith [min_le_right (0 : ℝ) time]
    · linarith [le_max_right (0 : ℝ) time]
  have hnorm := tangentNorm_conservation (I := I) (M := M) orbit
    ((globalGeodesicOrbit_isMIntegralCurve
      (I := I) (M := M) initial).isMIntegralCurveOn (Ioo lower upper))
        0 hzero time htime
  have hzeroNorm : ‖(orbit 0).2‖ = ‖initial.2‖ := by
    exact congrArg (fun state : TangentBundle I M => ‖state.2‖)
      (globalGeodesicOrbit_initial (I := I) (M := M) initial)
  exact hnorm.symm.trans hzeroNorm

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem geodesic_mfderiv_one_norm
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) I
      (geodesic (I := I) (M := M) p velocity) time 1‖ = ‖velocity‖ := by
  rw [geodesic_mfderiv_one_eq_orbit_snd
    (I := I) (M := M) p velocity time]
  exact globalGeodesicOrbit_snd_norm
    (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M) time

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem geodesic_pathELength_zero_eq
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    (time : ℝ) :
    Manifold.pathELength I (geodesic (I := I) (M := M) p velocity) 0 time =
      ENNReal.ofReal time := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    (∫⁻ current in Icc (0 : ℝ) time,
        ‖mfderiv 𝓘(ℝ, ℝ) I
          (geodesic (I := I) (M := M) p velocity) current 1‖ₑ) =
        (∫⁻ _current in Icc (0 : ℝ) time, (1 : ENNReal)) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro current _
      change ‖mfderiv 𝓘(ℝ, ℝ) I
        (geodesic (I := I) (M := M) p velocity) current 1‖ₑ = (1 : ENNReal)
      rw [← ofReal_norm,
        geodesic_mfderiv_one_norm (I := I) (M := M) p velocity current,
        hvelocity]
      norm_num
    _ = ENNReal.ofReal time := by
      simp

omit [CompleteSpace E] in
theorem dist_geodesic_le_time
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {time : ℝ} (htime : 0 ≤ time) :
    dist p (geodesic (I := I) (M := M) p velocity time) ≤ time := by
  have hlength := Manifold.riemannianEDist_le_pathELength
    (I := I) (x := p)
    (y := geodesic (I := I) (M := M) p velocity time)
    ((geodesic_contMDiff_two (I := I) (M := M) p velocity).of_le
      (by norm_num)).contMDiffOn
    (by simp only [geodesic, globalGeodesicOrbit_initial]) rfl htime
  rw [← IsRiemannianManifold.out, edist_dist,
    geodesic_pathELength_zero_eq (I := I) (M := M) p velocity hvelocity time] at hlength
  exact (ENNReal.ofReal_le_ofReal_iff htime).mp hlength

omit [CompleteSpace E] in
theorem dist_geodesic_le_time_sub
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {first last : ℝ} (hfirstLast : first ≤ last) :
    dist (geodesic (I := I) (M := M) p velocity first)
      (geodesic (I := I) (M := M) p velocity last) ≤ last - first := by
  let initial : TangentBundle I M := ⟨p, velocity⟩
  let state := globalGeodesicOrbit (I := I) (M := M) initial first
  have hstateNorm : ‖state.2‖ = 1 := by
    exact (globalGeodesicOrbit_snd_norm
      (I := I) (M := M) initial first).trans hvelocity
  have hbound := dist_geodesic_le_time
    (I := I) (M := M) state.1 state.2 hstateNorm (sub_nonneg.mpr hfirstLast)
  have hshift : geodesic (I := I) (M := M) state.1 state.2 (last - first) =
      geodesic (I := I) (M := M) p velocity last := by
    change (globalGeodesicOrbit (I := I) (M := M) state (last - first)).1 =
      (globalGeodesicOrbit (I := I) (M := M) initial last).1
    rw [globalGeodesicOrbit_add]
    congr 2
    ring
  change dist state.1
    (geodesic (I := I) (M := M) state.1 state.2 (last - first)) ≤ last - first at hbound
  rw [hshift] at hbound
  exact hbound

omit [CompleteSpace E] in
theorem radialMinimizesTo_of_endpointDistance
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {time : ℝ} (htime : 0 ≤ time)
    (hendpoint : dist p (geodesic (I := I) (M := M) p velocity time) = time) :
    RadialMinimizesTo (I := I) (M := M) p velocity time := by
  refine ⟨htime, ?_⟩
  intro current hcurrent
  apply le_antisymm
  · exact dist_geodesic_le_time
      (I := I) (M := M) p velocity hvelocity hcurrent.1
  · have htriangle := dist_triangle p
      (geodesic (I := I) (M := M) p velocity current)
      (geodesic (I := I) (M := M) p velocity time)
    have htail := dist_geodesic_le_time_sub
      (I := I) (M := M) p velocity hvelocity hcurrent.2
    rw [hendpoint] at htriangle
    linarith

omit [IsRiemannianManifold I M] in
theorem isScaledRadiallyConjugate_of_not_expMapTangentMap_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p) (time : ℝ)
    (hsingular : ¬ Function.Injective
      (expMapTangentMap (I := I) (M := M) p (time • velocity))) :
    IsScaledRadiallyConjugate
      (I := I) (M := M) cov htor p velocity time := by
  let curve := geodesic (I := I) (M := M) p (time • velocity)
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve :=
    ⟨p, time • velocity, rfl⟩
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p (time • velocity)
  have hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p (time • velocity)
  unfold IsScaledRadiallyConjugate
  by_contra hnotConjugate
  apply hsingular
  apply (expMapTangentMap_injective_iff
    (I := I) (M := M) cov htor hmet p (time • velocity)).2
  exact (not_isConjugateTime_iff_isZeroInitialJacobiEndpointInjective
    (I := I) (M := M) cov htor hmet curve 0 1 hgeodesic hcurve hposition).1
      hnotConjugate

omit [IsRiemannianManifold I M] in
theorem isRadiallyConjugate_of_not_expMapTangentMap_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p) {time : ℝ} (htime : 0 < time)
    (hsingular : ¬ Function.Injective
      (expMapTangentMap (I := I) (M := M) p (time • velocity))) :
    IsRadiallyConjugate (I := I) (M := M) cov htor p velocity time := by
  obtain ⟨first, second, hmaps, hne⟩ :=
    Function.not_injective_iff.mp hsingular
  let kernel := first - second
  have hkernelNe : kernel ≠ 0 := sub_ne_zero.mpr hne
  have hkernelMap :
      expMapTangentMap (I := I) (M := M) p (time • velocity) kernel = 0 := by
    dsimp only [kernel]
    rw [map_sub, hmaps, sub_self]
  let initialDerivative := time⁻¹ • kernel
  have hinitialDerivativeNe : initialDerivative ≠ 0 := by
    exact smul_ne_zero (inv_ne_zero htime.ne') hkernelNe
  have hscaleInitial : time • initialDerivative = kernel := by
    dsimp only [initialDerivative]
    rw [smul_smul, mul_inv_cancel₀ htime.ne', one_smul]
  let curve := geodesic (I := I) (M := M) p velocity
  let field := geodesicVelocityVariation
    (I := I) (M := M) p velocity initialDerivative
  have hfieldJacobi : IsJacobiField
      (I := I) (M := M) cov htor curve field :=
    geodesicVelocityVariation_isJacobiField
      (I := I) (M := M) cov htor hmet p velocity initialDerivative
  have hfieldSource : field 0 = 0 := by
    exact geodesicVelocityVariation_zero
      (I := I) (M := M) p velocity initialDerivative
  have hfieldTarget : field time = 0 := by
    dsimp only [field, geodesicVelocityVariation]
    rw [geodesicTimeTangentMap_eq_expMapTangentMap_smul,
      hscaleInitial, hkernelMap]
    rfl
  have hfieldNonzero : field ≠ 0 := by
    intro hfield
    apply hinitialDerivativeNe
    rw [← geodesicVelocityVariation_covariantDerivative_zero
      (I := I) (M := M) cov htor hmet p velocity initialDerivative]
    change covariantDerivativeAlong (I := I) (M := M) curve field 0 = 0
    rw [hfield]
    exact covariantDerivativeAlong_zero
      (I := I) (M := M) curve 0
        (geodesic_continuous (I := I) (M := M) p velocity).continuousAt
  exact ⟨field, hfieldJacobi, hfieldSource, hfieldTarget, hfieldNonzero⟩

omit [CompleteSpace E] [IsRiemannianManifold I M] in
@[simp] theorem radialMinimizesTo_zero
    (p : M) (velocity : TangentSpace I p) :
    RadialMinimizesTo (I := I) (M := M) p velocity 0 := by
  refine ⟨le_rfl, ?_⟩
  intro current hcurrent
  have hcurrentZero : current = 0 := le_antisymm hcurrent.2 hcurrent.1
  subst current
  simp only [geodesic, globalGeodesicOrbit_initial, dist_self]

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem cutTimeSet_nonempty (p : M) (velocity : TangentSpace I p) :
    (cutTimeSet (I := I) (M := M) p velocity).Nonempty :=
  ⟨0, radialMinimizesTo_zero (I := I) (M := M) p velocity⟩

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem RadialMinimizesTo.mono
    {p : M} {velocity : TangentSpace I p} {first last : ℝ}
    (hlast : RadialMinimizesTo (I := I) (M := M) p velocity last)
    (hfirst : 0 ≤ first) (hfirstLast : first ≤ last) :
    RadialMinimizesTo (I := I) (M := M) p velocity first := by
  refine ⟨hfirst, fun current hcurrent => hlast.2 current ?_⟩
  exact ⟨hcurrent.1, hcurrent.2.trans hfirstLast⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] in
theorem exists_pos_radialMinimizesTo
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    ∃ time > 0, RadialMinimizesTo (I := I) (M := M) p velocity time := by
  obtain ⟨package⟩ :=
    Submission.NormalNeighborhood.exp_local_equiv_two I M p
  let normalPackage := package.normalPackage
  let coordinatePackage := normalPackage.coordinatePackage
  let lower := coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨innerRadius, hinnerRadius, hinnerSubset, hsegments⟩ :=
    Submission.NormalNeighborhood.stronglyConvex_ball coordinatePackage
  let targetSet : Set M := (extChartAt I p).source ∩
    extChartAt I p ⁻¹' ball lower.center innerRadius
  have htargetOpen : IsOpen targetSet := by
    simpa only [targetSet, extChartAt_source] using
      (isOpen_extChartAt_preimage p (isOpen_ball : IsOpen
        (ball lower.center innerRadius)))
  have hpTarget : p ∈ targetSet := by
    refine ⟨mem_extChartAt_source p, ?_⟩
    rw [mem_preimage, mem_ball, lower.center_eq, dist_self]
    exact hinnerRadius
  let localMap := localExpMap (I := I) (M := M) package
  let sourceSet : Set (TangentSpace I p) :=
    localMap.source ∩ localMap ⁻¹' targetSet
  have hsourceOpen : IsOpen sourceSet := by
    exact localMap.continuousOn.isOpen_inter_preimage
      localMap.open_source htargetOpen
  have hzeroSource : (0 : TangentSpace I p) ∈ sourceSet := by
    have hzero := zero_mem_localExpMap_source
      (I := I) (M := M) package
    refine ⟨hzero, ?_⟩
    change localMap 0 ∈ targetSet
    rw [show localMap 0 = expMap (I := I) (M := M) p 0 from
      localExpMap_eq_expMap (I := I) (M := M) package hzero, expMap_zero]
    exact hpTarget
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp
    (hsourceOpen.mem_nhds hzeroSource)
  let time := radius / 2
  refine ⟨time, half_pos hradius, ?_⟩
  refine ⟨(half_pos hradius).le, ?_⟩
  intro current hcurrent
  let tangent := current • velocity
  have htangentNorm : ‖tangent‖ = current := by
    dsimp only [tangent]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcurrent.1, hvelocity, mul_one]
  have htangentBall : tangent ∈ ball (0 : TangentSpace I p) radius := by
    rw [mem_ball, dist_zero_right, htangentNorm]
    dsimp only [time] at hcurrent
    nlinarith [hcurrent.2, hradius]
  have htangentSourceSet := hball htangentBall
  change tangent ∈ localMap.source ∩ localMap ⁻¹' targetSet at htangentSourceSet
  have htangentSource : tangent ∈ localMap.source := htangentSourceSet.1
  have hlocalEq : localMap tangent = expMap (I := I) (M := M) p tangent :=
    localExpMap_eq_expMap (I := I) (M := M) package htangentSource
  let endpoint := expMap (I := I) (M := M) p tangent
  have hendpointTarget : endpoint ∈ targetSet := by
    have htarget := htangentSourceSet.2
    change localMap tangent ∈ targetSet at htarget
    rwa [hlocalEq] at htarget
  have hendpointSource : endpoint ∈ (extChartAt I p).source := hendpointTarget.1
  have hendpointInner : extChartAt I p endpoint ∈ ball lower.center innerRadius :=
    hendpointTarget.2
  have hcenterInner : lower.center ∈ ball lower.center innerRadius :=
    mem_ball_self hinnerRadius
  have hsegment := hsegments lower.center hcenterInner
    (extChartAt I p endpoint) hendpointInner
  have hdistance := hsegment.2.2.2.2.2 0
    (show (0 : ℝ) ∈ Icc 0 lower.time by
      exact ⟨le_rfl, lower.time_pos.le⟩)
    lower.time
    (show lower.time ∈ Icc 0 lower.time by
      exact ⟨lower.time_pos.le, le_rfl⟩)
  rw [hsegment.2.1, hsegment.2.2.1, lower.center_eq,
    extChartAt_to_inv, (extChartAt I p).left_inv hendpointSource,
    ← IsRiemannianManifold.out, edist_dist] at hdistance
  have hrealDistance := (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp hdistance
  rw [sub_zero, abs_of_pos lower.time_pos] at hrealDistance
  have hendpointNeighborhood : endpoint ∈ package.normalPackage.neighborhood := by
    refine ⟨?_, hinnerSubset hendpointInner⟩
    simpa only [extChartAt_source] using hendpointSource
  let coordinateVelocity :=
    (localExpC2TangentEquiv (I := I) (M := M) package).symm tangent
  have hcoordinateSource : coordinateVelocity ∈
      localExpC2Source (I := I) (M := M) package := by
    have hsource := htangentSource
    dsimp only [localMap] at hsource
    unfold localExpMap at hsource
    rw [OpenPartialHomeomorph.trans_source] at hsource
    have hcoordinateSource := hsource.2
    change coordinateVelocity ∈
      (localExpC2Slice (I := I) (M := M) package).source at hcoordinateSource
    change coordinateVelocity ∈ package.sliceEquiv.source ∩
      localExpC2Source (I := I) (M := M) package at hcoordinateSource
    exact hcoordinateSource.2
  have hsliceEndpoint : package.sliceEquiv coordinateVelocity = endpoint := by
    have hmapCoordinate : localMap tangent = package.sliceEquiv coordinateVelocity := by
      change package.sliceEquiv
        ((localExpC2TangentEquiv (I := I) (M := M) package).symm tangent) =
          package.sliceEquiv coordinateVelocity
      rfl
    calc
      package.sliceEquiv coordinateVelocity = localMap tangent := hmapCoordinate.symm
      _ = expMap (I := I) (M := M) p tangent := hlocalEq
      _ = endpoint := rfl
  have htangentRadial : tangent =
      normalExpInput (I := I) (M := M) package.normalPackage
        (Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
          package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)
        ⟨endpoint, hendpointNeighborhood⟩ := by
    have hradial := localExpC2TangentEquiv_eq_normalExpInput
      (I := I) (M := M) package hcoordinateSource
    rw [ContinuousLinearEquiv.apply_symm_apply] at hradial
    let sourceEndpoint : package.normalPackage.neighborhood :=
      ⟨package.sliceEquiv coordinateVelocity, hcoordinateSource.2⟩
    let targetEndpoint : package.normalPackage.neighborhood :=
      ⟨endpoint, hendpointNeighborhood⟩
    have hendpoints : sourceEndpoint = targetEndpoint := by
      exact Subtype.ext hsliceEndpoint
    change tangent = normalExpInput (I := I) (M := M) package.normalPackage
      (Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
        package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)
      sourceEndpoint at hradial
    rw [hendpoints] at hradial
    exact hradial
  have hradialNorm := normalExpInput_norm_eq_coordinateDistance
    (I := I) (M := M) package.normalPackage
      (Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
        package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)
      hendpointNeighborhood
  have hdistanceEqNorm : dist p endpoint = ‖tangent‖ := by
    calc
      dist p endpoint = lower.time * Real.sqrt
          (Submission.NormalNeighborhood.coordinateEnergy I M p
            (lower.initialState (extChartAt I p p) (extChartAt I p endpoint))) :=
        hrealDistance
      _ = ‖normalExpInput (I := I) (M := M) package.normalPackage
          (Submission.NormalNeighborhood.center_mem_totallyNormalNeighborhood
            package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage)
          ⟨endpoint, hendpointNeighborhood⟩‖ := hradialNorm.symm
      _ = ‖tangent‖ := congrArg norm htangentRadial.symm
  rw [show geodesic (I := I) (M := M) p velocity current = endpoint by
    dsimp only [endpoint, tangent]
    exact (expMap_smul (I := I) (M := M) p velocity current).symm]
  exact hdistanceEqNorm.trans htangentNorm

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem cutTimeSet_bddAbove
    (p : M) (velocity : TangentSpace I p) :
    BddAbove (cutTimeSet (I := I) (M := M) p velocity) := by
  have hunivBounded : Bornology.IsBounded (Set.univ : Set M) :=
    isCompact_univ.isBounded
  obtain ⟨bound, hbound⟩ := Metric.isBounded_iff.mp hunivBounded
  refine ⟨bound, ?_⟩
  intro time htime
  rw [← htime.2 time ⟨htime.1, le_rfl⟩]
  exact hbound (Set.mem_univ p)
    (Set.mem_univ (geodesic (I := I) (M := M) p velocity time))

omit [CompleteSpace E] in
theorem cutTime_pos
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    0 < cutTime (I := I) (M := M) p velocity := by
  obtain ⟨time, htime, hminimizes⟩ :=
    exists_pos_radialMinimizesTo (I := I) (M := M) p velocity hvelocity
  unfold cutTime
  exact lt_csSup_of_lt
    (cutTimeSet_bddAbove (I := I) (M := M) p velocity) hminimizes htime

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem radialMinimizesTo_of_lt_cutTime
    (p : M) (velocity : TangentSpace I p) {time : ℝ}
    (htime : 0 ≤ time) (hlt : time < cutTime (I := I) (M := M) p velocity) :
    RadialMinimizesTo (I := I) (M := M) p velocity time := by
  have hexists := (lt_csSup_iff
    (cutTimeSet_bddAbove (I := I) (M := M) p velocity)
    (cutTimeSet_nonempty (I := I) (M := M) p velocity)).mp hlt
  obtain ⟨last, hlast, htimeLast⟩ := hexists
  exact hlast.mono htime htimeLast.le

omit [CompleteSpace E] in
theorem radialMinimizesTo_cutTime
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    RadialMinimizesTo (I := I) (M := M) p velocity
      (cutTime (I := I) (M := M) p velocity) := by
  let last := cutTime (I := I) (M := M) p velocity
  have hlastPos : 0 < last := cutTime_pos (I := I) (M := M) p velocity hvelocity
  let sequence : ℕ → ℝ := fun index => last - 1 / ((index : ℝ) + 1)
  have honeDiv : Tendsto (fun index : ℕ => (1 : ℝ) / ((index : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsequence : Tendsto sequence atTop (𝓝 last) := by
    simpa only [sequence, sub_zero] using tendsto_const_nhds.sub honeDiv
  have hsequencePos : ∀ᶠ index in atTop, 0 < sequence index :=
    (tendsto_order.mp hsequence).1 0 hlastPos
  let distanceAlong : ℝ → ℝ := fun time =>
    dist p (geodesic (I := I) (M := M) p velocity time)
  have hdistanceContinuous : Continuous distanceAlong :=
    continuous_const.dist (geodesic_continuous (I := I) (M := M) p velocity)
  have heq : (fun index => distanceAlong (sequence index)) =ᶠ[atTop] sequence := by
    filter_upwards [hsequencePos] with index hindex
    have hlt : sequence index < last := by
      dsimp only [sequence]
      exact sub_lt_self _ (one_div_pos.mpr (by positivity))
    have hminimizes := radialMinimizesTo_of_lt_cutTime
      (I := I) (M := M) p velocity hindex.le hlt
    exact hminimizes.2 (sequence index) ⟨hindex.le, le_rfl⟩
  have hdistanceLimit : Tendsto (fun index => distanceAlong (sequence index))
      atTop (𝓝 (distanceAlong last)) :=
    hdistanceContinuous.continuousAt.tendsto.comp hsequence
  have hdistanceLimit' : Tendsto (fun index => distanceAlong (sequence index))
      atTop (𝓝 last) := hsequence.congr' heq.symm
  have hlastDistance : distanceAlong last = last :=
    tendsto_nhds_unique hdistanceLimit hdistanceLimit'
  refine ⟨hlastPos.le, ?_⟩
  intro current hcurrent
  rcases hcurrent.2.eq_or_lt with rfl | hcurrentLast
  · exact hlastDistance
  · exact (radialMinimizesTo_of_lt_cutTime
      (I := I) (M := M) p velocity hcurrent.1 hcurrentLast).2 current
        ⟨hcurrent.1, le_rfl⟩

omit [CompleteSpace E] in
theorem radialMinimizesTo_iff_le_cutTime
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {time : ℝ} (htime : 0 ≤ time) :
    RadialMinimizesTo (I := I) (M := M) p velocity time ↔
      time ≤ cutTime (I := I) (M := M) p velocity := by
  constructor
  · intro hminimizes
    exact le_csSup (cutTimeSet_bddAbove (I := I) (M := M) p velocity) hminimizes
  · intro hle
    exact (radialMinimizesTo_cutTime
      (I := I) (M := M) p velocity hvelocity).mono htime hle

omit [CompleteSpace E] in
theorem dist_geodesic_eq_time_sub_of_radialMinimizesTo
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {last first second : ℝ}
    (hminimizes : RadialMinimizesTo (I := I) (M := M) p velocity last)
    (hfirst : 0 ≤ first) (hfirstSecond : first ≤ second)
    (hsecondLast : second ≤ last) :
    dist (geodesic (I := I) (M := M) p velocity first)
      (geodesic (I := I) (M := M) p velocity second) = second - first := by
  apply le_antisymm
  · exact dist_geodesic_le_time_sub
      (I := I) (M := M) p velocity hvelocity hfirstSecond
  · have htriangle := dist_triangle p
      (geodesic (I := I) (M := M) p velocity first)
      (geodesic (I := I) (M := M) p velocity second)
    rw [hminimizes.2 first ⟨hfirst, hfirstSecond.trans hsecondLast⟩,
      hminimizes.2 second ⟨hfirst.trans hfirstSecond, hsecondLast⟩] at htriangle
    linarith

omit [CompleteSpace E] in
theorem isMetricSegment_geodesic_subsegment_of_radialMinimizesTo
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {last first second : ℝ}
    (hminimizes : RadialMinimizesTo (I := I) (M := M) p velocity last)
    (hfirst : 0 ≤ first) (hfirstSecond : first < second)
    (hsecondLast : second ≤ last) :
    IsMetricSegment
      (geodesic (I := I) (M := M) p velocity first)
      (geodesic (I := I) (M := M) p velocity second)
      (fun parameter => geodesic (I := I) (M := M) p velocity
        (first + (second - first) * parameter)) := by
  let curve := fun parameter => geodesic (I := I) (M := M) p velocity
    (first + (second - first) * parameter)
  have hdistance : dist
      (geodesic (I := I) (M := M) p velocity first)
      (geodesic (I := I) (M := M) p velocity second) = second - first :=
    dist_geodesic_eq_time_sub_of_radialMinimizesTo
      (I := I) (M := M) p velocity hvelocity hminimizes hfirst
        hfirstSecond.le hsecondLast
  refine ⟨?_, ?_, ?_⟩
  · simp only [mul_zero, add_zero]
  · simp only [mul_one]
    congr 1
    ring
  · intro source hsource target htarget
    wlog hsourceTarget : source ≤ target generalizing source target
    · rw [dist_comm, abs_sub_comm]
      exact this target htarget source hsource (le_of_not_ge hsourceTarget)
    have hscalePos : 0 < second - first := sub_pos.mpr hfirstSecond
    have hsourceTime : 0 ≤ first + (second - first) * source := by
      nlinarith [mul_nonneg hscalePos.le hsource.1]
    have htimeOrder :
        first + (second - first) * source ≤
          first + (second - first) * target := by
      gcongr
    have htargetLast : first + (second - first) * target ≤ last := by
      calc
        first + (second - first) * target ≤ first + (second - first) * 1 := by
          simpa only [add_comm] using
            add_le_add_left (mul_le_mul_of_nonneg_left htarget.2 hscalePos.le) first
        _ = second := by ring
        _ ≤ last := hsecondLast
    rw [dist_geodesic_eq_time_sub_of_radialMinimizesTo
      (I := I) (M := M) p velocity hvelocity hminimizes hsourceTime
        htimeOrder htargetLast,
      hdistance, abs_of_nonneg (sub_nonneg.mpr hsourceTarget)]
    ring


omit [CompleteSpace E] in
theorem minimizingExpMapVector_eq_scaled_of_lt_cutTime
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {time : ℝ} (htimePos : 0 < time)
    (htimeCut : time < cutTime (I := I) (M := M) p velocity)
    (other : TangentSpace I p)
    (hotherMinimizing : IsMinimizingExpMapVector (I := I) (M := M) p other)
    (hotherEndpoint : expMap (I := I) (M := M) p other =
      expMap (I := I) (M := M) p (time • velocity)) :
    other = time • velocity := by
  let cut := cutTime (I := I) (M := M) p velocity
  let q := expMap (I := I) (M := M) p (time • velocity)
  have hradialTime := radialMinimizesTo_of_lt_cutTime
    (I := I) (M := M) p velocity htimePos.le htimeCut
  have hqDistance : dist p q = time := by
    dsimp only [q]
    rw [expMap_smul]
    exact hradialTime.2 time ⟨htimePos.le, le_rfl⟩
  have hotherNorm : ‖other‖ = time := by
    unfold IsMinimizingExpMapVector at hotherMinimizing
    calc
      ‖other‖ = dist p (expMap (I := I) (M := M) p other) := hotherMinimizing
      _ = dist p q := by rw [hotherEndpoint]
      _ = time := hqDistance
  let otherVelocity : TangentSpace I p := time⁻¹ • other
  have hotherVelocityNorm : ‖otherVelocity‖ = 1 := by
    dsimp only [otherVelocity]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htimePos), hotherNorm]
    exact inv_mul_cancel₀ htimePos.ne'
  have hotherScale : time • otherVelocity = other := by
    dsimp only [otherVelocity]
    rw [smul_smul, mul_inv_cancel₀ htimePos.ne', one_smul]
  have hotherGeodesicTime :
      geodesic (I := I) (M := M) p otherVelocity time = q := by
    rw [← expMap_smul, hotherScale, hotherEndpoint]
  have hotherRadial :
      RadialMinimizesTo (I := I) (M := M) p otherVelocity time := by
    apply radialMinimizesTo_of_endpointDistance
      (I := I) (M := M) p otherVelocity hotherVelocityNorm htimePos.le
    rw [hotherGeodesicTime, hqDistance]
  by_contra hotherNe
  have hvelocityNe : otherVelocity ≠ velocity := by
    intro heq
    apply hotherNe
    rw [← hotherScale, heq]
  obtain ⟨δ, hδ, hcover⟩ := exists_uniform_metric_radial_cover
    (I := I) (M := M)
  let gap := cut - time
  have hgap : 0 < gap := sub_pos.mpr htimeCut
  let epsilon := min (min time gap) δ / 2
  have hminPos : 0 < min (min time gap) δ := lt_min (lt_min htimePos hgap) hδ
  have hepsilonPos : 0 < epsilon := half_pos hminPos
  have hepsilonTime : epsilon < time := by
    exact (half_lt_self hminPos).trans_le ((min_le_left (min time gap) δ).trans
      (min_le_left time gap))
  have hepsilonGap : epsilon < gap := by
    exact (half_lt_self hminPos).trans_le ((min_le_left (min time gap) δ).trans
      (min_le_right time gap))
  have hepsilonDelta : epsilon < δ := by
    exact (half_lt_self hminPos).trans_le (min_le_right (min time gap) δ)
  let before := time - epsilon
  let after := time + epsilon
  have hbeforeNonneg : 0 ≤ before := by
    dsimp only [before]
    linarith
  have hbeforeTime : before < time := by
    dsimp only [before]
    linarith
  have htimeAfter : time < after := by
    dsimp only [after]
    linarith
  have hafterCut : after < cut := by
    dsimp only [after, gap] at hepsilonGap ⊢
    linarith
  have hafterCut' : after < cutTime (I := I) (M := M) p velocity := hafterCut
  have hradialAfter := radialMinimizesTo_of_lt_cutTime
    (I := I) (M := M) p velocity (htimePos.trans htimeAfter).le hafterCut'
  let x := geodesic (I := I) (M := M) p otherVelocity before
  let y := geodesic (I := I) (M := M) p velocity after
  let left := fun parameter => geodesic (I := I) (M := M) p otherVelocity
    (before + (time - before) * parameter)
  let right := fun parameter => geodesic (I := I) (M := M) p velocity
    (time + (after - time) * parameter)
  have hleft : IsMetricSegment x q left := by
    have hsegment := isMetricSegment_geodesic_subsegment_of_radialMinimizesTo
      (I := I) (M := M) p otherVelocity hotherVelocityNorm hotherRadial
        hbeforeNonneg hbeforeTime le_rfl
    simpa only [x, q, left, hotherGeodesicTime] using hsegment
  have hright : IsMetricSegment q y right := by
    have hsegment := isMetricSegment_geodesic_subsegment_of_radialMinimizesTo
      (I := I) (M := M) p velocity hvelocity hradialAfter htimePos.le
        htimeAfter le_rfl
    simpa only [q, y, right, ← expMap_smul] using hsegment
  have hxq : dist x q = epsilon := by
    calc
      dist x q = dist
          (geodesic (I := I) (M := M) p otherVelocity before)
          (geodesic (I := I) (M := M) p otherVelocity time) := by
            rw [hotherGeodesicTime]
      _ = time - before :=
        dist_geodesic_eq_time_sub_of_radialMinimizesTo
          (I := I) (M := M) p otherVelocity hotherVelocityNorm hotherRadial
            hbeforeNonneg hbeforeTime.le le_rfl
      _ = epsilon := by dsimp only [before]; ring
  have hqy : dist q y = epsilon := by
    calc
      dist q y = dist
          (geodesic (I := I) (M := M) p velocity time)
          (geodesic (I := I) (M := M) p velocity after) := by
            rw [show geodesic (I := I) (M := M) p velocity time = q by
              simpa only [q] using (expMap_smul
                (I := I) (M := M) p velocity time).symm]
      _ = after - time :=
        dist_geodesic_eq_time_sub_of_radialMinimizesTo
          (I := I) (M := M) p velocity hvelocity hradialAfter
            htimePos.le htimeAfter.le le_rfl
      _ = epsilon := by dsimp only [after]; ring
  have hxy : dist x y = 2 * epsilon := by
    apply le_antisymm
    · calc
        dist x y ≤ dist x q + dist q y := dist_triangle x q y
        _ = 2 * epsilon := by rw [hxq, hqy]; ring
    · have htriangle := dist_triangle p x y
      have hpx := hotherRadial.2 before ⟨hbeforeNonneg, hbeforeTime.le⟩
      have hpy := hradialAfter.2 after ⟨(htimePos.trans htimeAfter).le, le_rfl⟩
      dsimp only [x, y] at htriangle hpx hpy ⊢
      rw [hpx, hpy] at htriangle
      dsimp only [before, after]
      linarith
  have hxyPos : 0 < dist x y := by rw [hxy]; positivity
  have hleftHalf : dist x q = dist x y / 2 := by rw [hxq, hxy]; ring
  have hrightHalf : dist q y = dist x y / 2 := by rw [hqy, hxy]; ring
  have hjoined : IsMetricSegment x y (joinMetricSegments left right) :=
    hleft.join_at_midpoint hright hleftHalf hrightHalf
  obtain ⟨common, _hcommonNorm, hcommon⟩ :=
    hjoined.exists_globalOrbit_eqOn_short_interval (I := I) hcover
      (a := (1 : ℝ) / 4) (b := (3 : ℝ) / 4)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by norm_num) hxyPos (by
        calc
          (3 / 4 - 1 / 4) * dist x y = epsilon := by rw [hxy]; ring
          _ < δ := hepsilonDelta)
  let otherInitial : TangentBundle I M := ⟨p, otherVelocity⟩
  let firstInitial : TangentBundle I M := ⟨p, velocity⟩
  let otherPatch := Submission.GeodesicFlow.fiberScale I (2 * epsilon)
    (globalGeodesicOrbit (I := I) (M := M) otherInitial before)
  let firstPatch := Submission.GeodesicFlow.fiberScale I (2 * epsilon)
    (globalGeodesicOrbit (I := I) (M := M) firstInitial before)
  have hotherPatch (parameter : ℝ) :
      (globalGeodesicOrbit (I := I) (M := M) otherPatch parameter).1 =
        geodesic (I := I) (M := M) p otherVelocity
          (before + 2 * epsilon * parameter) := by
    dsimp only [otherPatch, otherInitial, geodesic]
    rw [globalGeodesicOrbit_scale]
    change (globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) (⟨p, otherVelocity⟩ : TangentBundle I M)
        before) (parameter * (2 * epsilon))).1 = _
    rw [globalGeodesicOrbit_add]
    congr 2
    ring
  have hfirstPatch (parameter : ℝ) :
      (globalGeodesicOrbit (I := I) (M := M) firstPatch parameter).1 =
        geodesic (I := I) (M := M) p velocity
          (before + 2 * epsilon * parameter) := by
    dsimp only [firstPatch, firstInitial, geodesic]
    rw [globalGeodesicOrbit_scale]
    change (globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M)
        before) (parameter * (2 * epsilon))).1 = _
    rw [globalGeodesicOrbit_add]
    congr 2
    ring
  have hotherCommon : globalGeodesicOrbit (I := I) (M := M) otherPatch =
      globalGeodesicOrbit (I := I) (M := M) common := by
    apply globalGeodesicOrbits_eq_of_position_eventuallyEq
      (I := I) (M := M) otherPatch common ((3 : ℝ) / 8)
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) / 4 < 3 / 8)
      (by norm_num : (3 : ℝ) / 8 < 1 / 2)] with parameter hparameter
    rw [hotherPatch]
    calc
      geodesic (I := I) (M := M) p otherVelocity
          (before + 2 * epsilon * parameter) = left (2 * parameter) := by
        dsimp only [left, before]
        congr 1
        ring
      _ = joinMetricSegments left right parameter :=
        (joinMetricSegments_apply_of_le left right hparameter.2.le).symm
      _ = (globalGeodesicOrbit (I := I) (M := M) common parameter).1 := by
        symm
        exact hcommon parameter ⟨hparameter.1.le, hparameter.2.trans (by norm_num) |>.le⟩
  have hfirstCommon : globalGeodesicOrbit (I := I) (M := M) firstPatch =
      globalGeodesicOrbit (I := I) (M := M) common := by
    apply globalGeodesicOrbits_eq_of_position_eventuallyEq
      (I := I) (M := M) firstPatch common ((5 : ℝ) / 8)
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 5 / 8)
      (by norm_num : (5 : ℝ) / 8 < 3 / 4)] with parameter hparameter
    rw [hfirstPatch]
    calc
      geodesic (I := I) (M := M) p velocity
          (before + 2 * epsilon * parameter) = right (2 * parameter - 1) := by
        dsimp only [right, before, after]
        congr 1
        ring
      _ = joinMetricSegments left right parameter :=
        (joinMetricSegments_apply_of_lt left right hparameter.1).symm
      _ = (globalGeodesicOrbit (I := I) (M := M) common parameter).1 := by
        symm
        exact hcommon parameter
          ⟨((by norm_num : (1 : ℝ) / 4 < 1 / 2).trans hparameter.1).le,
            hparameter.2.le⟩
  have hpatchEq : globalGeodesicOrbit (I := I) (M := M) otherPatch =
      globalGeodesicOrbit (I := I) (M := M) firstPatch :=
    hotherCommon.trans hfirstCommon.symm
  have hpositions : ∀ current : ℝ,
      geodesic (I := I) (M := M) p otherVelocity current =
        geodesic (I := I) (M := M) p velocity current := by
    intro current
    let parameter := (current - before) / (2 * epsilon)
    calc
      geodesic (I := I) (M := M) p otherVelocity current =
          (globalGeodesicOrbit (I := I) (M := M) otherPatch parameter).1 := by
        rw [hotherPatch]
        congr 1
        dsimp only [parameter]
        field_simp
        ring
      _ = (globalGeodesicOrbit (I := I) (M := M) firstPatch parameter).1 := by
        rw [hpatchEq]
      _ = geodesic (I := I) (M := M) p velocity current := by
        rw [hfirstPatch]
        congr 1
        dsimp only [parameter]
        field_simp
        ring
  have horbitsEq := globalGeodesicOrbits_eq_of_position_eventuallyEq
    (I := I) (M := M) (⟨p, otherVelocity⟩ : TangentBundle I M)
      (⟨p, velocity⟩ : TangentBundle I M) 0
      (Filter.Eventually.of_forall hpositions)
  have hinitialEq := congrFun horbitsEq 0
  rw [globalGeodesicOrbit_initial, globalGeodesicOrbit_initial] at hinitialEq
  have hvelocityEq : otherVelocity = velocity := by
    exact eq_of_heq (Bundle.TotalSpace.mk.inj hinitialEq).2
  exact hvelocityNe hvelocityEq

omit [CompleteSpace E] in
theorem cutTime_eq_radius_of_two_distinct_minimizing_vectors
    (p : M) (first second : TangentSpace I p) (radius : ℝ)
    (hradius : 0 < radius)
    (hfirstNorm : ‖first‖ = radius)
    (hfirstMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) p first)
    (hsecondMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) p second)
    (hendpoints :
      expMap (I := I) (M := M) p first =
        expMap (I := I) (M := M) p second)
    (hdistinct : first ≠ second) :
    cutTime (I := I) (M := M) p (radius⁻¹ • first) = radius := by
  let direction : TangentSpace I p := radius⁻¹ • first
  have hdirectionNorm : ‖direction‖ = 1 := by
    dsimp only [direction]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradius),
      hfirstNorm, inv_mul_cancel₀ hradius.ne']
  have hscale : radius • direction = first := by
    dsimp only [direction]
    rw [smul_smul, mul_inv_cancel₀ hradius.ne', one_smul]
  have hendpointDistance :
      dist p (expMap (I := I) (M := M) p first) = radius :=
    hfirstMinimizing.symm.trans hfirstNorm
  have hradial :
      RadialMinimizesTo (I := I) (M := M) p direction radius := by
    apply radialMinimizesTo_of_endpointDistance
      (I := I) (M := M) p direction hdirectionNorm hradius.le
    rw [← expMap_smul, hscale]
    exact hendpointDistance
  have hradiusLe :
      radius ≤ cutTime (I := I) (M := M) p direction :=
    (radialMinimizesTo_iff_le_cutTime
      (I := I) (M := M) p direction hdirectionNorm hradius.le).mp hradial
  apply le_antisymm
  · by_contra hnotLe
    have hradiusLt :
        radius < cutTime (I := I) (M := M) p direction :=
      lt_of_not_ge hnotLe
    have hsecondEq :=
      minimizingExpMapVector_eq_scaled_of_lt_cutTime
        (I := I) (M := M) p direction hdirectionNorm hradius hradiusLt
        second hsecondMinimizing
        (hendpoints.symm.trans (congrArg
          (fun tangent => expMap (I := I) (M := M) p tangent) hscale.symm))
    exact hdistinct (hscale.symm.trans hsecondEq.symm)
  · exact hradiusLe

structure ReversedExpMapVectorData
    (p q : M) (forward : TangentSpace I p) where
  backward : TangentSpace I q
  backward_norm : ‖backward‖ = ‖forward‖
  backward_endpoint : expMap (I := I) (M := M) q backward = p
  terminal_state :
    globalGeodesicOrbit (I := I) (M := M)
        (⟨q, backward⟩ : TangentBundle I M) 1 =
      Submission.GeodesicFlow.fiberScale I (-1)
        (⟨p, forward⟩ : TangentBundle I M)

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_reversedExpMapVectorData
    (p q : M) (forward : TangentSpace I p)
    (hendpoint : expMap (I := I) (M := M) p forward = q) :
    Nonempty (ReversedExpMapVectorData (I := I) (M := M) p q forward) := by
  let initial : TangentBundle I M := ⟨p, forward⟩
  let terminal : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M) initial 1
  have hterminalBase : terminal.1 = q := by
    simpa only [terminal, initial, expMap, geodesic] using hendpoint
  let backward : TangentSpace I q := hterminalBase ▸ (-terminal.2)
  have hbackwardInitial :
      (⟨q, backward⟩ : TangentBundle I M) =
        Submission.GeodesicFlow.fiberScale I (-1) terminal := by
    apply Bundle.TotalSpace.ext
    · exact hterminalBase.symm
    · simpa only [backward, Submission.GeodesicFlow.fiberScale,
        neg_one_smul] using eqRec_heq hterminalBase (-terminal.2)
  have hbackwardNorm : ‖backward‖ = ‖forward‖ := by
    dsimp only [backward]
    cases hterminalBase
    rw [norm_neg]
    exact globalGeodesicOrbit_snd_norm
      (I := I) (M := M) initial 1
  have hterminalState :
      globalGeodesicOrbit (I := I) (M := M)
          (⟨q, backward⟩ : TangentBundle I M) 1 =
        Submission.GeodesicFlow.fiberScale I (-1) initial := by
    rw [hbackwardInitial, globalGeodesicOrbit_scale]
    have hreturn :=
      globalGeodesicOrbit_add (I := I) (M := M) initial 1 (-1)
    rw [show (1 : ℝ) * -1 = -1 by ring]
    rw [hreturn]
    norm_num only [neg_add_cancel, globalGeodesicOrbit_initial]
  have hbackwardEndpoint :
      expMap (I := I) (M := M) q backward = p := by
    change (globalGeodesicOrbit (I := I) (M := M)
      (⟨q, backward⟩ : TangentBundle I M) 1).1 = p
    rw [hterminalState]
    rfl
  exact ⟨{
    backward := backward
    backward_norm := hbackwardNorm
    backward_endpoint := hbackwardEndpoint
    terminal_state := hterminalState }⟩

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem ReversedExpMapVectorData.terminal_velocity_eq_neg
    {p q : M} {forward : TangentSpace I p}
    (data : ReversedExpMapVectorData (I := I) (M := M) p q forward) :
    data.backward_endpoint ▸
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) q data.backward) 1 =
      -forward := by
  let reverseInitial : TangentBundle I M := ⟨q, data.backward⟩
  let reverseTerminal : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M) reverseInitial 1
  have hvelocity :
      reverseTerminal.2 =
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) q data.backward) 1 := by
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) reverseInitial 1
  have hbase : reverseTerminal.1 = p := by
    exact congrArg Bundle.TotalSpace.proj data.terminal_state
  have hbaseEq : hbase = data.backward_endpoint := by
    apply Subsingleton.elim
  have hterminalState :
      reverseTerminal =
        Submission.GeodesicFlow.fiberScale I (-1)
          (⟨p, forward⟩ : TangentBundle I M) := by
    exact data.terminal_state
  have hterminalVelocity :
      hbase ▸ reverseTerminal.2 = -forward := by
    have htransported :
        hbase ▸ reverseTerminal.2 ≍ reverseTerminal.2 :=
      eqRec_heq hbase reverseTerminal.2
    have hcombined :=
      htransported.trans (Bundle.TotalSpace.mk.inj hterminalState).2
    have hstateVelocity : hbase ▸ reverseTerminal.2 ≍ -forward := by
      simpa only [Submission.GeodesicFlow.fiberScale, neg_one_smul] using
        hcombined
    exact eq_of_heq hstateVelocity
  rw [← hvelocity]
  cases hbaseEq
  exact hterminalVelocity

structure ReversedMinimizingPairData
    (p q : M) (first second : TangentSpace I p) (radius : ℝ) where
  firstData :
    ReversedExpMapVectorData (I := I) (M := M) p q first
  secondData :
    ReversedExpMapVectorData (I := I) (M := M) p q second
  distinct : firstData.backward ≠ secondData.backward
  first_minimizing :
    IsMinimizingExpMapVector (I := I) (M := M) q firstData.backward
  second_minimizing :
    IsMinimizingExpMapVector (I := I) (M := M) q secondData.backward
  first_cut :
    cutTime (I := I) (M := M) q
      (radius⁻¹ • firstData.backward) = radius
  second_cut :
    cutTime (I := I) (M := M) q
      (radius⁻¹ • secondData.backward) = radius

omit [CompleteSpace E] in
theorem exists_reversedMinimizingPairData
    (p q : M) (first second : TangentSpace I p) (radius : ℝ)
    (hradius : 0 < radius)
    (hfirstNorm : ‖first‖ = radius)
    (hsecondNorm : ‖second‖ = radius)
    (hfirstEndpoint : expMap (I := I) (M := M) p first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) p second = q)
    (hfirstMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) p first)
    (hdistinct : first ≠ second) :
    Nonempty (ReversedMinimizingPairData
      (I := I) (M := M) p q first second radius) := by
  let firstData := Classical.choice
    (exists_reversedExpMapVectorData
      (I := I) (M := M) p q first hfirstEndpoint)
  let secondData := Classical.choice
    (exists_reversedExpMapVectorData
      (I := I) (M := M) p q second hsecondEndpoint)
  have hfirstBackwardNorm : ‖firstData.backward‖ = radius :=
    firstData.backward_norm.trans hfirstNorm
  have hsecondBackwardNorm : ‖secondData.backward‖ = radius :=
    secondData.backward_norm.trans hsecondNorm
  have hbackwardDistinct :
      firstData.backward ≠ secondData.backward := by
    intro hbackward
    have horbitEq :
        globalGeodesicOrbit (I := I) (M := M)
            (⟨q, firstData.backward⟩ : TangentBundle I M) 1 =
          globalGeodesicOrbit (I := I) (M := M)
            (⟨q, secondData.backward⟩ : TangentBundle I M) 1 :=
      congrArg
        (fun backward : TangentSpace I q =>
          globalGeodesicOrbit (I := I) (M := M)
            (⟨q, backward⟩ : TangentBundle I M) 1)
        hbackward
    have hscaledEq :
        Submission.GeodesicFlow.fiberScale I (-1)
            (⟨p, first⟩ : TangentBundle I M) =
          Submission.GeodesicFlow.fiberScale I (-1)
            (⟨p, second⟩ : TangentBundle I M) :=
      firstData.terminal_state.symm.trans
        (horbitEq.trans secondData.terminal_state)
    have hneg : -first = -second := by
      simpa only [Submission.GeodesicFlow.fiberScale, neg_one_smul] using
        eq_of_heq (Bundle.TotalSpace.mk.inj hscaledEq).2
    apply hdistinct
    simpa using congrArg Neg.neg hneg
  have hdistance : dist p q = radius := by
    rw [← hfirstEndpoint]
    exact hfirstMinimizing.symm.trans hfirstNorm
  have hfirstBackwardMinimizing :
      IsMinimizingExpMapVector
        (I := I) (M := M) q firstData.backward := by
    unfold IsMinimizingExpMapVector
    rw [firstData.backward_endpoint, dist_comm]
    exact hfirstBackwardNorm.trans hdistance.symm
  have hsecondBackwardMinimizing :
      IsMinimizingExpMapVector
        (I := I) (M := M) q secondData.backward := by
    unfold IsMinimizingExpMapVector
    rw [secondData.backward_endpoint, dist_comm]
    exact hsecondBackwardNorm.trans hdistance.symm
  have hfirstCut :
      cutTime (I := I) (M := M) q
        (radius⁻¹ • firstData.backward) = radius :=
    cutTime_eq_radius_of_two_distinct_minimizing_vectors
      (I := I) (M := M) q firstData.backward secondData.backward radius
      hradius hfirstBackwardNorm hfirstBackwardMinimizing
      hsecondBackwardMinimizing
      (firstData.backward_endpoint.trans secondData.backward_endpoint.symm)
      hbackwardDistinct
  have hsecondCut :
      cutTime (I := I) (M := M) q
        (radius⁻¹ • secondData.backward) = radius :=
    cutTime_eq_radius_of_two_distinct_minimizing_vectors
      (I := I) (M := M) q secondData.backward firstData.backward radius
      hradius hsecondBackwardNorm hsecondBackwardMinimizing
      hfirstBackwardMinimizing
      (secondData.backward_endpoint.trans firstData.backward_endpoint.symm)
      hbackwardDistinct.symm
  exact ⟨{
    firstData := firstData
    secondData := secondData
    distinct := hbackwardDistinct
    first_minimizing := hfirstBackwardMinimizing
    second_minimizing := hsecondBackwardMinimizing
    first_cut := hfirstCut
    second_cut := hsecondCut }⟩

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem reversedMinimizingPairData_isMinOn_cutTimeState
    (state : TangentBundle I M)
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (q : M) (first second : TangentSpace I state.1)
    (hcutPos : 0 < cutTimeState (I := I) (M := M) state)
    (hfirstNorm :
      ‖first‖ = cutTimeState (I := I) (M := M) state)
    (hsecondNorm :
      ‖second‖ = cutTimeState (I := I) (M := M) state)
    (data : ReversedMinimizingPairData
      (I := I) (M := M) state.1 q first second
        (cutTimeState (I := I) (M := M) state)) :
    let firstState : TangentBundle I M :=
      ⟨q, (cutTimeState (I := I) (M := M) state)⁻¹ •
        data.firstData.backward⟩
    let secondState : TangentBundle I M :=
      ⟨q, (cutTimeState (I := I) (M := M) state)⁻¹ •
        data.secondData.backward⟩
    (firstState ∈ unitTangentStateSet (I := I) (M := M) ∧
      IsMinOn (cutTimeState (I := I) (M := M))
        (unitTangentStateSet (I := I) (M := M)) firstState) ∧
    (secondState ∈ unitTangentStateSet (I := I) (M := M) ∧
      IsMinOn (cutTimeState (I := I) (M := M))
        (unitTangentStateSet (I := I) (M := M)) secondState) := by
  let radius := cutTimeState (I := I) (M := M) state
  let firstState : TangentBundle I M :=
    ⟨q, radius⁻¹ • data.firstData.backward⟩
  let secondState : TangentBundle I M :=
    ⟨q, radius⁻¹ • data.secondData.backward⟩
  have hfirstBackwardNorm : ‖data.firstData.backward‖ = radius :=
    data.firstData.backward_norm.trans hfirstNorm
  have hsecondBackwardNorm : ‖data.secondData.backward‖ = radius :=
    data.secondData.backward_norm.trans hsecondNorm
  have hfirstState : firstState ∈
      unitTangentStateSet (I := I) (M := M) := by
    change ‖radius⁻¹ • data.firstData.backward‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcutPos),
      hfirstBackwardNorm, inv_mul_cancel₀ hcutPos.ne']
  have hsecondState : secondState ∈
      unitTangentStateSet (I := I) (M := M) := by
    change ‖radius⁻¹ • data.secondData.backward‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcutPos),
      hsecondBackwardNorm, inv_mul_cancel₀ hcutPos.ne']
  have hfirstCut :
      cutTimeState (I := I) (M := M) firstState = radius := by
    exact data.first_cut
  have hsecondCut :
      cutTimeState (I := I) (M := M) secondState = radius := by
    exact data.second_cut
  have hfirstMinimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) firstState := by
    intro other hother
    rw [hfirstCut]
    exact hminimal hother
  have hsecondMinimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) secondState := by
    intro other hother
    rw [hsecondCut]
    exact hminimal hother
  exact ⟨⟨hfirstState, hfirstMinimal⟩, hsecondState, hsecondMinimal⟩

omit [CompleteSpace E] in
theorem eventually_radialMinimizesTo_fixedBase
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    {time : ℝ} (htimePos : 0 < time)
    (htimeCut : time < cutTime (I := I) (M := M) p velocity)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p (time • velocity))) :
    ∀ᶠ other in 𝓝[{other : TangentSpace I p | ‖other‖ = 1}] velocity,
      RadialMinimizesTo (I := I) (M := M) p other time := by
  let tangent : TangentSpace I p := time • velocity
  let endpoint := expMap (I := I) (M := M) p tangent
  have htangentNorm : ‖tangent‖ = time := by
    dsimp only [tangent]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htimePos, hvelocity, mul_one]
  have hradial := radialMinimizesTo_of_lt_cutTime
    (I := I) (M := M) p velocity htimePos.le htimeCut
  have hendpointDistance : dist p endpoint = time := by
    dsimp only [endpoint, tangent]
    rw [expMap_smul]
    exact hradial.2 time ⟨htimePos.le, le_rfl⟩
  have htangentMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) p tangent := by
    unfold IsMinimizingExpMapVector
    exact htangentNorm.trans hendpointDistance.symm
  have hunique : ∀ other : TangentSpace I p,
      IsMinimizingExpMapVector (I := I) (M := M) p other →
      expMap (I := I) (M := M) p other = endpoint →
      other = tangent := by
    intro other hotherMinimizing hotherEndpoint
    apply minimizingExpMapVector_eq_scaled_of_lt_cutTime
      (I := I) (M := M) p velocity hvelocity htimePos htimeCut other hotherMinimizing
    exact hotherEndpoint
  obtain ⟨source, hsource, hsourceInjective⟩ :=
    exists_expMap_injective_nhds_of_tangentMap_injective
      (I := I) (M := M) p tangent hinjective
  obtain ⟨target, htarget, hnearbyMinimizers⟩ :=
    exists_nhds_minimizingExpMapVector_subset_source
      (I := I) (M := M) p tangent hsource hunique
  have hscaleContinuous : Continuous
      (fun other : TangentSpace I p => time • other) :=
    continuous_const.smul continuous_id
  have hexpContinuous : Continuous
      (fun other : TangentSpace I p =>
        expMap (I := I) (M := M) p (time • other)) :=
    (expMapFiber_contMDiff_two (I := I) (M := M) p).continuous.comp
      hscaleContinuous
  have hscaledSource : ∀ᶠ other in 𝓝 velocity, time • other ∈ source := by
    apply hscaleContinuous.continuousAt.preimage_mem_nhds
    simpa only [tangent] using hsource
  have hendpointTarget : ∀ᶠ other in 𝓝 velocity,
      expMap (I := I) (M := M) p (time • other) ∈ target := by
    apply hexpContinuous.continuousAt.preimage_mem_nhds
    simpa only [endpoint, tangent] using htarget
  have hdistanceContinuous : Continuous
      (fun other : TangentSpace I p =>
        dist p (expMap (I := I) (M := M) p (time • other))) :=
    continuous_const.dist hexpContinuous
  have hdistancePos : ∀ᶠ other in 𝓝 velocity,
      0 < dist p (expMap (I := I) (M := M) p (time • other)) := by
    refine hdistanceContinuous.continuousAt.preimage_mem_nhds (t := Set.Ioi 0) ?_
    have : 0 < dist p (expMap (I := I) (M := M) p (time • velocity)) := by
      simpa only [endpoint, tangent] using htimePos.trans_eq hendpointDistance.symm
    exact Ioi_mem_nhds this
  have hcombined : ∀ᶠ other in 𝓝 velocity,
      time • other ∈ source ∧
      expMap (I := I) (M := M) p (time • other) ∈ target ∧
      0 < dist p (expMap (I := I) (M := M) p (time • other)) :=
    hscaledSource.and (hendpointTarget.and hdistancePos)
  have hcombinedWithin :
      ∀ᶠ other in 𝓝[{other : TangentSpace I p | ‖other‖ = 1}] velocity,
      time • other ∈ source ∧
      expMap (I := I) (M := M) p (time • other) ∈ target ∧
      0 < dist p (expMap (I := I) (M := M) p (time • other)) :=
    Filter.Eventually.filter_mono inf_le_left hcombined
  filter_upwards [hcombinedWithin, eventually_mem_nhdsWithin] with
      other hotherData hotherNorm
  let otherEndpoint := expMap (I := I) (M := M) p (time • other)
  have hpOtherEndpoint : p ≠ otherEndpoint := by
    exact dist_pos.mp hotherData.2.2
  obtain ⟨minimizer, hminimizerNorm, hminimizerEndpoint⟩ :=
    exists_minimizing_expMap_vector (I := I) p otherEndpoint hpOtherEndpoint
  have hminimizer :
      IsMinimizingExpMapVector (I := I) (M := M) p minimizer := by
    unfold IsMinimizingExpMapVector
    rw [hminimizerEndpoint]
    exact hminimizerNorm
  have hminimizerBound : ‖minimizer‖ ≤ ‖tangent‖ + 1 := by
    rw [hminimizerNorm, htangentNorm]
    have hdistanceLe := dist_geodesic_le_time
      (I := I) (M := M) p other hotherNorm htimePos.le
    rw [← expMap_smul] at hdistanceLe
    change dist p otherEndpoint ≤ time at hdistanceLe
    linarith
  have hminimizerSource : minimizer ∈ source := by
    apply hnearbyMinimizers minimizer hminimizer hminimizerBound
    rw [hminimizerEndpoint]
    exact hotherData.2.1
  have hminimizerEq : minimizer = time • other := by
    apply hsourceInjective hminimizerSource hotherData.1
    change expMap (I := I) (M := M) p minimizer =
      expMap (I := I) (M := M) p (time • other)
    rw [hminimizerEndpoint]
  apply radialMinimizesTo_of_endpointDistance
    (I := I) (M := M) p other hotherNorm htimePos.le
  calc
    dist p (geodesic (I := I) (M := M) p other time) =
        dist p otherEndpoint := by
          dsimp only [otherEndpoint]
          rw [expMap_smul]
    _ = ‖minimizer‖ := hminimizerNorm.symm
    _ = ‖time • other‖ := congrArg norm hminimizerEq
    _ = time := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htimePos, hotherNorm, mul_one]

noncomputable def expMapEndpointPair (state : TangentBundle I M) : M × M :=
  (state.1, expMap (I := I) (M := M) state.1 state.2)

noncomputable def IsMinimizingTangentState (state : TangentBundle I M) : Prop :=
  ‖state.2‖ = dist state.1 (expMap (I := I) (M := M) state.1 state.2)

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem expMapEndpointPair_continuous :
    Continuous (expMapEndpointPair (I := I) (M := M)) := by
  have hbase : Continuous (fun state : TangentBundle I M => state.1) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hendpoint : Continuous (fun state : TangentBundle I M =>
      expMap (I := I) (M := M) state.1 state.2) := by
    rw [continuous_iff_continuousAt]
    intro state
    have horbit := (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) state 1).continuousAt
    have hprojected :=
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp horbit
    simpa only [Function.comp_def, expMap, geodesic] using hprojected
  exact hbase.prodMk hendpoint

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem isClosed_isMinimizingTangentState :
    IsClosed {state : TangentBundle I M |
      IsMinimizingTangentState (I := I) (M := M) state} := by
  have hbase : Continuous (fun state : TangentBundle I M => state.1) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hendpoint : Continuous (fun state : TangentBundle I M =>
      expMap (I := I) (M := M) state.1 state.2) := by
    exact continuous_snd.comp (expMapEndpointPair_continuous
      (I := I) (M := M))
  exact isClosed_eq (tangentNorm_continuous (I := I) (M := M))
    (hbase.dist hendpoint)


omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_nhds_minimizingTangentState_subset_source
    (state : TangentBundle I M)
    {source : Set (TangentBundle I M)} (hsource : source ∈ 𝓝 state)
    (hunique : ∀ other : TangentBundle I M,
      IsMinimizingTangentState (I := I) (M := M) other →
      expMapEndpointPair (I := I) (M := M) other =
        expMapEndpointPair (I := I) (M := M) state →
      other = state) :
    ∃ target ∈ 𝓝 (expMapEndpointPair (I := I) (M := M) state),
      ∀ other : TangentBundle I M,
        IsMinimizingTangentState (I := I) (M := M) other →
        ‖other.2‖ ≤ ‖state.2‖ + 1 →
        expMapEndpointPair (I := I) (M := M) other ∈ target →
        other ∈ source := by
  obtain ⟨openSource, hopenSubset, hopen, hstateOpen⟩ := mem_nhds_iff.mp hsource
  let compactExcluded : Set (TangentBundle I M) :=
    boundedSpeedStates (I := I) (M := M) (‖state.2‖ + 1) ∩
      {other | IsMinimizingTangentState (I := I) (M := M) other} ∩
      openSourceᶜ
  have hcompactExcluded : IsCompact compactExcluded := by
    exact ((boundedSpeedStates_isCompact
      (I := I) (M := M) (‖state.2‖ + 1)).inter_right
        (isClosed_isMinimizingTangentState (I := I) (M := M))).inter_right
          hopen.isClosed_compl
  let excludedEndpointPairs : Set (M × M) :=
    expMapEndpointPair (I := I) (M := M) '' compactExcluded
  have hclosedEndpointPairs : IsClosed excludedEndpointPairs := by
    exact (hcompactExcluded.image
      (expMapEndpointPair_continuous (I := I) (M := M))).isClosed
  have hstateExcluded :
      expMapEndpointPair (I := I) (M := M) state ∉ excludedEndpointPairs := by
    rintro ⟨other, hother, hotherPair⟩
    have hotherEq : other = state := hunique other hother.1.2 hotherPair
    subst other
    exact hother.2 hstateOpen
  refine ⟨excludedEndpointPairsᶜ,
    hclosedEndpointPairs.compl_mem_nhds hstateExcluded, ?_⟩
  intro other hotherMinimizing hotherNorm hotherPair
  apply hopenSubset
  by_contra hotherOpen
  apply hotherPair
  exact ⟨other, ⟨⟨hotherNorm, hotherMinimizing⟩, hotherOpen⟩, rfl⟩


omit [CompleteSpace E] in
theorem minimizingTangentState_eq_fiberScale_of_lt_cutTime
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    {time : ℝ} (htimePos : 0 < time)
    (htimeCut : time < cutTimeState (I := I) (M := M) state)
    (other : TangentBundle I M)
    (hotherMinimizing :
      IsMinimizingTangentState (I := I) (M := M) other)
    (hotherPair : expMapEndpointPair (I := I) (M := M) other =
      expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time state)) :
    other = Submission.GeodesicFlow.fiberScale I time state := by
  rcases state with ⟨p, velocity⟩
  rcases other with ⟨otherBase, otherVelocity⟩
  change ‖velocity‖ = 1 at hstate
  change time < cutTime (I := I) (M := M) p velocity at htimeCut
  change (otherBase,
      expMap (I := I) (M := M) otherBase otherVelocity) =
    (p, expMap (I := I) (M := M) p (time • velocity)) at hotherPair
  have hbase : otherBase = p := congrArg Prod.fst hotherPair
  subst otherBase
  have hendpoint : expMap (I := I) (M := M) p otherVelocity =
      expMap (I := I) (M := M) p (time • velocity) :=
    congrArg Prod.snd hotherPair
  have hvelocity := minimizingExpMapVector_eq_scaled_of_lt_cutTime
    (I := I) (M := M) p velocity hstate htimePos htimeCut otherVelocity
      hotherMinimizing hendpoint
  subst otherVelocity
  rfl

omit [CompleteSpace E] in
theorem eventually_radialMinimizesTo_of_endpointPair_injective
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    {time : ℝ} (htimePos : 0 < time)
    (htimeCut : time < cutTimeState (I := I) (M := M) state)
    (hlocalInjective : ∃ source ∈ 𝓝
      (Submission.GeodesicFlow.fiberScale I time state),
      Set.InjOn (expMapEndpointPair (I := I) (M := M)) source) :
    ∀ᶠ other in 𝓝[unitTangentStateSet (I := I) (M := M)] state,
      RadialMinimizesTo (I := I) (M := M) other.1 other.2 time := by
  let tangentState := Submission.GeodesicFlow.fiberScale I time state
  have htangentNorm : ‖tangentState.2‖ = time := by
    dsimp only [tangentState]
    rw [Submission.GeodesicFlow.fiberScale_norm, abs_of_pos htimePos, hstate,
      mul_one]
  have htangentMinimizing :
      IsMinimizingTangentState (I := I) (M := M) tangentState := by
    rcases state with ⟨p, velocity⟩
    change ‖velocity‖ = 1 at hstate
    change time < cutTime (I := I) (M := M) p velocity at htimeCut
    change ‖time • velocity‖ =
      dist p (expMap (I := I) (M := M) p (time • velocity))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htimePos, hstate, mul_one,
      expMap_smul]
    exact (radialMinimizesTo_of_lt_cutTime
      (I := I) (M := M) p velocity htimePos.le htimeCut).2 time
        ⟨htimePos.le, le_rfl⟩ |>.symm
  have hunique : ∀ other : TangentBundle I M,
      IsMinimizingTangentState (I := I) (M := M) other →
      expMapEndpointPair (I := I) (M := M) other =
        expMapEndpointPair (I := I) (M := M) tangentState →
      other = tangentState := by
    intro other hotherMinimizing hotherPair
    exact minimizingTangentState_eq_fiberScale_of_lt_cutTime
      (I := I) (M := M) state hstate htimePos htimeCut other
        hotherMinimizing hotherPair
  obtain ⟨source, hsource, hsourceInjective⟩ := hlocalInjective
  obtain ⟨target, htarget, hnearbyMinimizers⟩ :=
    exists_nhds_minimizingTangentState_subset_source
      (I := I) (M := M) tangentState hsource hunique
  have hscaleContinuous : Continuous
      (fun other : TangentBundle I M =>
        Submission.GeodesicFlow.fiberScale I time other) := by
    exact Submission.GeodesicFlow.fiberScale_joint_continuous I |>.comp
      (continuous_const.prodMk continuous_id)
  have hpairContinuous : Continuous
      (fun other : TangentBundle I M =>
        expMapEndpointPair (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I time other)) :=
    (expMapEndpointPair_continuous (I := I) (M := M)).comp hscaleContinuous
  have hscaledSource : ∀ᶠ other in 𝓝 state,
      Submission.GeodesicFlow.fiberScale I time other ∈ source := by
    apply hscaleContinuous.continuousAt.preimage_mem_nhds
    simpa only [tangentState] using hsource
  have hpairTarget : ∀ᶠ other in 𝓝 state,
      expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time other) ∈ target := by
    apply hpairContinuous.continuousAt.preimage_mem_nhds
    simpa only [tangentState] using htarget
  have hdistanceContinuous : Continuous
      (fun other : TangentBundle I M =>
        dist (expMapEndpointPair (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I time other)).1
          (expMapEndpointPair (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I time other)).2) :=
    continuous_dist.comp hpairContinuous
  have hdistancePos : ∀ᶠ other in 𝓝 state,
      0 < dist (expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time other)).1
        (expMapEndpointPair (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I time other)).2 := by
    refine hdistanceContinuous.continuousAt.preimage_mem_nhds (t := Set.Ioi 0) ?_
    have hdistance : dist
        (expMapEndpointPair (I := I) (M := M) tangentState).1
        (expMapEndpointPair (I := I) (M := M) tangentState).2 = time := by
      exact htangentMinimizing.symm.trans htangentNorm
    exact Ioi_mem_nhds (htimePos.trans_eq hdistance.symm)
  have hcombined : ∀ᶠ other in 𝓝 state,
      Submission.GeodesicFlow.fiberScale I time other ∈ source ∧
      expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time other) ∈ target ∧
      0 < dist (expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time other)).1
        (expMapEndpointPair (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I time other)).2 :=
    hscaledSource.and (hpairTarget.and hdistancePos)
  have hcombinedWithin :
      ∀ᶠ other in 𝓝[unitTangentStateSet (I := I) (M := M)] state,
      Submission.GeodesicFlow.fiberScale I time other ∈ source ∧
      expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time other) ∈ target ∧
      0 < dist (expMapEndpointPair (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I time other)).1
        (expMapEndpointPair (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I time other)).2 :=
    Filter.Eventually.filter_mono inf_le_left hcombined
  filter_upwards [hcombinedWithin, eventually_mem_nhdsWithin] with
      other hotherData hotherUnit
  let otherTangent := Submission.GeodesicFlow.fiberScale I time other
  let otherEndpoint := expMap (I := I) (M := M) other.1 (time • other.2)
  have hpOtherEndpoint : other.1 ≠ otherEndpoint := by
    apply dist_pos.mp
    simpa only [otherTangent, otherEndpoint, expMapEndpointPair,
      Submission.GeodesicFlow.fiberScale] using hotherData.2.2
  obtain ⟨minimizer, hminimizerNorm, hminimizerEndpoint⟩ :=
    exists_minimizing_expMap_vector (I := I) other.1 otherEndpoint hpOtherEndpoint
  let minimizerState : TangentBundle I M := ⟨other.1, minimizer⟩
  have hminimizer :
      IsMinimizingTangentState (I := I) (M := M) minimizerState := by
    dsimp only [IsMinimizingTangentState, minimizerState]
    rw [hminimizerEndpoint]
    exact hminimizerNorm
  have hminimizerBound : ‖minimizerState.2‖ ≤ ‖tangentState.2‖ + 1 := by
    change ‖minimizer‖ ≤ ‖tangentState.2‖ + 1
    rw [hminimizerNorm, htangentNorm]
    have hdistanceLe := dist_geodesic_le_time
      (I := I) (M := M) other.1 other.2 hotherUnit htimePos.le
    rw [← expMap_smul] at hdistanceLe
    change dist other.1 otherEndpoint ≤ time at hdistanceLe
    linarith
  have hminimizerPair :
      expMapEndpointPair (I := I) (M := M) minimizerState =
        expMapEndpointPair (I := I) (M := M) otherTangent := by
    apply Prod.ext
    · rfl
    · exact hminimizerEndpoint
  have hminimizerSource : minimizerState ∈ source := by
    apply hnearbyMinimizers minimizerState hminimizer hminimizerBound
    rw [hminimizerPair]
    exact hotherData.2.1
  have hminimizerEq : minimizerState = otherTangent :=
    hsourceInjective hminimizerSource hotherData.1 hminimizerPair
  have hminimizerVectorEq : minimizer = time • other.2 := by
    exact eq_of_heq (Bundle.TotalSpace.mk.inj hminimizerEq).2
  apply radialMinimizesTo_of_endpointDistance
    (I := I) (M := M) other.1 other.2 hotherUnit htimePos.le
  calc
    dist other.1 (geodesic (I := I) (M := M) other.1 other.2 time) =
        dist other.1 otherEndpoint := by
          dsimp only [otherEndpoint]
          rw [expMap_smul]
    _ = ‖minimizer‖ := hminimizerNorm.symm
    _ = ‖time • other.2‖ := congrArg norm hminimizerVectorEq
    _ = time := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htimePos, hotherUnit, mul_one]

omit [CompleteSpace E] [IsRiemannianManifold I M] in
set_option backward.isDefEq.respectTransparency false in
theorem exists_expMapEndpointPair_injective_nhds
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ∃ source ∈ 𝓝 (⟨p, tangent⟩ : TangentBundle I M),
      Set.InjOn (expMapEndpointPair (I := I) (M := M)) source := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  let modelEquiv : TangentSpace I p ≃L[ℝ] E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toContinuousLinearEquiv
  let centerState : TangentBundle I M := ⟨p, tangent⟩
  let zeroState := Submission.NormalNeighborhood.zeroTangentState I p
  let stateChart := extChartAt I.tangent zeroState
  let centerCoordinate : E × E := stateChart centerState
  let endpoint := expMap (I := I) (M := M) p tangent
  let endpointCoordinate : E := extChartAt I endpoint endpoint
  have hcenterSource : centerState ∈ stateChart.source := by
    dsimp only [stateChart, zeroState, centerState]
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff
      (⟨p, tangent⟩ : TangentBundle I M)
      (Submission.NormalNeighborhood.zeroTangentState I p)).2 (by
        change p ∈ (chartAt H p).source
        exact mem_chart_source H p)
  have hcenterTarget : centerCoordinate ∈ stateChart.target := by
    exact stateChart.map_source hcenterSource
  have hcenterCoordinate : centerCoordinate =
      (extChartAt I p p, modelEquiv tangent) := by
    dsimp only [centerCoordinate, stateChart, centerState, zeroState]
    rw [Submission.GeodesicODE.extChartAt_tangent_apply]
    apply Prod.ext
    · rfl
    · change tangentCoordChange I p p p tangent = tangent
      exact tangentCoordChange_self (mem_extChartAt_source p)
  let stateOf : E × E → TangentBundle I M := stateChart.symm
  have hstateOfCenter : stateOf centerCoordinate = centerState := by
    exact stateChart.left_inv hcenterSource
  have hstateOfContMDiff : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
      stateOf centerCoordinate := by
    exact (contMDiffOn_extChartAt_symm zeroState).contMDiffAt
      ((isOpen_extChartAt_target zeroState).mem_nhds hcenterTarget)
  let coordinateEndpoint : E × E → E := fun coordinate =>
    extChartAt I endpoint
      (totalExpMap (I := I) (M := M) (stateOf coordinate))
  have hcoordinateEndpoint : ContDiffAt ℝ 2 coordinateEndpoint centerCoordinate := by
    have htotal : ContMDiffAt 𝓘(ℝ, E × E) I 2
        (fun coordinate => totalExpMap (I := I) (M := M) (stateOf coordinate))
        centerCoordinate :=
      (totalExpMap_contMDiff_two (I := I) (M := M)).contMDiffAt.comp
        centerCoordinate hstateOfContMDiff
    have htotalCenter : totalExpMap (I := I) (M := M)
        (stateOf centerCoordinate) = endpoint := by
      rw [hstateOfCenter]
      rfl
    have hchartAt : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I endpoint)
        (totalExpMap (I := I) (M := M) (stateOf centerCoordinate)) := by
      rw [htotalCenter]
      exact contMDiffAt_extChartAt
    have hchart := hchartAt.comp centerCoordinate htotal
    change ContDiffAt ℝ 2 coordinateEndpoint centerCoordinate
    exact hchart.contDiffAt
  have hfixedState (fiber : E) :
      stateOf (centerCoordinate.1, fiber) =
        (⟨p, modelEquiv.symm fiber⟩ : TangentBundle I M) := by
    have hbaseCoordinate : centerCoordinate.1 = extChartAt I p p := by
      rw [hcenterCoordinate]
    have hcoordinateTarget : (centerCoordinate.1, fiber) ∈ stateChart.target := by
      apply Submission.SphereTheorem.coordinate_mem_zeroTangentState_target
      rw [hbaseCoordinate]
      exact mem_extChartAt_target p
    have hright := stateChart.right_inv hcoordinateTarget
    let fixedState : TangentBundle I M := ⟨p, modelEquiv.symm fiber⟩
    have hfixedSource : fixedState ∈ stateChart.source := by
      dsimp only [stateChart, zeroState, fixedState]
      rw [extChartAt_source]
      exact (TangentBundle.mem_chart_source_iff fixedState
        (Submission.NormalNeighborhood.zeroTangentState I p)).2 (by
          change p ∈ (chartAt H p).source
          exact mem_chart_source H p)
    have hfixedChart : stateChart fixedState = (centerCoordinate.1, fiber) := by
      dsimp only [stateChart, zeroState, fixedState]
      rw [Submission.GeodesicODE.extChartAt_tangent_apply]
      apply Prod.ext
      · exact hbaseCoordinate.symm
      · change tangentCoordChange I p p p (modelEquiv.symm fiber) = fiber
        rw [tangentCoordChange_self (mem_extChartAt_source p)]
        exact modelEquiv.apply_symm_apply fiber
    rw [← hfixedChart]
    exact stateChart.left_inv hfixedSource
  let coordinateExp : TangentSpace I p → E := fun w =>
    extChartAt I endpoint (expMap (I := I) (M := M) p w)
  have hcoordinateFiber : (fun fiber : E =>
      coordinateEndpoint (centerCoordinate.1, fiber)) =
        fun fiber => coordinateExp (modelEquiv.symm fiber) := by
    funext fiber
    dsimp only [coordinateEndpoint]
    rw [hfixedState]
    rfl

  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp := (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp
      tangent ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘ fun w => expMap (I := I) (M := M) p w) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
      (fun w => expMap (I := I) (M := M) p w) tangent :=
    ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt).mdifferentiableAt
      (by norm_num)
  have hendpointSource : endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (w : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent w =
        Submission.GeodesicODE.modelToTangent I endpoint endpoint (derivative w) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun u => expMap (I := I) (M := M) p u) tangent w
      hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  have hkernel : derivative.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hderivativeInjective
  have hrange : derivative.range = ⊤ :=
    LinearMap.range_eq_top.mpr hderivativeSurjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative hkernel hrange
  let fiberDerivative : E →L[ℝ] E :=
    derivative.comp (modelEquiv.symm : E →L[ℝ] TangentSpace I p)
  let fiberDerivativeEquiv : E ≃L[ℝ] E :=
    derivativeEquiv.trans modelEquiv.symm.symm
  have hfiberDerivativeEquiv :
      (fiberDerivativeEquiv : E →L[ℝ] E) = fiberDerivative := by
    rfl
  have hcoordinateFiberDerivative : HasFDerivAt
      (fun fiber : E => coordinateEndpoint (centerCoordinate.1, fiber))
      fiberDerivative centerCoordinate.2 := by
    have hright := (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt.comp
      (modelEquiv tangent) modelEquiv.symm.hasFDerivAt
    have hcenterSecond : centerCoordinate.2 = modelEquiv tangent := by
      rw [hcenterCoordinate]
    rw [hcoordinateFiber]
    rw [hcenterSecond]
    simpa only [fiberDerivative, Function.comp_def] using hright
  have hinsertionDerivative : HasFDerivAt
      (fun fiber : E => (centerCoordinate.1, fiber))
      (ContinuousLinearMap.inr ℝ E E) centerCoordinate.2 := by
    convert (hasFDerivAt_const centerCoordinate.1 centerCoordinate.2).prodMk
      (hasFDerivAt_id centerCoordinate.2) using 1 <;> ext <;> rfl
  have hcoordinateEndpointDerivative :=
    (hcoordinateEndpoint.differentiableAt (by norm_num)).hasFDerivAt.comp
      centerCoordinate.2 hinsertionDerivative
  have hpartialDerivative :
      (fderiv ℝ coordinateEndpoint centerCoordinate).comp
          (ContinuousLinearMap.inr ℝ E E) = fiberDerivative := by
    exact hcoordinateEndpointDerivative.unique hcoordinateFiberDerivative
  have hpartialInvertible :
      ((fderiv ℝ coordinateEndpoint centerCoordinate).comp
        (ContinuousLinearMap.inr ℝ E E)).IsInvertible := by
    rw [hpartialDerivative, ← hfiberDerivativeEquiv]
    exact ContinuousLinearMap.isInvertible_equiv

  let implicitEquation : (E × E) × E → E := fun data =>
    coordinateEndpoint (data.1.1, data.2) - data.1.2
  let implicitCenter : (E × E) × E :=
    ((centerCoordinate.1, endpointCoordinate), centerCoordinate.2)
  have hcoordinateEndpointCenter :
      coordinateEndpoint centerCoordinate = endpointCoordinate := by
    dsimp only [coordinateEndpoint, endpointCoordinate]
    rw [hstateOfCenter]
    rfl
  have himplicitEquation : ContDiffAt ℝ 2 implicitEquation implicitCenter := by
    have hextract : ContDiffAt ℝ 2
        (fun data : (E × E) × E => (data.1.1, data.2)) implicitCenter := by
      fun_prop
    have hextractCenter :
        (implicitCenter.1.1, implicitCenter.2) = centerCoordinate := by
      dsimp only [implicitCenter]

    have hendpointComp := hcoordinateEndpoint.comp implicitCenter hextract
    have hsub := hendpointComp.sub (show ContDiffAt ℝ 2
      (fun data : (E × E) × E => data.1.2) implicitCenter by fun_prop)
    simpa only [implicitEquation, Function.comp_def] using hsub
  have himplicitInsertion : HasFDerivAt
      (fun fiber : E => (implicitCenter.1, fiber))
      (ContinuousLinearMap.inr ℝ (E × E) E) implicitCenter.2 := by
    convert (hasFDerivAt_const implicitCenter.1 implicitCenter.2).prodMk
      (hasFDerivAt_id implicitCenter.2) using 1 <;> ext <;> rfl
  have himplicitPartial :=
    (himplicitEquation.differentiableAt (by norm_num)).hasFDerivAt.comp
      implicitCenter.2 himplicitInsertion
  have himplicitFiberDerivative : HasFDerivAt
      (fun fiber : E => implicitEquation (implicitCenter.1, fiber))
      fiberDerivative implicitCenter.2 := by
    have hcenterSecond : implicitCenter.2 = centerCoordinate.2 := rfl
    have hraw := hcoordinateFiberDerivative.sub_const endpointCoordinate
    change HasFDerivAt
      (fun fiber : E => coordinateEndpoint (centerCoordinate.1, fiber) - endpointCoordinate)
      fiberDerivative centerCoordinate.2 at hraw
    simpa only [implicitEquation, implicitCenter] using hraw
  have himplicitPartialDerivative :
      (fderiv ℝ implicitEquation implicitCenter).comp
          (ContinuousLinearMap.inr ℝ (E × E) E) = fiberDerivative :=
    himplicitPartial.unique himplicitFiberDerivative
  have himplicitPartialInvertible :
      ((fderiv ℝ implicitEquation implicitCenter).comp
        (ContinuousLinearMap.inr ℝ (E × E) E)).IsInvertible := by
    rw [himplicitPartialDerivative, ← hfiberDerivativeEquiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let implicitFiber : E × E → E :=
    himplicitEquation.implicitFunction (by norm_num) himplicitPartialInvertible
  have himplicitUnique : ∀ᶠ data in 𝓝 implicitCenter,
      implicitEquation data = implicitEquation implicitCenter ↔
        implicitFiber data.1 = data.2 := by
    exact himplicitEquation.eventually_apply_eq_iff_implicitFunction
      (by norm_num) himplicitPartialInvertible

  have himplicitCenterZero : implicitEquation implicitCenter = 0 := by
    dsimp only [implicitEquation, implicitCenter]
    rw [hcoordinateEndpointCenter, sub_self]
  let encoded : TangentBundle I M → (E × E) × E := fun state =>
    (((stateChart state).1,
      extChartAt I endpoint (totalExpMap (I := I) (M := M) state)),
      (stateChart state).2)
  have htotalCenter :
      totalExpMap (I := I) (M := M) centerState = endpoint := rfl
  have hencodedCenter : encoded centerState = implicitCenter := by
    dsimp only [encoded, implicitCenter, centerCoordinate, endpointCoordinate]
    rw [htotalCenter]
  have hstateCoordinateContinuous :
      ContinuousAt (fun state : TangentBundle I M => stateChart state) centerState :=
    (continuousOn_extChartAt zeroState).continuousAt
      ((isOpen_extChartAt_source zeroState).mem_nhds hcenterSource)
  have htotalContinuous : ContinuousAt
      (totalExpMap (I := I) (M := M)) centerState :=
    (totalExpMap_contMDiff_two (I := I) (M := M)).continuous.continuousAt
  have hendpointCoordinateContinuous : ContinuousAt
      (fun state : TangentBundle I M =>
        extChartAt I endpoint (totalExpMap (I := I) (M := M) state)) centerState := by
    have hchartAt : ContinuousAt (extChartAt I endpoint)
        (totalExpMap (I := I) (M := M) centerState) := by
      rw [htotalCenter]
      exact (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).continuousAt
    exact hchartAt.comp htotalContinuous
  have hencodedContinuous : ContinuousAt encoded centerState := by
    exact (hstateCoordinateContinuous.fst.prodMk hendpointCoordinateContinuous).prodMk
      hstateCoordinateContinuous.snd
  have hencodedTendsto : Tendsto encoded (𝓝 centerState) (𝓝 implicitCenter) := by
    rw [← hencodedCenter]
    exact hencodedContinuous
  have hencodedUnique : ∀ᶠ state in 𝓝 centerState,
      implicitEquation (encoded state) = implicitEquation implicitCenter ↔
        implicitFiber (encoded state).1 = (encoded state).2 :=
    hencodedTendsto.eventually himplicitUnique
  let source : Set (TangentBundle I M) := {state |
    state ∈ stateChart.source ∧
      (implicitEquation (encoded state) = implicitEquation implicitCenter ↔
        implicitFiber (encoded state).1 = (encoded state).2)}
  have hsource : source ∈ 𝓝 centerState := by
    filter_upwards [(isOpen_extChartAt_source zeroState).mem_nhds hcenterSource,
      hencodedUnique] with state hstateSource hstateUnique
    exact ⟨hstateSource, hstateUnique⟩
  refine ⟨source, hsource, ?_⟩
  intro first hfirst second hsecond hpairs
  have hbase : first.1 = second.1 := congrArg Prod.fst hpairs
  have hendpoint : totalExpMap (I := I) (M := M) first =
      totalExpMap (I := I) (M := M) second := by
    exact congrArg Prod.snd hpairs
  have hcoordinateBase : (stateChart first).1 = (stateChart second).1 := by
    dsimp only [stateChart, zeroState]
    rw [Submission.GeodesicODE.extChartAt_tangent_apply,
      Submission.GeodesicODE.extChartAt_tangent_apply]
    exact congrArg (extChartAt I p) hbase
  have hcoordinateEndpointEq :
      extChartAt I endpoint (totalExpMap (I := I) (M := M) first) =
        extChartAt I endpoint (totalExpMap (I := I) (M := M) second) :=
    congrArg (extChartAt I endpoint) hendpoint
  have hencodedLeft : (encoded first).1 = (encoded second).1 := by
    dsimp only [encoded]
    exact Prod.ext hcoordinateBase hcoordinateEndpointEq
  have hfirstEquation : implicitEquation (encoded first) = 0 := by
    have hrecover : stateOf (stateChart first) = first :=
      stateChart.left_inv hfirst.1
    dsimp only [implicitEquation, encoded, coordinateEndpoint]
    rw [show ((stateChart first).1, (stateChart first).2) = stateChart first by rfl]
    rw [hrecover, sub_self]
  have hsecondEquation : implicitEquation (encoded second) = 0 := by
    have hrecover : stateOf (stateChart second) = second :=
      stateChart.left_inv hsecond.1
    dsimp only [implicitEquation, encoded, coordinateEndpoint]
    rw [show ((stateChart second).1, (stateChart second).2) = stateChart second by rfl]
    rw [hrecover, sub_self]
  have hfirstFiber : implicitFiber (encoded first).1 = (encoded first).2 :=
    hfirst.2.mp (hfirstEquation.trans himplicitCenterZero.symm)
  have hsecondFiber : implicitFiber (encoded second).1 = (encoded second).2 :=
    hsecond.2.mp (hsecondEquation.trans himplicitCenterZero.symm)
  have hcoordinateFiberEq : (stateChart first).2 = (stateChart second).2 := by
    change (encoded first).2 = (encoded second).2
    calc
      (encoded first).2 = implicitFiber (encoded first).1 := hfirstFiber.symm
      _ = implicitFiber (encoded second).1 := congrArg implicitFiber hencodedLeft
      _ = (encoded second).2 := hsecondFiber
  apply stateChart.injOn hfirst.1 hsecond.1
  exact Prod.ext hcoordinateBase hcoordinateFiberEq

omit [CompleteSpace E] in
theorem eventually_radialMinimizesTo_of_tangentMap_injective
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    {time : ℝ} (htimePos : 0 < time)
    (htimeCut : time < cutTimeState (I := I) (M := M) state)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) state.1 (time • state.2))) :
    ∀ᶠ other in 𝓝[unitTangentStateSet (I := I) (M := M)] state,
      RadialMinimizesTo (I := I) (M := M) other.1 other.2 time := by
  apply eventually_radialMinimizesTo_of_endpointPair_injective
    (I := I) (M := M) state hstate htimePos htimeCut
  rcases state with ⟨p, velocity⟩
  exact exists_expMapEndpointPair_injective_nhds
    (I := I) (M := M) p (time • velocity) hinjective

omit [CompleteSpace E] in
theorem exists_distinct_minimizing_expMap_vector_at_cutTime_of_injective
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p
        (cutTime (I := I) (M := M) p velocity • velocity))) :
    ∃ other : TangentSpace I p,
      IsMinimizingExpMapVector (I := I) (M := M) p other ∧
      expMap (I := I) (M := M) p other =
        expMap (I := I) (M := M) p
          (cutTime (I := I) (M := M) p velocity • velocity) ∧
      other ≠ cutTime (I := I) (M := M) p velocity • velocity := by
  let cut := cutTime (I := I) (M := M) p velocity
  let tangent : TangentSpace I p := cut • velocity
  let endpoint := expMap (I := I) (M := M) p tangent
  have hcutPos : 0 < cut :=
    cutTime_pos (I := I) (M := M) p velocity hvelocity
  have hcutRadial : RadialMinimizesTo (I := I) (M := M) p velocity cut := by
    exact radialMinimizesTo_cutTime (I := I) (M := M) p velocity hvelocity
  have hendpointDistance : dist p endpoint = cut := by
    have hdistance := hcutRadial.2 cut ⟨hcutPos.le, le_rfl⟩
    dsimp only [endpoint, tangent]
    rw [expMap_smul]
    exact hdistance
  have htangentNorm : ‖tangent‖ = cut := by
    dsimp only [tangent]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcutPos, hvelocity, mul_one]
  have htangentMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) p tangent := by
    unfold IsMinimizingExpMapVector
    exact htangentNorm.trans hendpointDistance.symm
  by_contra hnotExists
  have hunique : ∀ other : TangentSpace I p,
      IsMinimizingExpMapVector (I := I) (M := M) p other →
      expMap (I := I) (M := M) p other = endpoint →
      other = tangent := by
    intro other hotherMin hotherEndpoint
    by_contra hotherNe
    apply hnotExists
    exact ⟨other, hotherMin, hotherEndpoint, hotherNe⟩
  obtain ⟨source, hsource, hsourceInjective⟩ :=
    exists_expMap_injective_nhds_of_tangentMap_injective
      (I := I) (M := M) p tangent hinjective
  obtain ⟨target, htarget, hnearbyMinimizers⟩ :=
    exists_nhds_minimizingExpMapVector_subset_source
      (I := I) (M := M) p tangent hsource hunique
  let curve := geodesic (I := I) (M := M) p velocity
  let distanceAlong : ℝ → ℝ := fun time => dist p (curve time)
  have hcurveContinuous : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have htargetTimes : curve ⁻¹' target ∈ 𝓝 cut := by
    apply hcurveContinuous.continuousAt.preimage_mem_nhds
    have hcurveCut : curve cut = endpoint := by
      dsimp only [curve, endpoint, tangent]
      rw [← expMap_smul]
    rw [hcurveCut]
    exact htarget
  have hscaledTimes : (fun time : ℝ => time • velocity) ⁻¹' source ∈ 𝓝 cut := by
    have hscaledContinuous : Continuous (fun time : ℝ => time • velocity) :=
      continuous_id.smul continuous_const
    apply hscaledContinuous.continuousAt.preimage_mem_nhds
    simpa only [tangent] using hsource
  have hdistanceContinuous : Continuous distanceAlong :=
    continuous_const.dist hcurveContinuous
  have hdistanceOpen : IsOpen {time | cut / 2 < distanceAlong time} :=
    isOpen_lt continuous_const hdistanceContinuous
  have hcutDistance : cut ∈ {time | cut / 2 < distanceAlong time} := by
    change cut / 2 < dist p (curve cut)
    change cut / 2 < dist p
      (geodesic (I := I) (M := M) p velocity cut)
    rw [show dist p (geodesic (I := I) (M := M) p velocity cut) = cut by
      exact hcutRadial.2 cut ⟨hcutPos.le, le_rfl⟩]
    linarith
  have hdistanceTimes : {time | cut / 2 < distanceAlong time} ∈ 𝓝 cut :=
    hdistanceOpen.mem_nhds hcutDistance
  have hcombined : curve ⁻¹' target ∩
      (fun time : ℝ => time • velocity) ⁻¹' source ∩
      {time | cut / 2 < distanceAlong time} ∈ 𝓝 cut :=
    Filter.inter_mem (Filter.inter_mem htargetTimes hscaledTimes) hdistanceTimes
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp hcombined
  let increment := min radius 1 / 2
  let next := cut + increment
  have hincrementPos : 0 < increment := by
    dsimp only [increment]
    exact div_pos (lt_min hradius zero_lt_one) (by norm_num)
  have hincrementLtRadius : increment < radius := by
    dsimp only [increment]
    have hminPos : 0 < min radius 1 := lt_min hradius zero_lt_one
    have hhalfLt : min radius 1 / 2 < min radius 1 := by linarith
    exact hhalfLt.trans_le (min_le_left radius 1)
  have hnextBall : next ∈ Metric.ball cut radius := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [next]
    rw [add_sub_cancel_left, abs_of_pos hincrementPos]
    exact hincrementLtRadius
  have hnextCombined := hball hnextBall
  have hnextTarget : curve next ∈ target := hnextCombined.1.1
  have hnextScaledSource : next • velocity ∈ source := hnextCombined.1.2
  have hnextDistancePos : 0 < distanceAlong next :=
    (half_pos hcutPos).trans hnextCombined.2
  have hpNext : p ≠ curve next := by
    intro hequal
    have : distanceAlong next = 0 := by
      dsimp only [distanceAlong]
      rw [hequal, dist_self]
    linarith
  obtain ⟨other, hotherNorm, hotherEndpoint⟩ :=
    exists_minimizing_expMap_vector (I := I) p (curve next) hpNext
  have hotherMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) p other := by
    unfold IsMinimizingExpMapVector
    rw [hotherEndpoint]
    exact hotherNorm
  have hnextPos : 0 < next := by
    dsimp only [next]
    linarith
  have hnextLt : next < cut + 1 := by
    dsimp only [next, increment]
    have hminLe : min radius 1 ≤ 1 := min_le_right radius 1
    linarith
  have hotherBound : ‖other‖ ≤ ‖tangent‖ + 1 := by
    rw [hotherNorm, htangentNorm]
    exact (dist_geodesic_le_time
      (I := I) (M := M) p velocity hvelocity hnextPos.le).trans hnextLt.le
  have hotherSource : other ∈ source := by
    apply hnearbyMinimizers other hotherMinimizing hotherBound
    rw [hotherEndpoint]
    exact hnextTarget
  have hotherEqScaled : other = next • velocity := by
    apply hsourceInjective hotherSource hnextScaledSource
    change expMap (I := I) (M := M) p other =
      expMap (I := I) (M := M) p (next • velocity)
    rw [hotherEndpoint, expMap_smul]
  have hnextEndpointDistance : dist p (curve next) = next := by
    calc
      dist p (curve next) = ‖other‖ := hotherNorm.symm
      _ = ‖next • velocity‖ := congrArg norm hotherEqScaled
      _ = next := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnextPos, hvelocity, mul_one]
  have hnextRadial := radialMinimizesTo_of_endpointDistance
    (I := I) (M := M) p velocity hvelocity hnextPos.le hnextEndpointDistance
  have hnextLeCut := (radialMinimizesTo_iff_le_cutTime
    (I := I) (M := M) p velocity hvelocity hnextPos.le).mp hnextRadial
  change next ≤ cut at hnextLeCut
  dsimp only [next] at hnextLeCut
  linarith

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem geodesic_two_eq_of_opposite_terminalVelocities
    (p q : M) (first second : TangentSpace I p)
    (hfirstEndpoint : expMap (I := I) (M := M) p first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) p second = q)
    (hterminal :
      ((hfirstEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) (1 : ℝ))) : TangentSpace I q) =
      -((hsecondEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) (1 : ℝ))) : TangentSpace I q)) :
    geodesic (I := I) (M := M) p first 2 = p := by
  let firstInitial : TangentBundle I M := ⟨p, first⟩
  let secondInitial : TangentBundle I M := ⟨p, second⟩
  let firstEndpointState :=
    globalGeodesicOrbit (I := I) (M := M) firstInitial 1
  let secondEndpointState :=
    globalGeodesicOrbit (I := I) (M := M) secondInitial 1
  have hfirstBase : firstEndpointState.1 = q := by
    simpa only [firstEndpointState, firstInitial, expMap, geodesic] using hfirstEndpoint
  have hsecondBase : secondEndpointState.1 = q := by
    simpa only [secondEndpointState, secondInitial, expMap, geodesic] using hsecondEndpoint
  have hfirstVelocity : firstEndpointState.2 =
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) 1 := by
    change (globalGeodesicOrbit (I := I) (M := M) firstInitial 1).2 =
      curveVelocity (I := I)
        (fun time => (globalGeodesicOrbit (I := I) (M := M) firstInitial time).1) 1
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) firstInitial 1
  have hsecondVelocity : secondEndpointState.2 =
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) 1 := by
    change (globalGeodesicOrbit (I := I) (M := M) secondInitial 1).2 =
      curveVelocity (I := I)
        (fun time => (globalGeodesicOrbit (I := I) (M := M) secondInitial time).1) 1
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) secondInitial 1
  have hterminalState :
      hfirstBase ▸ firstEndpointState.2 =
        -(hsecondBase ▸ secondEndpointState.2) := by
    rw [hfirstVelocity, hsecondVelocity]
    exact hterminal
  have hendpointState : firstEndpointState =
      Submission.GeodesicFlow.fiberScale I (-1) secondEndpointState := by
    apply Bundle.TotalSpace.ext
    · exact hfirstBase.trans hsecondBase.symm
    · have hfirstHEq : firstEndpointState.2 ≍ hfirstBase ▸ firstEndpointState.2 :=
        (eqRec_heq hfirstBase firstEndpointState.2).symm
      have hterminalHEq :
          (hfirstBase ▸ firstEndpointState.2) ≍
            -(hsecondBase ▸ secondEndpointState.2) :=
        heq_of_eq hterminalState
      have hnegTransport :
          -(hsecondBase ▸ secondEndpointState.2) =
            hsecondBase ▸ (-secondEndpointState.2) := by
        cases hsecondBase
        rfl
      have hsecondHEq :
          -(hsecondBase ▸ secondEndpointState.2) ≍ -secondEndpointState.2 :=
        (heq_of_eq hnegTransport).trans
          (eqRec_heq hsecondBase (-secondEndpointState.2))
      simpa only [Submission.GeodesicFlow.fiberScale, neg_one_smul] using
        hfirstHEq.trans (hterminalHEq.trans hsecondHEq)
  change (globalGeodesicOrbit (I := I) (M := M) firstInitial 2).1 = p
  calc
    (globalGeodesicOrbit (I := I) (M := M) firstInitial 2).1 =
        (globalGeodesicOrbit (I := I) (M := M) firstEndpointState 1).1 := by
      simpa only [firstEndpointState, one_add_one_eq_two] using congrArg Bundle.TotalSpace.proj
        (globalGeodesicOrbit_add (I := I) (M := M) firstInitial 1 1).symm
    _ = (globalGeodesicOrbit (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I (-1) secondEndpointState) 1).1 := by
      rw [hendpointState]
    _ = (Submission.GeodesicFlow.fiberScale I (-1)
        (globalGeodesicOrbit (I := I) (M := M) secondEndpointState (-1))).1 := by
      simpa only [one_mul] using congrArg Bundle.TotalSpace.proj
        (globalGeodesicOrbit_scale (I := I) (M := M) secondEndpointState (-1) 1)
    _ = (Submission.GeodesicFlow.fiberScale I (-1)
        (globalGeodesicOrbit (I := I) (M := M) secondInitial 0)).1 := by
      rw [globalGeodesicOrbit_add]
      norm_num
    _ = p := by
      rw [globalGeodesicOrbit_initial]
      rfl

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem globalGeodesicOrbit_two_eq_of_opposite_initial_and_terminal_velocities
    (p q : M) (first second : TangentSpace I p)
    (hsecond : second = -first)
    (hfirstEndpoint : expMap (I := I) (M := M) p first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) p second = q)
    (hterminal :
      ((hfirstEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) (1 : ℝ))) : TangentSpace I q) =
      -((hsecondEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) (1 : ℝ))) : TangentSpace I q)) :
    globalGeodesicOrbit (I := I) (M := M)
        (⟨p, first⟩ : TangentBundle I M) 2 =
      (⟨p, first⟩ : TangentBundle I M) := by
  let firstInitial : TangentBundle I M := ⟨p, first⟩
  let secondInitial : TangentBundle I M := ⟨p, second⟩
  let firstEndpointState :=
    globalGeodesicOrbit (I := I) (M := M) firstInitial 1
  let secondEndpointState :=
    globalGeodesicOrbit (I := I) (M := M) secondInitial 1
  have hfirstBase : firstEndpointState.1 = q := by
    simpa only [firstEndpointState, firstInitial, expMap, geodesic] using
      hfirstEndpoint
  have hsecondBase : secondEndpointState.1 = q := by
    simpa only [secondEndpointState, secondInitial, expMap, geodesic] using
      hsecondEndpoint
  have hfirstVelocity : firstEndpointState.2 =
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) 1 := by
    change (globalGeodesicOrbit (I := I) (M := M) firstInitial 1).2 =
      curveVelocity (I := I)
        (fun time =>
          (globalGeodesicOrbit (I := I) (M := M) firstInitial time).1) 1
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) firstInitial 1
  have hsecondVelocity : secondEndpointState.2 =
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) 1 := by
    change (globalGeodesicOrbit (I := I) (M := M) secondInitial 1).2 =
      curveVelocity (I := I)
        (fun time =>
          (globalGeodesicOrbit (I := I) (M := M) secondInitial time).1) 1
    exact globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) secondInitial 1
  have hterminalState :
      hfirstBase ▸ firstEndpointState.2 =
        -(hsecondBase ▸ secondEndpointState.2) := by
    rw [hfirstVelocity, hsecondVelocity]
    exact hterminal
  have hendpointState : firstEndpointState =
      Submission.GeodesicFlow.fiberScale I (-1) secondEndpointState := by
    apply Bundle.TotalSpace.ext
    · exact hfirstBase.trans hsecondBase.symm
    · have hfirstHEq : firstEndpointState.2 ≍
          hfirstBase ▸ firstEndpointState.2 :=
        (eqRec_heq hfirstBase firstEndpointState.2).symm
      have hterminalHEq :
          (hfirstBase ▸ firstEndpointState.2) ≍
            -(hsecondBase ▸ secondEndpointState.2) :=
        heq_of_eq hterminalState
      have hnegTransport :
          -(hsecondBase ▸ secondEndpointState.2) =
            hsecondBase ▸ (-secondEndpointState.2) := by
        cases hsecondBase
        rfl
      have hsecondHEq :
          -(hsecondBase ▸ secondEndpointState.2) ≍
            -secondEndpointState.2 :=
        (heq_of_eq hnegTransport).trans
          (eqRec_heq hsecondBase (-secondEndpointState.2))
      simpa only [Submission.GeodesicFlow.fiberScale, neg_one_smul] using
        hfirstHEq.trans (hterminalHEq.trans hsecondHEq)
  change globalGeodesicOrbit (I := I) (M := M) firstInitial 2 = firstInitial
  calc
    globalGeodesicOrbit (I := I) (M := M) firstInitial 2 =
        globalGeodesicOrbit (I := I) (M := M) firstEndpointState 1 := by
      simpa only [firstEndpointState, one_add_one_eq_two] using
        (globalGeodesicOrbit_add
          (I := I) (M := M) firstInitial 1 1).symm
    _ = globalGeodesicOrbit (I := I) (M := M)
        (Submission.GeodesicFlow.fiberScale I (-1) secondEndpointState)
        1 := by
      rw [hendpointState]
    _ = Submission.GeodesicFlow.fiberScale I (-1)
        (globalGeodesicOrbit (I := I) (M := M)
          secondEndpointState (-1)) := by
      simpa only [one_mul] using
        globalGeodesicOrbit_scale
          (I := I) (M := M) secondEndpointState (-1) 1
    _ = Submission.GeodesicFlow.fiberScale I (-1)
        (globalGeodesicOrbit (I := I) (M := M)
          secondInitial 0) := by
      rw [globalGeodesicOrbit_add]
      norm_num
    _ = Submission.GeodesicFlow.fiberScale I (-1) secondInitial := by
      rw [globalGeodesicOrbit_initial]
    _ = firstInitial := by
      apply Bundle.TotalSpace.ext
      · rfl
      · simpa only [secondInitial, firstInitial,
          Submission.GeodesicFlow.fiberScale, neg_one_smul, hsecond,
          neg_neg] using (HEq.rfl : first ≍ first)

noncomputable def IsClosedGeodesicLoop
    (curve : ℝ → M) (period length : ℝ) : Prop :=
  IsGlobalGeodesic (I := I) (M := M) curve ∧
    0 < period ∧ 0 < length ∧ curve 0 = curve period ∧
    Manifold.pathELength I curve 0 period = ENNReal.ofReal length

noncomputable def HasNoClosedGeodesicLoopBelowPi : Prop :=
  ∀ (curve : ℝ → M) (period length : ℝ),
    IsClosedGeodesicLoop (I := I) (M := M) curve period length →
    length < Real.pi → False

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_closedGeodesicLoop_nullHomotopy [SimplyConnectedSpace M]
    {curve : ℝ → M} {period length : ℝ}
    (hloop : IsClosedGeodesicLoop (I := I) (M := M) curve period length) :
    ∃ loopPath : Path (curve 0) (curve 0),
      (∀ time, loopPath time = curve (period * (time : ℝ))) ∧
        loopPath.Homotopic (Path.refl (curve 0)) := by
  obtain ⟨p, velocity, hcurve⟩ := hloop.1
  have hcurveContinuous : Continuous curve := by
    rw [hcurve]
    exact geodesic_continuous (I := I) (M := M) p velocity
  let loopPath : Path (curve 0) (curve 0) :=
    { toFun := fun time => curve (period * (time : ℝ))
      continuous_toFun :=
        hcurveContinuous.comp (continuous_const.mul continuous_subtype_val)
      source' := by simp
      target' := by
        change curve (period * 1) = curve 0
        rw [mul_one]
        exact hloop.2.2.2.1.symm }
  refine ⟨loopPath, fun _ => rfl, ?_⟩
  exact SimplyConnectedSpace.paths_homotopic loopPath (Path.refl (curve 0))

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_closedGeodesicLoop_fillingSweep [SimplyConnectedSpace M]
    {curve : ℝ → M} {period length : ℝ}
    (hloop : IsClosedGeodesicLoop (I := I) (M := M) curve period length) :
    ∃ sweep : unitInterval × unitInterval → M,
      Continuous sweep ∧
      (∀ parameter, sweep (parameter, 0) = curve 0) ∧
      (∀ parameter, sweep (parameter, 1) = curve 0) ∧
      (∀ time, sweep (0, time) = curve (period * (time : ℝ))) ∧
      ∀ time, sweep (1, time) = curve 0 := by
  obtain ⟨loopPath, hloopPath, hsweep⟩ :=
    exists_closedGeodesicLoop_nullHomotopy (I := I) hloop
  let sweep := Classical.choice hsweep
  refine ⟨sweep, sweep.continuous, ?_, ?_, ?_, ?_⟩
  · exact fun parameter => Path.Homotopy.source sweep parameter
  · exact fun parameter => Path.Homotopy.target sweep parameter
  · intro time
    rw [show sweep (0, time) = loopPath time by simp]
    exact hloopPath time
  · intro time
    simp [sweep]

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem exists_closedGeodesicLoop_fillingSweep_maximalWidth
    [SimplyConnectedSpace M]
    {curve : ℝ → M} {period length : ℝ}
    (hloop : IsClosedGeodesicLoop (I := I) (M := M) curve period length) :
    ∃ sweep : unitInterval × unitInterval → M,
      Continuous sweep ∧
      (∀ parameter, sweep (parameter, 0) = curve 0) ∧
      (∀ parameter, sweep (parameter, 1) = curve 0) ∧
      (∀ time, sweep (0, time) = curve (period * (time : ℝ))) ∧
      (∀ time, sweep (1, time) = curve 0) ∧
      ∃ maximum : unitInterval × unitInterval,
        ∀ parameter,
          dist (curve 0) (sweep parameter) ≤ dist (curve 0) (sweep maximum) := by
  obtain ⟨sweep, hsweep, hsource, htarget, hzero, hone⟩ :=
    exists_closedGeodesicLoop_fillingSweep (I := I) hloop
  let width : unitInterval × unitInterval → ℝ := fun parameter =>
    dist (curve 0) (sweep parameter)
  have hwidth : Continuous width := continuous_const.dist hsweep
  obtain ⟨maximum, _, hmaximum⟩ :=
    isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set (unitInterval × unitInterval)).Nonempty)
      hwidth.continuousOn
  exact ⟨sweep, hsweep, hsource, htarget, hzero, hone, maximum,
    fun parameter => hmaximum (Set.mem_univ parameter)⟩

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem not_isClosedGeodesicLoop_const
    (p : M) (period length : ℝ) :
    ¬IsClosedGeodesicLoop (I := I) (M := M) (fun _ : ℝ => p) period length := by
  rintro ⟨_, _, hlength, _, hpathLength⟩
  have hzero : Manifold.pathELength I (fun _ : ℝ => p) 0 period = 0 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    simp
  rw [hzero] at hpathLength
  exact (ENNReal.ofReal_pos.mpr hlength).ne' hpathLength.symm

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem geodesic_pathELength_zero_two_eq
    (p : M) (velocity : TangentSpace I p) (radius : ℝ)
    (hvelocity : ‖velocity‖ = radius) :
    Manifold.pathELength I (geodesic (I := I) (M := M) p velocity) 0 2 =
      ENNReal.ofReal (2 * radius) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    (∫⁻ current in Icc (0 : ℝ) 2,
        ‖mfderiv 𝓘(ℝ, ℝ) I
          (geodesic (I := I) (M := M) p velocity) current 1‖ₑ) =
        (∫⁻ _current in Icc (0 : ℝ) 2, ENNReal.ofReal radius) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro current _
      change ‖mfderiv 𝓘(ℝ, ℝ) I
        (geodesic (I := I) (M := M) p velocity) current 1‖ₑ =
          ENNReal.ofReal radius
      rw [← ofReal_norm,
        geodesic_mfderiv_one_norm (I := I) (M := M) p velocity current,
        hvelocity]
    _ = ENNReal.ofReal (2 * radius) := by
      rw [setLIntegral_const, Real.volume_Icc]
      norm_num
      exact mul_comm _ _

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem isClosedGeodesicLoop_of_opposite_terminalVelocities
    (p q : M) (first second : TangentSpace I p) (radius : ℝ)
    (hradius : 0 < radius)
    (hfirstNorm : ‖first‖ = radius)
    (hfirstEndpoint : expMap (I := I) (M := M) p first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) p second = q)
    (hterminal :
      ((hfirstEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p first) (1 : ℝ))) : TangentSpace I q) =
      -((hsecondEndpoint ▸ (curveVelocity (I := I)
        (geodesic (I := I) (M := M) p second) (1 : ℝ))) : TangentSpace I q)) :
    IsClosedGeodesicLoop (I := I) (M := M)
      (geodesic (I := I) (M := M) p first) 2 (2 * radius) := by
  have hreturn := geodesic_two_eq_of_opposite_terminalVelocities
    (I := I) (M := M) p q first second hfirstEndpoint hsecondEndpoint hterminal
  refine ⟨⟨p, first, rfl⟩, by norm_num, mul_pos (by norm_num) hradius, ?_,
    geodesic_pathELength_zero_two_eq
      (I := I) (M := M) p first radius hfirstNorm⟩
  change (globalGeodesicOrbit (I := I) (M := M)
      (⟨p, first⟩ : TangentBundle I M) 0).1 =
    geodesic (I := I) (M := M) p first 2
  rw [globalGeodesicOrbit_initial, hreturn]

set_option maxHeartbeats 3000000 in
theorem radiallyConjugate_or_closedGeodesicLoop_at_cutTime
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    (hballInjective : Set.InjOn
      (fun tangent => expMap (I := I) (M := M) p tangent)
      (Metric.ball (0 : TangentSpace I p)
        (cutTime (I := I) (M := M) p velocity))) :
    (∃ otherVelocity : TangentSpace I p,
        ‖otherVelocity‖ = 1 ∧
        expMap (I := I) (M := M) p
            (cutTime (I := I) (M := M) p velocity • otherVelocity) =
          expMap (I := I) (M := M) p
            (cutTime (I := I) (M := M) p velocity • velocity) ∧
        IsRadiallyConjugate (I := I) (M := M) cov htor p otherVelocity
          (cutTime (I := I) (M := M) p velocity)) ∨
      IsClosedGeodesicLoop (I := I) (M := M)
        (geodesic (I := I) (M := M) p
          (cutTime (I := I) (M := M) p velocity • velocity))
        2 (2 * cutTime (I := I) (M := M) p velocity) := by
  let cut := cutTime (I := I) (M := M) p velocity
  let first : TangentSpace I p := cut • velocity
  let endpoint := expMap (I := I) (M := M) p first
  have hcutPos : 0 < cut := cutTime_pos (I := I) (M := M) p velocity hvelocity
  have hfirstNorm : ‖first‖ = cut := by
    dsimp only [first]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcutPos, hvelocity, mul_one]
  have hcutRadial : RadialMinimizesTo (I := I) (M := M) p velocity cut :=
    radialMinimizesTo_cutTime (I := I) (M := M) p velocity hvelocity
  have hendpointDistance : dist p endpoint = cut := by
    have hdistance := hcutRadial.2 cut ⟨hcutPos.le, le_rfl⟩
    dsimp only [endpoint, first]
    rw [expMap_smul]
    exact hdistance
  by_cases hfirstInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p first)
  · obtain ⟨other, hotherMinimizing, hotherEndpoint, hotherNe⟩ :=
      exists_distinct_minimizing_expMap_vector_at_cutTime_of_injective
        (I := I) (M := M) p velocity hvelocity hfirstInjective
    have hotherNorm : ‖other‖ = cut := by
      unfold IsMinimizingExpMapVector at hotherMinimizing
      rw [hotherEndpoint] at hotherMinimizing
      exact hotherMinimizing.trans hendpointDistance
    let otherVelocity : TangentSpace I p := cut⁻¹ • other
    have hotherVelocityNorm : ‖otherVelocity‖ = 1 := by
      dsimp only [otherVelocity]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcutPos),
        hotherNorm, inv_mul_cancel₀ hcutPos.ne']
    have hscaleOther : cut • otherVelocity = other := by
      dsimp only [otherVelocity]
      exact smul_inv_smul₀ hcutPos.ne' other
    by_cases hotherInjective : Function.Injective
        (expMapTangentMap (I := I) (M := M) p other)
    · have hterminal := terminalVelocities_eq_neg_of_expMap_injective_ball
        (I := I) (M := M) cov htor hmet p endpoint first other cut hcutPos
          hfirstNorm hotherNorm rfl hotherEndpoint hotherNe.symm
          hfirstInjective hotherInjective hballInjective
      right
      change IsClosedGeodesicLoop (I := I) (M := M)
        (geodesic (I := I) (M := M) p first) 2 (2 * cut)
      exact isClosedGeodesicLoop_of_opposite_terminalVelocities
        (I := I) (M := M) p endpoint first other cut hcutPos hfirstNorm rfl
          hotherEndpoint hterminal
    · left
      refine ⟨otherVelocity, hotherVelocityNorm, ?_, ?_⟩
      · rw [hscaleOther]
        exact hotherEndpoint
      · apply isRadiallyConjugate_of_not_expMapTangentMap_injective
          (I := I) (M := M) cov htor hmet p otherVelocity hcutPos
        rwa [hscaleOther]
  · left
    refine ⟨velocity, hvelocity, rfl, ?_⟩
    exact isRadiallyConjugate_of_not_expMapTangentMap_injective
      (I := I) (M := M) cov htor hmet p velocity hcutPos hfirstInjective

omit [CompleteSpace E] in
theorem upperSemicontinuousOn_cutTimeState :
    UpperSemicontinuousOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) := by
  rw [upperSemicontinuousOn_iff]
  intro state hstate
  rw [upperSemicontinuousWithinAt_iff]
  intro upper hcutUpper
  let time := (cutTimeState (I := I) (M := M) state + upper) / 2
  have hcutTime : cutTimeState (I := I) (M := M) state < time := by
    dsimp only [time]
    linarith
  have htimeUpper : time < upper := by
    dsimp only [time]
    linarith
  have hcutPos : 0 < cutTimeState (I := I) (M := M) state :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have htimePos : 0 < time := hcutPos.trans hcutTime
  have hnotMinimizes :
      ¬ RadialMinimizesTo (I := I) (M := M) state.1 state.2 time := by
    intro hminimizes
    have htimeLe := (radialMinimizesTo_iff_le_cutTime
      (I := I) (M := M) state.1 state.2 hstate htimePos.le).mp hminimizes
    exact (not_le_of_gt hcutTime) htimeLe
  have hnotAll : ¬ ∀ current ∈ Icc (0 : ℝ) time,
      dist state.1
        (geodesic (I := I) (M := M) state.1 state.2 current) = current := by
    intro hall
    exact hnotMinimizes ⟨htimePos.le, hall⟩
  rw [Classical.not_forall] at hnotAll
  obtain ⟨current, hnotCurrent⟩ := hnotAll
  rw [Classical.not_imp] at hnotCurrent
  obtain ⟨hcurrent, hdistanceNe⟩ := hnotCurrent
  have hdistanceLt :
      dist state.1
        (geodesic (I := I) (M := M) state.1 state.2 current) < current :=
    lt_of_le_of_ne
      (dist_geodesic_le_time
        (I := I) (M := M) state.1 state.2 hstate hcurrent.1)
      hdistanceNe
  have hbaseContinuous :
      ContinuousAt (fun other : TangentBundle I M => other.1) state :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt
  have horbitContinuous : ContinuousAt
      (fun other : TangentBundle I M =>
        globalGeodesicOrbit (I := I) (M := M) other current) state :=
    (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) state current).continuousAt
  have hendpointContinuous : ContinuousAt
      (fun other : TangentBundle I M =>
        (globalGeodesicOrbit (I := I) (M := M) other current).1) state := by
    simpa only [Function.comp_def] using
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
        horbitContinuous
  have hdistanceContinuous : ContinuousAt
      (fun other : TangentBundle I M =>
        dist other.1
          (globalGeodesicOrbit (I := I) (M := M) other current).1) state := by
    simpa only [Function.comp_def] using continuous_dist.continuousAt.comp
      (hbaseContinuous.prodMk hendpointContinuous)
  have heventualDefect : ∀ᶠ other : TangentBundle I M in 𝓝 state,
      dist other.1
        (globalGeodesicOrbit (I := I) (M := M) other current).1 < current := by
    apply hdistanceContinuous.eventually_lt continuousAt_const
    simpa only [geodesic] using hdistanceLt
  have heventualDefectWithin :
      ∀ᶠ other : TangentBundle I M in
        𝓝[unitTangentStateSet (I := I) (M := M)] state,
      dist other.1
        (globalGeodesicOrbit (I := I) (M := M) other current).1 < current :=
    Filter.Eventually.filter_mono inf_le_left heventualDefect
  filter_upwards [heventualDefectWithin, eventually_mem_nhdsWithin] with
      other hdefect hother
  have hnotOther :
      ¬ RadialMinimizesTo (I := I) (M := M) other.1 other.2 current := by
    intro hminimizes
    have heq := hminimizes.2 current ⟨hcurrent.1, le_rfl⟩
    change dist other.1
      (globalGeodesicOrbit (I := I) (M := M) other current).1 = current at heq
    exact (ne_of_lt hdefect) heq
  have hnotCurrentLe :
      ¬ current ≤ cutTimeState (I := I) (M := M) other := by
    intro hcurrentLe
    apply hnotOther
    exact (radialMinimizesTo_iff_le_cutTime
      (I := I) (M := M) other.1 other.2 hother hcurrent.1).mpr hcurrentLe
  have hotherCutCurrent :
      cutTimeState (I := I) (M := M) other < current :=
    lt_of_not_ge hnotCurrentLe
  exact hotherCutCurrent.trans_le hcurrent.2 |>.trans htimeUpper

omit [CompleteSpace E] in
theorem lowerSemicontinuousOn_cutTimeState_of_preCut_stable
    (hstable : ∀ state ∈ unitTangentStateSet (I := I) (M := M),
      ∀ time ∈ Ioo 0 (cutTimeState (I := I) (M := M) state),
        ∀ᶠ other in 𝓝[unitTangentStateSet (I := I) (M := M)] state,
          RadialMinimizesTo (I := I) (M := M) other.1 other.2 time) :
    LowerSemicontinuousOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) := by
  rw [lowerSemicontinuousOn_iff]
  intro state hstate
  rw [lowerSemicontinuousWithinAt_iff]
  intro lower hlower
  by_cases hlowerNeg : lower < 0
  · filter_upwards [eventually_mem_nhdsWithin] with other hother
    exact hlowerNeg.trans
      (cutTime_pos (I := I) (M := M) other.1 other.2 hother)
  · let time := (lower + cutTimeState (I := I) (M := M) state) / 2
    have hlowerTime : lower < time := by
      dsimp only [time]
      linarith
    have htimeCut : time < cutTimeState (I := I) (M := M) state := by
      dsimp only [time]
      linarith
    have htimePos : 0 < time := lt_of_le_of_lt (le_of_not_gt hlowerNeg) hlowerTime
    filter_upwards [hstable state hstate time ⟨htimePos, htimeCut⟩,
      eventually_mem_nhdsWithin] with other hminimizes hother
    have htimeLe := (radialMinimizesTo_iff_le_cutTime
      (I := I) (M := M) other.1 other.2 hother htimePos.le).mp hminimizes
    change time ≤ cutTimeState (I := I) (M := M) other at htimeLe
    exact hlowerTime.trans_le htimeLe

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem geodesic_curveVelocity_norm
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    ‖curveVelocity (I := I)
      (geodesic (I := I) (M := M) p velocity) time‖ = ‖velocity‖ := by
  let initial : TangentBundle I M := ⟨p, velocity⟩
  have hvelocity := globalGeodesicOrbit_snd_eq_curveVelocity
    (I := I) (M := M) initial time
  calc
    ‖curveVelocity (I := I)
        (geodesic (I := I) (M := M) p velocity) time‖ =
        ‖(globalGeodesicOrbit (I := I) (M := M) initial time).2‖ := by
      exact congrArg norm hvelocity.symm
    _ = ‖velocity‖ := globalGeodesicOrbit_snd_norm
      (I := I) (M := M) initial time

omit [IsRiemannianManifold I M] in
theorem expMapTangentMap_injective_of_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    (time : ℝ) (htimePos : 0 < time) (htimeLt : time < Real.pi / 2) :
    Function.Injective
      (expMapTangentMap (I := I) (M := M) p (time • velocity)) := by
  by_contra hsingular
  have hconjugate := isRadiallyConjugate_of_not_expMapTangentMap_injective
    (I := I) (M := M) cov htor hmet p velocity htimePos hsingular
  let curve := geodesic (I := I) (M := M) p velocity
  have hnoConjugate := hasNoConjugateTimesOn_Ioo_pi_div_two
    (I := I) (M := M) cov htor hmet hpinch curve 0
      ⟨p, velocity, rfl⟩
      (geodesic_continuous (I := I) (M := M) p velocity)
      (geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p velocity)
      (geodesic_curveVelocity_isParallelAlong (I := I) (M := M) p velocity)
      (fun current => by
        exact (geodesic_curveVelocity_norm
          (I := I) (M := M) p velocity current).trans hvelocity)
  exact hnoConjugate time ⟨htimePos, by simpa only [zero_add] using htimeLt⟩ hconjugate

theorem lowerSemicontinuousOn_min_cutTimeState_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    LowerSemicontinuousOn
      (fun state => min (cutTimeState (I := I) (M := M) state) (Real.pi / 2))
      (unitTangentStateSet (I := I) (M := M)) := by
  rw [lowerSemicontinuousOn_iff]
  intro state hstate
  rw [lowerSemicontinuousWithinAt_iff]
  intro lower hlower
  by_cases hlowerNeg : lower < 0
  · filter_upwards [eventually_mem_nhdsWithin] with other hother
    have hcutPos := cutTime_pos (I := I) (M := M) other.1 other.2 hother
    have hpiPos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    exact hlowerNeg.trans (lt_min hcutPos hpiPos)
  · let truncated := min (cutTimeState (I := I) (M := M) state) (Real.pi / 2)
    let time := (lower + truncated) / 2
    have hlowerTime : lower < time := by
      dsimp only [time]
      linarith
    have htimeTruncated : time < truncated := by
      dsimp only [time]
      linarith
    have htimePos : 0 < time := lt_of_le_of_lt (le_of_not_gt hlowerNeg) hlowerTime
    have htimeCut : time < cutTimeState (I := I) (M := M) state :=
      htimeTruncated.trans_le (min_le_left _ _)
    have htimePi : time < Real.pi / 2 :=
      htimeTruncated.trans_le (min_le_right _ _)
    have hinjective := expMapTangentMap_injective_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state.1 state.2 hstate
        time htimePos htimePi
    filter_upwards [eventually_radialMinimizesTo_of_tangentMap_injective
      (I := I) (M := M) state hstate htimePos htimeCut hinjective,
      eventually_mem_nhdsWithin] with other hminimizes hother
    have htimeLe := (radialMinimizesTo_iff_le_cutTime
      (I := I) (M := M) other.1 other.2 hother htimePos.le).mp hminimizes
    change time ≤ cutTimeState (I := I) (M := M) other at htimeLe
    exact hlowerTime.trans_le (le_min htimeLe htimePi.le)


theorem exists_unitTangentState_isMinOn_cutTimeState_of_global_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hnonempty : (unitTangentStateSet (I := I) (M := M)).Nonempty)
    (hglobal : globalInjectivityRadius (I := I) (M := M) < Real.pi / 2) :
    ∃ state ∈ unitTangentStateSet (I := I) (M := M),
      IsMinOn (cutTimeState (I := I) (M := M))
        (unitTangentStateSet (I := I) (M := M)) state := by
  let truncatedCut := fun state : TangentBundle I M =>
    min (cutTimeState (I := I) (M := M) state) (Real.pi / 2)
  have hsemicontinuous : LowerSemicontinuousOn truncatedCut
      (unitTangentStateSet (I := I) (M := M)) := by
    exact lowerSemicontinuousOn_min_cutTimeState_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
  obtain ⟨state, hstate, hminimal⟩ := hsemicontinuous.exists_isMinOn
    hnonempty (unitTangentStateSet_isCompact (I := I) (M := M))
  let radii : Set ℝ := {radius | ∃ p : M, ∃ velocity : TangentSpace I p,
    ‖velocity‖ = 1 ∧ radius = cutTime (I := I) (M := M) p velocity}
  have hradiiNonempty : radii.Nonempty := by
    obtain ⟨initial, hinitial⟩ := hnonempty
    exact ⟨cutTimeState (I := I) (M := M) initial,
      initial.1, initial.2, hinitial, rfl⟩
  have hradiiBddBelow : BddBelow radii := by
    refine ⟨0, ?_⟩
    rintro radius ⟨p, velocity, hvelocity, rfl⟩
    exact (cutTime_pos (I := I) (M := M) p velocity hvelocity).le
  have hglobal' : sInf radii < Real.pi / 2 := by
    exact hglobal
  obtain ⟨radius, hradius, hradiusLt⟩ :=
    (csInf_lt_iff hradiiBddBelow hradiiNonempty).mp hglobal'
  obtain ⟨p, velocity, hvelocity, hradiusEq⟩ := hradius
  let other : TangentBundle I M := ⟨p, velocity⟩
  have hother : other ∈ unitTangentStateSet (I := I) (M := M) := hvelocity
  have hotherCut : cutTimeState (I := I) (M := M) other < Real.pi / 2 := by
    change cutTime (I := I) (M := M) p velocity < Real.pi / 2
    rw [← hradiusEq]
    exact hradiusLt
  have htruncatedStateLt : truncatedCut state < Real.pi / 2 := by
    exact (hminimal hother).trans_lt (by
      dsimp only [truncatedCut]
      rw [min_eq_left hotherCut.le]
      exact hotherCut)
  have hstateCut : cutTimeState (I := I) (M := M) state < Real.pi / 2 := by
    dsimp only [truncatedCut] at htruncatedStateLt
    simpa only [min_lt_iff, lt_self_iff_false, or_false] using htruncatedStateLt
  refine ⟨state, hstate, ?_⟩
  intro other hother
  have hbound := hminimal hother
  dsimp only [truncatedCut] at hbound
  rw [min_eq_left hstateCut.le] at hbound
  change cutTimeState (I := I) (M := M) state ≤
    min (cutTimeState (I := I) (M := M) other) (Real.pi / 2) at hbound
  exact hbound.trans (min_le_left _ _)

theorem pi_div_two_le_cutTime_of_expMap_injective_ball_of_no_short_loop
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1)
    (hballInjective : Set.InjOn
      (fun tangent => expMap (I := I) (M := M) p tangent)
      (Metric.ball (0 : TangentSpace I p)
        (cutTime (I := I) (M := M) p velocity)))
    (hnoShortLoop : HasNoClosedGeodesicLoopBelowPi (I := I) (M := M)) :
    Real.pi / 2 ≤ cutTime (I := I) (M := M) p velocity := by
  by_contra hcutLt
  have hcutPos := cutTime_pos (I := I) (M := M) p velocity hvelocity
  rcases radiallyConjugate_or_closedGeodesicLoop_at_cutTime
      (I := I) (M := M) cov htor hmet p velocity hvelocity hballInjective with
    hconjugate | hloop
  · obtain ⟨otherVelocity, hotherVelocity, _, hotherConjugate⟩ := hconjugate
    have hnoConjugate := hasNoConjugateTimesOn_Ioo_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
        (geodesic (I := I) (M := M) p otherVelocity) 0
        ⟨p, otherVelocity, rfl⟩
        (geodesic_continuous (I := I) (M := M) p otherVelocity)
        (geodesic_curveCoordinate_contDiffAt_two
          (I := I) (M := M) p otherVelocity)
        (geodesic_curveVelocity_isParallelAlong
          (I := I) (M := M) p otherVelocity)
        (fun current => (geodesic_curveVelocity_norm
          (I := I) (M := M) p otherVelocity current).trans hotherVelocity)
    exact hnoConjugate (cutTime (I := I) (M := M) p velocity)
      ⟨hcutPos, by simpa only [zero_add] using lt_of_not_ge hcutLt⟩ hotherConjugate
  · apply hnoShortLoop
      (geodesic (I := I) (M := M) p
        (cutTime (I := I) (M := M) p velocity • velocity))
      2 (2 * cutTime (I := I) (M := M) p velocity) hloop
    nlinarith [Real.pi_pos]

omit [CompleteSpace E] in
theorem globalInjectivityRadius_eq_cutTimeState_of_isMinOn
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state) :
    globalInjectivityRadius (I := I) (M := M) =
      cutTimeState (I := I) (M := M) state := by
  let radii : Set ℝ := {radius | ∃ p : M, ∃ velocity : TangentSpace I p,
    ‖velocity‖ = 1 ∧ radius = cutTime (I := I) (M := M) p velocity}
  have hradiiNonempty : radii.Nonempty := by
    exact ⟨cutTimeState (I := I) (M := M) state,
      state.1, state.2, hstate, rfl⟩
  have hradiiBddBelow : BddBelow radii := by
    refine ⟨0, ?_⟩
    rintro radius ⟨p, velocity, hvelocity, rfl⟩
    exact (cutTime_pos (I := I) (M := M) p velocity hvelocity).le
  have hstateRadius : cutTimeState (I := I) (M := M) state ∈ radii := by
    exact ⟨state.1, state.2, hstate, rfl⟩
  change sInf radii = cutTimeState (I := I) (M := M) state
  apply le_antisymm
  · exact csInf_le hradiiBddBelow hstateRadius
  · apply le_csInf hradiiNonempty
    intro radius hradius
    obtain ⟨p, velocity, hvelocity, rfl⟩ := hradius
    exact hminimal (a := (⟨p, velocity⟩ : TangentBundle I M)) hvelocity

omit [CompleteSpace E] in
theorem expMap_injective_ball_of_isMinOn_cutTimeState
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state) :
    Set.InjOn (fun tangent => expMap (I := I) (M := M) state.1 tangent)
      (Metric.ball (0 : TangentSpace I state.1)
        (cutTimeState (I := I) (M := M) state)) := by
  let cut := cutTimeState (I := I) (M := M) state
  have hcutPos : 0 < cut :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have hminimizing (tangent : TangentSpace I state.1)
      (htangent : tangent ∈ Metric.ball (0 : TangentSpace I state.1) cut) :
      IsMinimizingExpMapVector (I := I) (M := M) state.1 tangent := by
    by_cases htangentZero : tangent = 0
    · subst tangent
      unfold IsMinimizingExpMapVector
      simp only [norm_zero, expMap_zero, dist_self]
    · let radius := ‖tangent‖
      have hradiusPos : 0 < radius := norm_pos_iff.mpr htangentZero
      let direction : TangentSpace I state.1 := radius⁻¹ • tangent
      have hdirectionNorm : ‖direction‖ = 1 := by
        dsimp only [direction]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradiusPos)]
        exact inv_mul_cancel₀ hradiusPos.ne'
      have hscale : radius • direction = tangent := by
        dsimp only [direction]
        rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
      have hdirectionState :
          (⟨state.1, direction⟩ : TangentBundle I M) ∈
            unitTangentStateSet (I := I) (M := M) := hdirectionNorm
      have hcutLe : cut ≤ cutTime (I := I) (M := M) state.1 direction := by
        exact hminimal hdirectionState
      have hradiusCut : radius < cut := by
        simpa only [Metric.mem_ball, dist_zero_right, radius] using htangent
      have hradiusDirectionCut :
          radius < cutTime (I := I) (M := M) state.1 direction :=
        hradiusCut.trans_le hcutLe
      have hradial := radialMinimizesTo_of_lt_cutTime
        (I := I) (M := M) state.1 direction hradiusPos.le hradiusDirectionCut
      unfold IsMinimizingExpMapVector
      rw [← hscale, expMap_smul, hradial.2 radius ⟨hradiusPos.le, le_rfl⟩]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hradiusPos,
        hdirectionNorm, mul_one]
  intro first hfirst second hsecond hendpoint
  have hfirstMinimizing := hminimizing first hfirst
  have hsecondMinimizing := hminimizing second hsecond
  by_cases hfirstZero : first = 0
  · subst first
    have hsecondNorm : ‖second‖ = 0 := by
      unfold IsMinimizingExpMapVector at hsecondMinimizing
      change expMap (I := I) (M := M) state.1 0 =
        expMap (I := I) (M := M) state.1 second at hendpoint
      rw [← hendpoint, expMap_zero, dist_self] at hsecondMinimizing
      exact hsecondMinimizing
    exact norm_eq_zero.mp hsecondNorm |>.symm
  · let radius := ‖first‖
    have hradiusPos : 0 < radius := norm_pos_iff.mpr hfirstZero
    let direction : TangentSpace I state.1 := radius⁻¹ • first
    have hdirectionNorm : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradiusPos)]
      exact inv_mul_cancel₀ hradiusPos.ne'
    have hscale : radius • direction = first := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
    have hdirectionState :
        (⟨state.1, direction⟩ : TangentBundle I M) ∈
          unitTangentStateSet (I := I) (M := M) := hdirectionNorm
    have hcutLe : cut ≤ cutTime (I := I) (M := M) state.1 direction := by
      exact hminimal hdirectionState
    have hradiusCut : radius < cut := by
      simpa only [Metric.mem_ball, dist_zero_right, radius] using hfirst
    have hradiusDirectionCut :
        radius < cutTime (I := I) (M := M) state.1 direction :=
      hradiusCut.trans_le hcutLe
    have hsecondEq := minimizingExpMapVector_eq_scaled_of_lt_cutTime
      (I := I) (M := M) state.1 direction hdirectionNorm hradiusPos
        hradiusDirectionCut second hsecondMinimizing
        (hendpoint.symm.trans (congrArg
          (fun tangent => expMap (I := I) (M := M) state.1 tangent) hscale.symm))
    exact (hsecondEq.trans hscale).symm

theorem equalRadiusExpMapVector_eq_first_or_second_of_minimal_cut_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt : cutTimeState (I := I) (M := M) state < Real.pi / 2)
    (q : M) (first second third : TangentSpace I state.1)
    (hfirstNorm : ‖first‖ = cutTimeState (I := I) (M := M) state)
    (hsecondNorm : ‖second‖ = cutTimeState (I := I) (M := M) state)
    (hthirdNorm : ‖third‖ = cutTimeState (I := I) (M := M) state)
    (hfirstEndpoint : expMap (I := I) (M := M) state.1 first = q)
    (hsecondEndpoint : expMap (I := I) (M := M) state.1 second = q)
    (hthirdEndpoint : expMap (I := I) (M := M) state.1 third = q)
    (hfirstNeSecond : first ≠ second) :
    third = first ∨ third = second := by
  let radius := cutTimeState (I := I) (M := M) state
  have hradiusPos : 0 < radius :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have htangentInjective (tangent : TangentSpace I state.1)
      (hnorm : ‖tangent‖ = radius) :
      Function.Injective
        (expMapTangentMap (I := I) (M := M) state.1 tangent) := by
    have hunit : ‖radius⁻¹ • tangent‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradiusPos),
        hnorm, inv_mul_cancel₀ hradiusPos.ne']
    have hscale : radius • (radius⁻¹ • tangent) = tangent := by
      rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
    have hinjective := expMapTangentMap_injective_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state.1
        (radius⁻¹ • tangent) hunit radius hradiusPos hcutLt
    rwa [hscale] at hinjective
  have hfirstInjective := htangentInjective first hfirstNorm
  have hsecondInjective := htangentInjective second hsecondNorm
  have hthirdInjective := htangentInjective third hthirdNorm
  have hballInjective : Set.InjOn
      (fun tangent => expMap (I := I) (M := M) state.1 tangent)
      (Metric.ball (0 : TangentSpace I state.1) radius) := by
    simpa only [radius] using
      expMap_injective_ball_of_isMinOn_cutTimeState
        (I := I) (M := M) state hstate hminimal
  by_cases hthirdEq : third = first
  · exact Or.inl hthirdEq
  · right
    have hfirstSecond :=
      terminalVelocities_eq_neg_of_expMap_injective_ball
        (I := I) (M := M) cov htor hmet state.1 q first second radius
          hradiusPos hfirstNorm hsecondNorm hfirstEndpoint hsecondEndpoint
          hfirstNeSecond hfirstInjective hsecondInjective hballInjective
    have hfirstThird :=
      terminalVelocities_eq_neg_of_expMap_injective_ball
        (I := I) (M := M) cov htor hmet state.1 q first third radius
          hradiusPos hfirstNorm hthirdNorm hfirstEndpoint hthirdEndpoint
          (fun heq => hthirdEq heq.symm) hfirstInjective hthirdInjective
          hballInjective
    have hsecondThird :
        ((hsecondEndpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) state.1 second) 1) :
            TangentSpace I q) =
        (hthirdEndpoint ▸ curveVelocity (I := I)
          (geodesic (I := I) (M := M) state.1 third) 1) := by
      exact neg_injective (hfirstSecond.symm.trans hfirstThird)
    exact
      (initialVelocity_eq_of_endpoint_and_terminalVelocity_eq
        (I := I) (M := M) state.1 q second third hsecondEndpoint
          hthirdEndpoint hsecondThird).symm

theorem ReversedMinimizingPairData.second_eq_neg_first_of_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (q : M) (first second : TangentSpace I state.1)
    (hcutPos : 0 < cutTimeState (I := I) (M := M) state)
    (hcutLt :
      cutTimeState (I := I) (M := M) state < Real.pi / 2)
    (hfirstNorm :
      ‖first‖ = cutTimeState (I := I) (M := M) state)
    (hsecondNorm :
      ‖second‖ = cutTimeState (I := I) (M := M) state)
    (data : ReversedMinimizingPairData
      (I := I) (M := M) state.1 q first second
        (cutTimeState (I := I) (M := M) state)) :
    second = -first := by
  let radius := cutTimeState (I := I) (M := M) state
  let firstState : TangentBundle I M :=
    ⟨q, radius⁻¹ • data.firstData.backward⟩
  let secondState : TangentBundle I M :=
    ⟨q, radius⁻¹ • data.secondData.backward⟩
  have hreversed :=
    reversedMinimizingPairData_isMinOn_cutTimeState
      (I := I) (M := M) state hminimal q first second hcutPos
        hfirstNorm hsecondNorm data
  change
    (firstState ∈ unitTangentStateSet (I := I) (M := M) ∧
      IsMinOn (cutTimeState (I := I) (M := M))
        (unitTangentStateSet (I := I) (M := M)) firstState) ∧
    (secondState ∈ unitTangentStateSet (I := I) (M := M) ∧
      IsMinOn (cutTimeState (I := I) (M := M))
        (unitTangentStateSet (I := I) (M := M)) secondState) at hreversed
  rcases hreversed with
    ⟨⟨hfirstState, hfirstMinimal⟩, hsecondState, hsecondMinimal⟩
  have hfirstUnit :
      ‖radius⁻¹ • data.firstData.backward‖ = 1 := by
    exact hfirstState
  have hsecondUnit :
      ‖radius⁻¹ • data.secondData.backward‖ = 1 := by
    exact hsecondState
  have hfirstScale :
      radius • (radius⁻¹ • data.firstData.backward) =
        data.firstData.backward := by
    rw [smul_smul, mul_inv_cancel₀ hcutPos.ne', one_smul]
  have hsecondScale :
      radius • (radius⁻¹ • data.secondData.backward) =
        data.secondData.backward := by
    rw [smul_smul, mul_inv_cancel₀ hcutPos.ne', one_smul]
  have hfirstTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) q
        data.firstData.backward) := by
    have hinjective :=
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch q
          (radius⁻¹ • data.firstData.backward) hfirstUnit
          radius hcutPos hcutLt
    rwa [hfirstScale] at hinjective
  have hsecondTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) q
        data.secondData.backward) := by
    have hinjective :=
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch q
          (radius⁻¹ • data.secondData.backward) hsecondUnit
          radius hcutPos hcutLt
    rwa [hsecondScale] at hinjective
  have hballInjective :
      Set.InjOn (fun tangent => expMap (I := I) (M := M) q tangent)
        (Metric.ball (0 : TangentSpace I q) radius) := by
    have hinjective :=
      expMap_injective_ball_of_isMinOn_cutTimeState
        (I := I) (M := M) firstState hfirstState hfirstMinimal
    change Set.InjOn
      (fun tangent => expMap (I := I) (M := M) q tangent)
      (Metric.ball (0 : TangentSpace I q)
        (cutTime (I := I) (M := M) q
          (radius⁻¹ • data.firstData.backward))) at hinjective
    rw [data.first_cut] at hinjective
    exact hinjective
  have hterminal :=
    terminalVelocities_eq_neg_of_expMap_injective_ball
      (I := I) (M := M) cov htor hmet q state.1
        data.firstData.backward data.secondData.backward radius hcutPos
        (data.firstData.backward_norm.trans hfirstNorm)
        (data.secondData.backward_norm.trans hsecondNorm)
        data.firstData.backward_endpoint data.secondData.backward_endpoint
        data.distinct hfirstTangentInjective hsecondTangentInjective
        hballInjective
  rw [data.firstData.terminal_velocity_eq_neg,
    data.secondData.terminal_velocity_eq_neg] at hterminal
  simpa only [neg_neg] using hterminal.symm

structure MinimalCutCanonicalPairData
    (state : TangentBundle I M) where
  endpoint : M
  second : TangentSpace I state.1
  first_norm :
    ‖cutTimeState (I := I) (M := M) state • state.2‖ =
      cutTimeState (I := I) (M := M) state
  second_norm :
    ‖second‖ = cutTimeState (I := I) (M := M) state
  first_endpoint :
    expMap (I := I) (M := M) state.1
        (cutTimeState (I := I) (M := M) state • state.2) =
      endpoint
  second_endpoint :
    expMap (I := I) (M := M) state.1 second = endpoint
  distinct :
    cutTimeState (I := I) (M := M) state • state.2 ≠ second
  second_eq_neg_first :
    second =
      -(cutTimeState (I := I) (M := M) state • state.2)

theorem nonempty_minimalCutCanonicalPairData_of_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt :
      cutTimeState (I := I) (M := M) state < Real.pi / 2) :
    Nonempty (MinimalCutCanonicalPairData (I := I) (M := M) state) := by
  let radius := cutTimeState (I := I) (M := M) state
  let first : TangentSpace I state.1 := radius • state.2
  let endpoint := expMap (I := I) (M := M) state.1 first
  have hcutPos : 0 < radius :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have hfirstNorm : ‖first‖ = radius := by
    dsimp only [first]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcutPos, hstate, mul_one]
  have hfirstRadial :
      RadialMinimizesTo (I := I) (M := M) state.1 state.2 radius :=
    radialMinimizesTo_cutTime
      (I := I) (M := M) state.1 state.2 hstate
  have hendpointDistance : dist state.1 endpoint = radius := by
    have hdistance := hfirstRadial.2 radius ⟨hcutPos.le, le_rfl⟩
    dsimp only [endpoint, first]
    rw [expMap_smul]
    exact hdistance
  have hfirstMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) state.1 first := by
    unfold IsMinimizingExpMapVector
    exact hfirstNorm.trans hendpointDistance.symm
  have hfirstTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) state.1 first) := by
    simpa only [first, radius] using
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch state.1 state.2 hstate
          radius hcutPos hcutLt
  obtain ⟨second, hsecondMinimizing, hsecondEndpoint, hsecondNe⟩ :=
    exists_distinct_minimizing_expMap_vector_at_cutTime_of_injective
      (I := I) (M := M) state.1 state.2 hstate hfirstTangentInjective
  have hsecondNorm : ‖second‖ = radius := by
    unfold IsMinimizingExpMapVector at hsecondMinimizing
    rw [hsecondEndpoint] at hsecondMinimizing
    exact hsecondMinimizing.trans hendpointDistance
  let reverseData := Classical.choice
    (exists_reversedMinimizingPairData
      (I := I) (M := M) state.1 endpoint first second radius hcutPos
        hfirstNorm hsecondNorm rfl hsecondEndpoint hfirstMinimizing
        hsecondNe.symm)
  have hsecondEq : second = -first :=
    reverseData.second_eq_neg_first_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state hminimal endpoint
        first second hcutPos hcutLt hfirstNorm hsecondNorm
  exact ⟨{
    endpoint := endpoint
    second := second
    first_norm := hfirstNorm
    second_norm := hsecondNorm
    first_endpoint := rfl
    second_endpoint := hsecondEndpoint
    distinct := hsecondNe.symm
    second_eq_neg_first := hsecondEq }⟩

theorem MinimalCutCanonicalPairData.terminal_opposition
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt :
      cutTimeState (I := I) (M := M) state < Real.pi / 2)
    (data : MinimalCutCanonicalPairData (I := I) (M := M) state) :
    let radius := cutTimeState (I := I) (M := M) state
    let first : TangentSpace I state.1 := radius • state.2
    ((data.first_endpoint ▸
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) state.1 first) 1) :
        TangentSpace I data.endpoint) =
      -((data.second_endpoint ▸
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) state.1 data.second) 1) :
        TangentSpace I data.endpoint) := by
  let radius := cutTimeState (I := I) (M := M) state
  let first : TangentSpace I state.1 := radius • state.2
  have hcutPos : 0 < radius :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have hfirstTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) state.1 first) := by
    simpa only [first, radius] using
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch state.1 state.2 hstate
          radius hcutPos hcutLt
  have hsecondUnit : ‖radius⁻¹ • data.second‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcutPos),
      data.second_norm, inv_mul_cancel₀ hcutPos.ne']
  have hsecondScale : radius • (radius⁻¹ • data.second) = data.second := by
    rw [smul_smul, mul_inv_cancel₀ hcutPos.ne', one_smul]
  have hsecondTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) state.1 data.second) := by
    have hinjective :=
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch state.1
          (radius⁻¹ • data.second) hsecondUnit radius hcutPos hcutLt
    rwa [hsecondScale] at hinjective
  have hballInjective :
      Set.InjOn
        (fun tangent => expMap (I := I) (M := M) state.1 tangent)
        (Metric.ball (0 : TangentSpace I state.1) radius) := by
    simpa only [radius] using
      expMap_injective_ball_of_isMinOn_cutTimeState
        (I := I) (M := M) state hstate hminimal
  exact
    terminalVelocities_eq_neg_of_expMap_injective_ball
      (I := I) (M := M) cov htor hmet state.1 data.endpoint
        first data.second radius hcutPos data.first_norm data.second_norm
        data.first_endpoint data.second_endpoint data.distinct
        hfirstTangentInjective hsecondTangentInjective hballInjective

theorem globalGeodesicOrbit_two_eq_of_minimal_cut_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt :
      cutTimeState (I := I) (M := M) state < Real.pi / 2) :
    let first : TangentSpace I state.1 :=
      cutTimeState (I := I) (M := M) state • state.2
    globalGeodesicOrbit (I := I) (M := M)
        (⟨state.1, first⟩ : TangentBundle I M) 2 =
      (⟨state.1, first⟩ : TangentBundle I M) := by
  let radius := cutTimeState (I := I) (M := M) state
  let first : TangentSpace I state.1 := radius • state.2
  let endpoint := expMap (I := I) (M := M) state.1 first
  have hcutPos : 0 < radius :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have hfirstNorm : ‖first‖ = radius := by
    dsimp only [first]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcutPos, hstate, mul_one]
  have hfirstRadial :
      RadialMinimizesTo (I := I) (M := M) state.1 state.2 radius := by
    exact radialMinimizesTo_cutTime
      (I := I) (M := M) state.1 state.2 hstate
  have hendpointDistance : dist state.1 endpoint = radius := by
    have hdistance := hfirstRadial.2 radius ⟨hcutPos.le, le_rfl⟩
    dsimp only [endpoint, first]
    rw [expMap_smul]
    exact hdistance
  have hfirstMinimizing :
      IsMinimizingExpMapVector (I := I) (M := M) state.1 first := by
    unfold IsMinimizingExpMapVector
    exact hfirstNorm.trans hendpointDistance.symm
  have hfirstTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) state.1 first) := by
    simpa only [first, radius] using
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch state.1 state.2 hstate
          radius hcutPos hcutLt
  obtain ⟨second, hsecondMinimizing, hsecondEndpoint, hsecondNe⟩ :=
    exists_distinct_minimizing_expMap_vector_at_cutTime_of_injective
      (I := I) (M := M) state.1 state.2 hstate hfirstTangentInjective
  have hsecondNorm : ‖second‖ = radius := by
    unfold IsMinimizingExpMapVector at hsecondMinimizing
    rw [hsecondEndpoint] at hsecondMinimizing
    exact hsecondMinimizing.trans hendpointDistance
  let reverseData := Classical.choice
    (exists_reversedMinimizingPairData
      (I := I) (M := M) state.1 endpoint first second radius hcutPos
        hfirstNorm hsecondNorm rfl hsecondEndpoint hfirstMinimizing
        hsecondNe.symm)
  have hsecondEq : second = -first :=
    reverseData.second_eq_neg_first_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state hminimal endpoint
        first second hcutPos hcutLt hfirstNorm hsecondNorm
  have hsecondUnit : ‖radius⁻¹ • second‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcutPos),
      hsecondNorm, inv_mul_cancel₀ hcutPos.ne']
  have hsecondScale : radius • (radius⁻¹ • second) = second := by
    rw [smul_smul, mul_inv_cancel₀ hcutPos.ne', one_smul]
  have hsecondTangentInjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) state.1 second) := by
    have hinjective :=
      expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch state.1
          (radius⁻¹ • second) hsecondUnit radius hcutPos hcutLt
    rwa [hsecondScale] at hinjective
  have hballInjective :
      Set.InjOn
        (fun tangent => expMap (I := I) (M := M) state.1 tangent)
        (Metric.ball (0 : TangentSpace I state.1) radius) := by
    simpa only [radius] using
      expMap_injective_ball_of_isMinOn_cutTimeState
        (I := I) (M := M) state hstate hminimal
  have hterminal :=
    terminalVelocities_eq_neg_of_expMap_injective_ball
      (I := I) (M := M) cov htor hmet state.1 endpoint first second radius
        hcutPos hfirstNorm hsecondNorm rfl hsecondEndpoint hsecondNe.symm
        hfirstTangentInjective hsecondTangentInjective hballInjective
  exact
    globalGeodesicOrbit_two_eq_of_opposite_initial_and_terminal_velocities
      (I := I) (M := M) state.1 endpoint first second hsecondEq
        rfl hsecondEndpoint hterminal

structure MinimalCutPeriodicLoopData
    (state : TangentBundle I M) where
  radius_pos : 0 < cutTimeState (I := I) (M := M) state
  tangent_norm :
    ‖cutTimeState (I := I) (M := M) state • state.2‖ =
      cutTimeState (I := I) (M := M) state
  state_periodic :
    globalGeodesicOrbit (I := I) (M := M)
        (⟨state.1,
          cutTimeState (I := I) (M := M) state • state.2⟩ :
          TangentBundle I M) 2 =
      (⟨state.1,
        cutTimeState (I := I) (M := M) state • state.2⟩ :
        TangentBundle I M)
  closed_loop :
    IsClosedGeodesicLoop (I := I) (M := M)
      (geodesic (I := I) (M := M) state.1
        (cutTimeState (I := I) (M := M) state • state.2))
      2 (2 * cutTimeState (I := I) (M := M) state)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem fiberScale_injective_of_ne_zero
    (r : ℝ) (hr : r ≠ 0) :
    Function.Injective (Submission.GeodesicFlow.fiberScale I r :
      TangentBundle I M → TangentBundle I M) := by
  intro first second hscaled
  rcases first with ⟨firstBase, firstFiber⟩
  rcases second with ⟨secondBase, secondFiber⟩
  have hbase : firstBase = secondBase :=
    congrArg Bundle.TotalSpace.proj hscaled
  subst secondBase
  have hfiber : r • firstFiber = r • secondFiber :=
    Bundle.TotalSpace.mk_inj.mp hscaled
  have hcancel := congrArg (fun fiber => r⁻¹ • fiber) hfiber
  have hfiberEq : firstFiber = secondFiber := by
    simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using hcancel
  exact Bundle.TotalSpace.mk_inj.mpr hfiberEq

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem MinimalCutPeriodicLoopData.unitState_periodic
    {state : TangentBundle I M}
    (data : MinimalCutPeriodicLoopData (I := I) (M := M) state) :
    globalGeodesicOrbit (I := I) (M := M) state
        (2 * cutTimeState (I := I) (M := M) state) = state := by
  let radius := cutTimeState (I := I) (M := M) state
  have hradiusNe : radius ≠ 0 := data.radius_pos.ne'
  have hscaled :
      Submission.GeodesicFlow.fiberScale I radius
          (globalGeodesicOrbit (I := I) (M := M) state (2 * radius)) =
        Submission.GeodesicFlow.fiberScale I radius state := by
    calc
      Submission.GeodesicFlow.fiberScale I radius
          (globalGeodesicOrbit (I := I) (M := M) state (2 * radius)) =
          globalGeodesicOrbit (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I radius state) 2 := by
        exact (globalGeodesicOrbit_scale
          (I := I) (M := M) state radius 2).symm
      _ = Submission.GeodesicFlow.fiberScale I radius state := by
        simpa only [radius, Submission.GeodesicFlow.fiberScale] using
          data.state_periodic
  exact fiberScale_injective_of_ne_zero
    (I := I) (M := M) radius hradiusNe hscaled

omit [CompleteSpace E] [IsRiemannianManifold I M] in
theorem MinimalCutPeriodicLoopData.unitSpeed_closedLoop
    {state : TangentBundle I M}
    (data : MinimalCutPeriodicLoopData (I := I) (M := M) state)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M)) :
    IsClosedGeodesicLoop (I := I) (M := M)
      (geodesic (I := I) (M := M) state.1 state.2)
      (2 * cutTimeState (I := I) (M := M) state)
      (2 * cutTimeState (I := I) (M := M) state) := by
  let period := 2 * cutTimeState (I := I) (M := M) state
  have hperiodPos : 0 < period := mul_pos (by norm_num) data.radius_pos
  refine ⟨⟨state.1, state.2, rfl⟩, hperiodPos, hperiodPos, ?_, ?_⟩
  · change
      (globalGeodesicOrbit (I := I) (M := M) state 0).1 =
        (globalGeodesicOrbit (I := I) (M := M) state period).1
    rw [globalGeodesicOrbit_initial, data.unitState_periodic]
  · exact geodesic_pathELength_zero_eq
      (I := I) (M := M) state.1 state.2 hstate period

structure PeriodicUnitNormalData
    (state : TangentBundle I M)
    (data : MinimalCutPeriodicLoopData (I := I) (M := M) state) where
  parallel : FieldAlong (I := I)
    (geodesic (I := I) (M := M) state.1 state.2)
  isParallel : IsParallelAlong (I := I) (M := M)
    (geodesic (I := I) (M := M) state.1 state.2) parallel
  unit : ∀ time, inner ℝ (parallel time) (parallel time) = 1
  normal : ∀ time, inner ℝ (parallel time)
    (curveVelocity (I := I)
      (geodesic (I := I) (M := M) state.1 state.2) time) = 0
  curve_periodic :
    geodesic (I := I) (M := M) state.1 state.2
      (2 * cutTimeState (I := I) (M := M) state) =
    geodesic (I := I) (M := M) state.1 state.2 0
  endpoint_eq_or_eq_neg :
    curve_periodic ▸ parallel
        (2 * cutTimeState (I := I) (M := M) state) =
        parallel 0 ∨
      curve_periodic ▸ parallel
          (2 * cutTimeState (I := I) (M := M) state) =
        -parallel 0

omit [IsRiemannianManifold I M] in
theorem MinimalCutPeriodicLoopData.exists_periodicUnitNormalData
    {state : TangentBundle I M}
    (data : MinimalCutPeriodicLoopData (I := I) (M := M) state)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2) :
    Nonempty (PeriodicUnitNormalData (I := I) (M := M) state data) := by
  let curve := fun current =>
    (globalGeodesicOrbit (I := I) (M := M) state current).1
  let period := 2 * cutTimeState (I := I) (M := M) state
  have hstatePeriodic := data.unitState_periodic (I := I) (M := M)
  have hperiodZero :
      globalGeodesicOrbit (I := I) (M := M) state period =
        globalGeodesicOrbit (I := I) (M := M) state 0 := by
    rw [hstatePeriodic, globalGeodesicOrbit_initial]
  have hbaseOrbit :
      (globalGeodesicOrbit (I := I) (M := M) state period).1 =
        (globalGeodesicOrbit (I := I) (M := M) state 0).1 :=
    congrArg Bundle.TotalSpace.proj hperiodZero
  have hcurvePeriodic : curve period = curve 0 := hbaseOrbit
  have hvelocityPeriodic :
      hcurvePeriodic ▸ curveVelocity (I := I) curve period =
        curveVelocity (I := I) curve 0 := by
    have hproof : hcurvePeriodic = hbaseOrbit := Subsingleton.elim _ _
    rw [hproof]
    rw [← globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) state period]
    rw [← globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) state 0]
    exact tangent_transport_eq_of_total_eq hperiodZero hbaseOrbit
  have hvelocityUnit : ‖curveVelocity (I := I) curve 0‖ = 1 := by
    rw [show ‖curveVelocity (I := I) curve 0‖ = ‖state.2‖ by
      exact geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) state.1 state.2 0]
    exact hstate
  obtain ⟨parallel, hparallel, hunit, hnormal⟩ :=
    exists_unitNormalParallelField_geodesic
      (I := I) (M := M) (by omega) state.1 state.2 hstate
  have hendpoint :=
    parallelUnitNormal_endpoint_eq_or_eq_neg_of_finrank_two
      (I := I) (M := M) hdim curve parallel period hcurvePeriodic
        hvelocityPeriodic hvelocityUnit hunit hnormal
  exact ⟨{
    parallel := parallel
    isParallel := hparallel
    unit := hunit
    normal := hnormal
    curve_periodic := hcurvePeriodic
    endpoint_eq_or_eq_neg := hendpoint }⟩

omit [IsRiemannianManifold I M] in
theorem PeriodicUnitNormalData.indexForm_neg
    {state : TangentBundle I M}
    {loop : MinimalCutPeriodicLoopData (I := I) (M := M) state}
    (data : PeriodicUnitNormalData (I := I) (M := M) state loop)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      1 ≤ sectionalCurvature (I := I) cov htor frame) :
    indexForm (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M) state.1 state.2) 0
      (2 * cutTimeState (I := I) (M := M) state)
      data.parallel data.parallel < 0 := by
  let curve := geodesic (I := I) (M := M) state.1 state.2
  let period := 2 * cutTimeState (I := I) (M := M) state
  have hperiod : 0 < period := mul_pos (by norm_num) loop.radius_pos
  have hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong
      (I := I) (M := M) state.1 state.2
  apply parallelUnitNormal_indexForm_neg
    (I := I) (M := M) cov htor hmet curve data.parallel hperiod
    (geodesic_continuous (I := I) (M := M) state.1 state.2)
    (fun time _ => geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) state.1 state.2 time)
    (fun time _ => (hvelocityParallel time (Set.mem_univ time)).2.1)
    data.isParallel
  · intro time _
    rw [show ‖curveVelocity (I := I) curve time‖ = ‖state.2‖ by
      exact geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) state.1 state.2 time]
    exact hstate
  · exact fun time _ => data.normal time
  · exact fun time _ => data.unit time
  · exact hsectional

theorem exists_minimalCutPeriodicLoopData_of_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt :
      cutTimeState (I := I) (M := M) state < Real.pi / 2) :
    Nonempty (MinimalCutPeriodicLoopData (I := I) (M := M) state) := by
  let radius := cutTimeState (I := I) (M := M) state
  let tangent : TangentSpace I state.1 := radius • state.2
  let initial : TangentBundle I M := ⟨state.1, tangent⟩
  have hradiusPos : 0 < radius :=
    cutTime_pos (I := I) (M := M) state.1 state.2 hstate
  have htangentNorm : ‖tangent‖ = radius := by
    dsimp only [tangent]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hradiusPos, hstate, mul_one]
  have hperiodic : globalGeodesicOrbit (I := I) (M := M) initial 2 =
      initial := by
    exact globalGeodesicOrbit_two_eq_of_minimal_cut_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state hstate hminimal hcutLt
  have hclosed : IsClosedGeodesicLoop (I := I) (M := M)
      (geodesic (I := I) (M := M) state.1 tangent) 2 (2 * radius) := by
    refine ⟨⟨state.1, tangent, rfl⟩, by norm_num,
      mul_pos (by norm_num) hradiusPos, ?_,
      geodesic_pathELength_zero_two_eq
        (I := I) (M := M) state.1 tangent radius htangentNorm⟩
    change
      (globalGeodesicOrbit (I := I) (M := M) initial 0).1 =
        (globalGeodesicOrbit (I := I) (M := M) initial 2).1
    rw [globalGeodesicOrbit_initial, hperiodic]
  exact ⟨{
    radius_pos := hradiusPos
    tangent_norm := htangentNorm
    state_periodic := hperiodic
    closed_loop := hclosed }⟩

theorem pi_div_two_le_globalInjectivityRadius_of_minimal_cut_state
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hnoShortLoop : HasNoClosedGeodesicLoopBelowPi (I := I) (M := M)) :
    Real.pi / 2 ≤ globalInjectivityRadius (I := I) (M := M) := by
  rw [globalInjectivityRadius_eq_cutTimeState_of_isMinOn
    (I := I) (M := M) state hstate hminimal]
  exact pi_div_two_le_cutTime_of_expMap_injective_ball_of_no_short_loop
    (I := I) (M := M) cov htor hmet hpinch state.1 state.2 hstate
      (expMap_injective_ball_of_isMinOn_cutTimeState
        (I := I) (M := M) state hstate hminimal) hnoShortLoop

theorem pi_div_two_le_globalInjectivityRadius_of_no_short_loop
    [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hnoShortLoop : HasNoClosedGeodesicLoopBelowPi (I := I) (M := M)) :
    Real.pi / 2 ≤ globalInjectivityRadius (I := I) (M := M) := by
  by_contra hbound
  have hglobal : globalInjectivityRadius (I := I) (M := M) < Real.pi / 2 :=
    lt_of_not_ge hbound
  obtain ⟨state, hstate, hminimal⟩ :=
    exists_unitTangentState_isMinOn_cutTimeState_of_global_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
        (unitTangentStateSet_nonempty (I := I) (M := M) (by omega)) hglobal
  exact (not_lt_of_ge
    (pi_div_two_le_globalInjectivityRadius_of_minimal_cut_state
      (I := I) (M := M) cov htor hmet hpinch state hstate hminimal
        hnoShortLoop)) hglobal


omit [CompleteSpace E] in
theorem globalInjectivityRadius_le_cutTime
    (p : M) (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    globalInjectivityRadius (I := I) (M := M) ≤
      cutTime (I := I) (M := M) p velocity := by
  let radii : Set ℝ := {radius | ∃ q : M, ∃ direction : TangentSpace I q,
    ‖direction‖ = 1 ∧ radius = cutTime (I := I) (M := M) q direction}
  have hradiiBddBelow : BddBelow radii := by
    refine ⟨0, ?_⟩
    rintro radius ⟨q, direction, hdirection, rfl⟩
    exact (cutTime_pos (I := I) (M := M) q direction hdirection).le
  have hmember : cutTime (I := I) (M := M) p velocity ∈ radii :=
    ⟨p, velocity, hvelocity, rfl⟩
  change sInf radii ≤ cutTime (I := I) (M := M) p velocity
  exact csInf_le hradiiBddBelow hmember

omit [CompleteSpace E] in
theorem isMinimizingExpMapVector_of_norm_lt_globalInjectivityRadius
    (p : M) (tangent : TangentSpace I p)
    (htangent : ‖tangent‖ < globalInjectivityRadius (I := I) (M := M)) :
    IsMinimizingExpMapVector (I := I) (M := M) p tangent := by
  by_cases htangentZero : tangent = 0
  · subst tangent
    unfold IsMinimizingExpMapVector
    simp only [norm_zero, expMap_zero, dist_self]
  · let radius := ‖tangent‖
    have hradiusPos : 0 < radius := norm_pos_iff.mpr htangentZero
    let direction : TangentSpace I p := radius⁻¹ • tangent
    have hdirectionNorm : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradiusPos)]
      exact inv_mul_cancel₀ hradiusPos.ne'
    have hscale : radius • direction = tangent := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
    have hglobalCut : globalInjectivityRadius (I := I) (M := M) ≤
        cutTime (I := I) (M := M) p direction :=
      globalInjectivityRadius_le_cutTime
        (I := I) (M := M) p direction hdirectionNorm
    have hradiusCut : radius < cutTime (I := I) (M := M) p direction :=
      htangent.trans_le hglobalCut
    have hradial := radialMinimizesTo_of_lt_cutTime
      (I := I) (M := M) p direction hradiusPos.le hradiusCut
    unfold IsMinimizingExpMapVector
    rw [← hscale, expMap_smul,
      hradial.2 radius ⟨hradiusPos.le, le_rfl⟩]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hradiusPos,
      hdirectionNorm, mul_one]

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] in
theorem expMap_injectiveOn_ball_globalInjectivityRadius
    (p : M) :
    Set.InjOn (expMap (I := I) (M := M) p)
      (Metric.ball (0 : TangentSpace I p)
        (globalInjectivityRadius (I := I) (M := M))) := by
  intro first hfirst second hsecond hendpoint
  have hfirstNorm : ‖first‖ < globalInjectivityRadius (I := I) (M := M) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hfirst
  have hsecondNorm : ‖second‖ < globalInjectivityRadius (I := I) (M := M) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hsecond
  have hfirstMinimizing :=
    isMinimizingExpMapVector_of_norm_lt_globalInjectivityRadius
      (I := I) (M := M) p first hfirstNorm
  have hsecondMinimizing :=
    isMinimizingExpMapVector_of_norm_lt_globalInjectivityRadius
      (I := I) (M := M) p second hsecondNorm
  by_cases hfirstZero : first = 0
  · subst first
    have hsecondNormZero : ‖second‖ = 0 := by
      unfold IsMinimizingExpMapVector at hsecondMinimizing
      change expMap (I := I) (M := M) p 0 =
        expMap (I := I) (M := M) p second at hendpoint
      rw [← hendpoint, expMap_zero, dist_self] at hsecondMinimizing
      exact hsecondMinimizing
    exact norm_eq_zero.mp hsecondNormZero |>.symm
  · let radius := ‖first‖
    have hradiusPos : 0 < radius := norm_pos_iff.mpr hfirstZero
    let direction : TangentSpace I p := radius⁻¹ • first
    have hdirectionNorm : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hradiusPos)]
      exact inv_mul_cancel₀ hradiusPos.ne'
    have hscale : radius • direction = first := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
    have hglobalCut : globalInjectivityRadius (I := I) (M := M) ≤
        cutTime (I := I) (M := M) p direction :=
      globalInjectivityRadius_le_cutTime
        (I := I) (M := M) p direction hdirectionNorm
    have hradiusCut : radius < cutTime (I := I) (M := M) p direction :=
      hfirstNorm.trans_le hglobalCut
    have hsecondEq := minimizingExpMapVector_eq_scaled_of_lt_cutTime
      (I := I) (M := M) p direction hdirectionNorm hradiusPos
        hradiusCut second hsecondMinimizing
        (hendpoint.symm.trans (congrArg
          (fun value => expMap (I := I) (M := M) p value) hscale.symm))
    exact (hsecondEq.trans hscale).symm


structure ExpMapRadialBallData (p : M) (radius : ℝ) : Prop where
  radius_pos : 0 < radius
  distance : ∀ tangent : TangentSpace I p, ‖tangent‖ ≤ radius →
    dist (expMap (I := I) (M := M) p tangent) p = ‖tangent‖
  injective : Set.InjOn (expMap (I := I) (M := M) p)
    {tangent : TangentSpace I p | ‖tangent‖ ≤ radius}
  cover : ∀ point : M, dist point p ≤ radius →
    ∃ tangent : TangentSpace I p, ‖tangent‖ ≤ radius ∧
      expMap (I := I) (M := M) p tangent = point

omit [CompleteSpace E] in
theorem expMapRadialBallData_of_lt_globalInjectivityRadius
    (p : M) (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    ExpMapRadialBallData (I := I) p radius := by
  refine ⟨hradius, ?_, ?_, ?_⟩
  · intro tangent htangent
    have hminimizing :=
      isMinimizingExpMapVector_of_norm_lt_globalInjectivityRadius
        (I := I) (M := M) p tangent (htangent.trans_lt hglobal)
    unfold IsMinimizingExpMapVector at hminimizing
    rw [dist_comm]
    exact hminimizing.symm
  · intro first hfirst second hsecond hendpoint
    apply expMap_injectiveOn_ball_globalInjectivityRadius
      (I := I) (M := M) p
    · simpa only [Metric.mem_ball, dist_zero_right] using hfirst.trans_lt hglobal
    · simpa only [Metric.mem_ball, dist_zero_right] using hsecond.trans_lt hglobal
    · exact hendpoint
  · intro point hpoint
    by_cases hp : point = p
    · subst point
      exact ⟨0, by simpa only [norm_zero] using hradius.le,
        expMap_zero (I := I) (M := M) p⟩
    · obtain ⟨tangent, htangentNorm, htangentEndpoint⟩ :=
        exists_minimizing_expMap_vector (I := I) p point (Ne.symm hp)
      exact ⟨tangent,
        htangentNorm.trans_le (dist_comm point p ▸ hpoint), htangentEndpoint⟩

end Submission.SphereTheorem
