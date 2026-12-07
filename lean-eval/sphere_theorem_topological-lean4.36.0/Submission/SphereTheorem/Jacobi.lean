import Submission.SphereTheorem.Pinching
import Submission.SphereTheorem.ParallelTransport
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Order.Filter.IsBounded

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Interval Manifold Topology
open Bundle MeasureTheory Set CovariantDerivative

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

noncomputable def curveVelocity (curve : ℝ → M) (time : ℝ) :
    TangentSpace I (curve time) :=
  Submission.GeodesicODE.modelToTangent I (curve time) (curve time)
    (deriv (curveCoordinate (I := I) (curve time) curve) time)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curveVelocity_eq_modelToTangent
    (p : M) (curve : ℝ → M) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hposition : DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time) :
    curveVelocity (I := I) curve time =
      Submission.GeodesicODE.modelToTangent I p (curve time)
        (deriv (curveCoordinate (I := I) p curve) time) := by
  let q := curve time
  let position := curveCoordinate (I := I) p curve
  let coordinateChange := Submission.GeodesicODE.coordinateChange I p q
  let times := curve ⁻¹' (extChartAt I p).source ∩ curve ⁻¹' (extChartAt I q).source
  have htimesOpen : IsOpen times :=
    ((isOpen_extChartAt_source p).preimage hcurve).inter
      ((isOpen_extChartAt_source q).preimage hcurve)
  have htime : time ∈ times := ⟨hsource, mem_extChartAt_source q⟩
  have hsourceChange : position time ∈
      Submission.GeodesicODE.coordinateChangeSource I p q :=
    Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource
      I p q hsource (mem_extChartAt_source q)
  have hcoordinateChange : DifferentiableAt ℝ coordinateChange (position time) :=
    (Submission.GeodesicODE.coordinateChange_contDiffAt I p q hsourceChange).differentiableAt
      (by norm_num)
  have hpositionEq : curveCoordinate (I := I) q curve =ᶠ[𝓝 time]
      (fun s => coordinateChange (position s)) := by
    filter_upwards [htimesOpen.mem_nhds htime] with s hs
    exact curveCoordinate_coordinateChange (I := I) p q curve s hs.1
  have hvelocity : deriv (curveCoordinate (I := I) q curve) time =
      fderiv ℝ coordinateChange (position time) (deriv position time) := by
    rw [hpositionEq.deriv_eq]
    have hcomp := HasFDerivAt.comp_hasDerivAt
      (f := position) (l := coordinateChange) time
      hcoordinateChange.hasFDerivAt hposition.hasDerivAt
    change deriv (coordinateChange ∘ position) time = _
    exact hcomp.deriv
  unfold curveVelocity
  rw [hvelocity]
  have htransition : fderiv ℝ coordinateChange (position time) =
      tangentCoordChange I p q (curve time) := by
    rw [Submission.GeodesicODE.fderiv_coordinateChange_eq_tangentCoordChange
      I p q hsourceChange]
    dsimp only [position, curveCoordinate]
    rw [(extChartAt I p).left_inv hsource]
  rw [htransition]
  exact Submission.GeodesicODE.modelToTangent_tangentCoordChange
    I p q (curve time) hsource (mem_extChartAt_source q) _

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curveVelocity_eq_modelToTangent_of_continuousAt
    (p : M) (curve : ℝ → M) (time : ℝ)
    (hcurve : ContinuousAt curve time)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hposition : DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time) :
    curveVelocity (I := I) curve time =
      Submission.GeodesicODE.modelToTangent I p (curve time)
        (deriv (curveCoordinate (I := I) p curve) time) := by
  let q := curve time
  let position := curveCoordinate (I := I) p curve
  let coordinateChange := Submission.GeodesicODE.coordinateChange I p q
  have htimes : curve ⁻¹' (extChartAt I p).source ∩
      curve ⁻¹' (extChartAt I q).source ∈ 𝓝 time :=
    Filter.inter_mem
      (hcurve.preimage_mem_nhds
        ((isOpen_extChartAt_source p).mem_nhds hsource))
      (hcurve.preimage_mem_nhds
        ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q)))
  have hsourceChange : position time ∈
      Submission.GeodesicODE.coordinateChangeSource I p q :=
    Submission.GeodesicODE.extChartAt_mem_coordinateChangeSource
      I p q hsource (mem_extChartAt_source q)
  have hcoordinateChange : DifferentiableAt ℝ coordinateChange (position time) :=
    (Submission.GeodesicODE.coordinateChange_contDiffAt I p q
      hsourceChange).differentiableAt (by norm_num)
  have hpositionEq : curveCoordinate (I := I) q curve =ᶠ[𝓝 time]
      (fun current => coordinateChange (position current)) := by
    filter_upwards [htimes] with current hcurrent
    exact curveCoordinate_coordinateChange
      (I := I) p q curve current hcurrent.1
  have hvelocity : deriv (curveCoordinate (I := I) q curve) time =
      fderiv ℝ coordinateChange (position time) (deriv position time) := by
    rw [hpositionEq.deriv_eq]
    have hcomp := HasFDerivAt.comp_hasDerivAt
      (f := position) (l := coordinateChange) time
      hcoordinateChange.hasFDerivAt hposition.hasDerivAt
    change deriv (coordinateChange ∘ position) time = _
    exact hcomp.deriv
  unfold curveVelocity
  rw [hvelocity]
  have htransition : fderiv ℝ coordinateChange (position time) =
      tangentCoordChange I p q (curve time) := by
    rw [Submission.GeodesicODE.fderiv_coordinateChange_eq_tangentCoordChange
      I p q hsourceChange]
    dsimp only [position, curveCoordinate]
    rw [(extChartAt I p).left_inv hsource]
  rw [htransition]
  exact Submission.GeodesicODE.modelToTangent_tangentCoordChange
    I p q (curve time) hsource (mem_extChartAt_source q) _

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_snd_eq_curveVelocity
    (initial : TangentBundle I M) (time : ℝ) :
    (globalGeodesicOrbit (I := I) (M := M) initial time).2 =
      curveVelocity (I := I)
        (fun current =>
          (globalGeodesicOrbit (I := I) (M := M) initial current).1) time := by
  let orbit := globalGeodesicOrbit (I := I) (M := M) initial
  let state := orbit time
  have horbit := globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial
  have hcoordinate :=
    (IsMIntegralCurveOn.geodesicSpray_hasDerivWithinAt_coordinates
      state (horbit.isMIntegralCurveOn univ) rfl (mem_univ time)
        (mem_extChartAt_source state.1)).hasDerivAt Filter.univ_mem
  have hfirstRaw := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
    time hcoordinate
  have hfirst : HasDerivAt
      (fun current => extChartAt I state.1 (orbit current).1)
      (extChartAt I.tangent state state).2 time := by
    dsimp only [orbit, state]
    convert hfirstRaw using 1
    · rfl
    · simp only [Submission.GeodesicODE.coordinateField,
        Submission.GeodesicODE.extChartAt_tangent_apply]
      dsimp only [state]
      rfl
  change state.2 = Submission.GeodesicODE.modelToTangent I state.1 state.1
    (deriv (fun current => extChartAt I state.1 (orbit current).1) time)
  rw [hfirst.deriv, Submission.GeodesicODE.extChartAt_tangent_apply]
  exact (modelToTangent_tangentCoordChange_self (I := I) state.1 state.1
    (mem_extChartAt_source state.1) state.2).symm

noncomputable def IsGlobalGeodesic (curve : ℝ → M) : Prop :=
  ∃ (p : M) (velocity : TangentSpace I p),
    curve = geodesic (I := I) (M := M) p velocity

noncomputable def FieldAlongTwiceDifferentiableAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) : Prop :=
  FieldAlongDifferentiableAt (I := I) curve field time ∧
    FieldAlongDifferentiableAt (I := I) curve
      (fun s => covariantDerivativeAlong (I := I) (M := M) curve field s) time

noncomputable def IsJacobiFieldOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (times : Set ℝ) : Prop :=
  IsGlobalGeodesic (I := I) (M := M) curve ∧
    ∀ time ∈ times,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time ∧
        covariantDerivativeAlong (I := I) (M := M) curve
            (fun s => covariantDerivativeAlong (I := I) (M := M) curve field s) time +
          curvatureAt (I := I) cov htor (curve time) (field time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) = 0

noncomputable def IsJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) : Prop :=
  IsJacobiFieldOn (I := I) (M := M) cov htor curve field Set.univ

structure JacobiStateAlong (curve : ℝ → M) where
  position : FieldAlong (I := I) curve
  derivative : FieldAlong (I := I) curve

noncomputable def IsJacobiStateEquationAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve) (time : ℝ) : Prop :=
  covariantDerivativeAlong (I := I) (M := M) curve state.position time =
      state.derivative time ∧
    covariantDerivativeAlong (I := I) (M := M) curve state.derivative time +
      curvatureAt (I := I) cov htor (curve time) (state.position time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) = 0

noncomputable def jacobiCoordinateStateDerivative
    (p : M) (position velocity : E) (state : E × E) : E × E :=
  (state.2 - Submission.GeodesicODE.christoffel I M p position velocity state.1,
    -Submission.GeodesicODE.christoffel I M p position velocity state.2 -
      coordinateCurvature (I := I) (M := M) p position state.1 velocity velocity)

noncomputable def jacobiCoordinateStateDerivativeSmooth
    (p : M) (position velocity : E) (state : E × E) : E × E :=
  (state.2 - Submission.GeodesicODE.christoffel I M p position velocity state.1,
    -Submission.GeodesicODE.christoffel I M p position velocity state.2 -
      coordinateCurvatureJointFormula (I := I) (M := M)
        p position state.1 velocity velocity)

noncomputable def jacobiCoordinateVectorField
    (p : M) (position velocity : ℝ → E) (state : ℝ × (E × E)) : ℝ × (E × E) :=
  (1, jacobiCoordinateStateDerivative (I := I) (M := M) p
    (position state.1) (velocity state.1) state.2)

noncomputable def IsJacobiCoordinateStateAt
    (p : M) (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve)
    (time : ℝ) : Prop :=
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let coordinateState := fun s =>
    (fieldAlongCoordinate (I := I) p curve state.position s,
      fieldAlongCoordinate (I := I) p curve state.derivative s)
  deriv coordinateState time =
    jacobiCoordinateStateDerivative (I := I) (M := M) p
      (position time) (velocity time) (coordinateState time)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fderiv_coordinateField_apply
    (p : M) {position : E} (hposition : position ∈ (extChartAt I p).target)
    (velocity : E) (variation : E × E) :
    fderiv ℝ (Submission.GeodesicODE.coordinateField I M p)
        (position, velocity) variation =
      (variation.2,
        -(fderiv ℝ (Submission.GeodesicODE.christoffel I M p) position
              variation.1 velocity velocity +
          Submission.GeodesicODE.christoffel I M p position
            variation.2 velocity +
          Submission.GeodesicODE.christoffel I M p position
            velocity variation.2)) := by
  let christoffel := Submission.GeodesicODE.christoffel I M p
  let state : E × E := (position, velocity)
  have hchristoffel : DifferentiableAt ℝ christoffel position :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      position hposition).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hposition)).differentiableAt (by norm_num)
  have hchristoffelState : HasFDerivAt
      (fun input : E × E => christoffel input.1)
      ((fderiv ℝ christoffel position).comp (ContinuousLinearMap.fst ℝ E E)) state := by
    have hcomp := HasFDerivAt.comp
      (𝕜 := ℝ) (E := E × E) (F := E) (G := E →L[ℝ] E →L[ℝ] E)
      (f := fun input : E × E => input.1)
      (f' := ContinuousLinearMap.fst ℝ E E)
      (g := christoffel) (g' := fderiv ℝ christoffel position)
      state hchristoffel.hasFDerivAt hasFDerivAt_fst
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hvelocity : HasFDerivAt (fun input : E × E => input.2)
      (ContinuousLinearMap.snd ℝ E E) state := hasFDerivAt_snd
  have hacceleration := (hchristoffelState.clm_apply hvelocity).clm_apply hvelocity
  have hfield := hvelocity.prodMk hacceleration.neg
  have hderivative := congrArg
    (fun derivative : (E × E) →L[ℝ] (E × E) => derivative variation)
    hfield.fderiv
  change fderiv ℝ (fun input : E × E =>
      (input.2, (-(fun current : E × E =>
        christoffel current.1 current.2 current.2)) input)) state variation = _
  rw [hderivative]
  apply Prod.ext
  · rfl
  · simp only [ContinuousLinearMap.prod_apply]
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    dsimp only [state, christoffel]
    rw [show (ContinuousLinearMap.snd ℝ E E) variation = variation.2 by rfl,
      show (ContinuousLinearMap.fst ℝ E E) variation = variation.1 by rfl]
    abel

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fderiv_christoffel_symm
    (p : M) {position : E} (hposition : position ∈ (extChartAt I p).target)
    (direction first second : E) :
    fderiv ℝ (Submission.GeodesicODE.christoffel I M p) position
        direction first second =
      fderiv ℝ (Submission.GeodesicODE.christoffel I M p) position
        direction second first := by
  let christoffel := Submission.GeodesicODE.christoffel I M p
  have heventually : (fun point => christoffel point first second) =ᶠ[𝓝 position]
      (fun point => christoffel point second first) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hposition] with point hpoint
    exact Submission.NormalNeighborhood.christoffel_symm
      I M p point hpoint first second
  have hderivative := congrArg (fun derivative : E →L[ℝ] E => derivative direction)
    heventually.fderiv_eq
  rw [fderiv_christoffel_apply_const (I := I) (M := M) p hposition,
    fderiv_christoffel_apply_const (I := I) (M := M) p hposition] at hderivative
  exact hderivative

noncomputable def variationJacobiCoordinateState
    (p : M) (orbit variation : E × E) : E × E :=
  (variation.1, variation.2 +
    Submission.GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem variationJacobiCoordinateState_hasDerivAt
    (p : M) (orbit variation : ℝ → E × E) (time : ℝ)
    (hposition : (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time)
    (hvariation : HasDerivAt variation
      (fderiv ℝ (Submission.GeodesicODE.coordinateField I M p)
        (orbit time) (variation time)) time) :
    HasDerivAt
      (fun current => variationJacobiCoordinateState
        (I := I) (M := M) p (orbit current) (variation current))
      (jacobiCoordinateStateDerivative (I := I) (M := M) p
        (orbit time).1 (orbit time).2
        (variationJacobiCoordinateState
          (I := I) (M := M) p (orbit time) (variation time))) time := by
  let christoffel := Submission.GeodesicODE.christoffel I M p
  have hlinearization := fderiv_coordinateField_apply
    (I := I) (M := M) p hposition (orbit time).2 (variation time)
  have hvariation' := hvariation.congr_deriv hlinearization
  have horbitPosition : HasDerivAt (fun current => (orbit current).1)
      (orbit time).2 time := by
    have hcomp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
      time horbit
    have hderivative : HasDerivAt (Prod.fst ∘ orbit) (orbit time).2 time := by
      simpa [Submission.GeodesicODE.coordinateField] using hcomp
    exact hderivative.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have horbitVelocity : HasDerivAt (fun current => (orbit current).2)
      (-christoffel (orbit time).1 (orbit time).2 (orbit time).2) time := by
    have hcomp := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt
      time horbit
    have hderivative : HasDerivAt (Prod.snd ∘ orbit)
        (-christoffel (orbit time).1 (orbit time).2 (orbit time).2) time := by
      simpa [Submission.GeodesicODE.coordinateField, christoffel] using hcomp
    exact hderivative.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hvariationPosition : HasDerivAt (fun current => (variation current).1)
      (variation time).2 time := by
    exact hvariation'.fst
  have hvariationVelocity : HasDerivAt (fun current => (variation current).2)
      (-(fderiv ℝ (Submission.GeodesicODE.christoffel I M p) (orbit time).1
            (variation time).1 (orbit time).2 (orbit time).2 +
        Submission.GeodesicODE.christoffel I M p (orbit time).1
          (variation time).2 (orbit time).2 +
        Submission.GeodesicODE.christoffel I M p (orbit time).1
          (orbit time).2 (variation time).2)) time := by
    exact hvariation'.snd
  have hchristoffel : DifferentiableAt ℝ christoffel (orbit time).1 :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      (orbit time).1 hposition).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hposition)).differentiableAt (by norm_num)
  have hchristoffelComp := HasFDerivAt.comp_hasDerivAt
    (f := fun current => (orbit current).1) (l := christoffel)
    time hchristoffel.hasFDerivAt horbitPosition
  have hchristoffelAlong : HasDerivAt
      (fun current => christoffel (orbit current).1)
      (fderiv ℝ christoffel (orbit time).1 (orbit time).2) time :=
    hchristoffelComp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hconnection :=
    (hchristoffelAlong.clm_apply horbitVelocity).clm_apply hvariationPosition
  have hstate := hvariationPosition.prodMk (hvariationVelocity.add hconnection)
  apply hstate.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv
  dsimp only [jacobiCoordinateStateDerivative, variationJacobiCoordinateState,
    christoffel]
  rw [coordinateCurvature_eq_smoothFormula (I := I) (M := M) p hposition]
  dsimp only [coordinateCurvatureSmoothFormula]
  rw [← fderiv_christoffel_symm (I := I) (M := M) p hposition
    (orbit time).2 (orbit time).2 (variation time).1]
  rw [← Submission.NormalNeighborhood.christoffel_symm I M p (orbit time).1
    hposition (orbit time).2 (variation time).1]
  rw [← Submission.NormalNeighborhood.christoffel_symm I M p (orbit time).1
    hposition
      (christoffel (orbit time).1 (orbit time).2 (orbit time).2)
      (variation time).1]
  rw [Submission.NormalNeighborhood.christoffel_symm I M p (orbit time).1
    hposition (variation time).2 (orbit time).2]
  dsimp only [christoffel]
  simp only [map_add, map_neg, add_apply, neg_apply]
  apply Prod.ext
  · abel_nf
  · abel_nf

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_variationJacobiCoordinateState_hasDerivAt
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {time : ℝ}
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    HasDerivAt
      (fun current => variationJacobiCoordinateState
        (I := I) (M := M) p
          (package.jointFlow (initial, current))
          (package.initialVariationAt I M p initial current direction))
      (jacobiCoordinateStateDerivative (I := I) (M := M) p
        (package.jointFlow (initial, time)).1
        (package.jointFlow (initial, time)).2
        (variationJacobiCoordinateState (I := I) (M := M) p
          (package.jointFlow (initial, time))
          (package.initialVariationAt I M p initial time direction))) time := by
  let timeIcc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := ⟨time, Ioo_subset_Icc_self htime⟩
  let timeIoo : Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := ⟨time, htime⟩
  have horbit := package.jointFlow_time_hasDerivAt
    I M p initial hinitial timeIoo
  have hvariationWithin := package.initialVariationAt_hasDerivWithinAt
    I M p initial hinitial time timeIcc.2
  have hvariationOperator := hvariationWithin.hasDerivAt
    (Icc_mem_nhds htime.1 htime.2)
  have hvariationEvaluated := hvariationOperator.clm_apply
    (hasDerivAt_const time direction)
  have hvariation : HasDerivAt
      (fun current => package.initialVariationAt I M p initial current direction)
      (fderiv ℝ (Submission.GeodesicODE.coordinateField I M p)
        (package.jointFlow (initial, time))
        (package.initialVariationAt I M p initial time direction)) time := by
    rw [package.jointFlow_eq_selected,
      Set.projIcc_of_mem (by linarith [package.variation.ε_pos]) timeIcc.2]
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      hvariationEvaluated
  have hposition : (package.jointFlow (initial, time)).1 ∈
      (extChartAt I p).target := by
    rw [package.jointFlow_eq_selected,
      Set.projIcc_of_mem (by linarith [package.variation.ε_pos]) timeIcc.2]
    exact (package.selected_mem_chart initial hinitial timeIcc).1
  exact variationJacobiCoordinateState_hasDerivAt
    (I := I) (M := M) p
      (fun current => package.jointFlow (initial, current))
      (fun current => package.initialVariationAt I M p initial current direction)
      time hposition horbit hvariation

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem jacobiCoordinateVectorField_contDiffAt
    (p : M) (position velocity : ℝ → E) (time : ℝ) (state : E × E)
    (hpositionTarget : position time ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time)
    (hvelocity : ContDiffAt ℝ 1 velocity time) :
    ContDiffAt ℝ 1
      (jacobiCoordinateVectorField (I := I) (M := M) p position velocity)
      (time, state) := by
  let christoffel := Submission.GeodesicODE.christoffel I M p
  let positionPair : ℝ × (E × E) → E := fun input => position input.1
  let velocityPair : ℝ × (E × E) → E := fun input => velocity input.1
  let first : ℝ × (E × E) → E := fun input => input.2.1
  let second : ℝ × (E × E) → E := fun input => input.2.2
  have hpositionPair : ContDiffAt ℝ 1 positionPair (time, state) :=
    hposition.comp (time, state) contDiffAt_fst
  have hvelocityPair : ContDiffAt ℝ 1 velocityPair (time, state) :=
    hvelocity.comp (time, state) contDiffAt_fst
  have hfirst : ContDiffAt ℝ 1 first (time, state) := contDiffAt_snd.fst
  have hsecond : ContDiffAt ℝ 1 second (time, state) := contDiffAt_snd.snd
  have hchristoffel : ContDiffAt ℝ ∞ christoffel (position time) :=
    ((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      (position time) hpositionTarget).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)
  have hchristoffelPair : ContDiffAt ℝ 1
      (fun input : ℝ × (E × E) => christoffel (positionPair input)) (time, state) :=
    by
      have hcomp := (hchristoffel.of_le (by norm_num)).comp (time, state) hpositionPair
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hgammaFirst : ContDiffAt ℝ 1
      (fun input => christoffel (positionPair input) (velocityPair input) (first input))
      (time, state) :=
    (hchristoffelPair.clm_apply hvelocityPair).clm_apply hfirst
  have hgammaSecond : ContDiffAt ℝ 1
      (fun input => christoffel (positionPair input) (velocityPair input) (second input))
      (time, state) :=
    (hchristoffelPair.clm_apply hvelocityPair).clm_apply hsecond
  let uncurried := christoffelUncurried (I := I) (M := M) p
  let derivativeFirstPoint : ℝ × (E × E) → E × (E × E) := fun input =>
    (positionPair input, (velocityPair input, velocityPair input))
  let derivativeSecondPoint : ℝ × (E × E) → E × (E × E) := fun input =>
    (positionPair input, (first input, velocityPair input))
  let derivativeFirstDirection : ℝ × (E × E) → E × (E × E) := fun input =>
    (first input, (0, 0))
  let derivativeSecondDirection : ℝ × (E × E) → E × (E × E) := fun input =>
    (velocityPair input, (0, 0))
  have hderivativeFirstPoint : ContDiffAt ℝ 1 derivativeFirstPoint (time, state) :=
    hpositionPair.prodMk (hvelocityPair.prodMk hvelocityPair)
  have hderivativeSecondPoint : ContDiffAt ℝ 1 derivativeSecondPoint (time, state) :=
    hpositionPair.prodMk (hfirst.prodMk hvelocityPair)
  have hderivativeFirstDirection : ContDiffAt ℝ 1 derivativeFirstDirection (time, state) :=
    hfirst.prodMk (contDiffAt_const.prodMk contDiffAt_const)
  have hderivativeSecondDirection : ContDiffAt ℝ 1 derivativeSecondDirection (time, state) :=
    hvelocityPair.prodMk (contDiffAt_const.prodMk contDiffAt_const)
  have huncurriedFirst : ContDiffAt ℝ ∞ uncurried
      (position time, (velocity time, velocity time)) :=
    christoffelUncurried_contDiffAt (I := I) (M := M) p _ hpositionTarget
  have huncurriedSecond : ContDiffAt ℝ ∞ uncurried
      (position time, (state.1, velocity time)) :=
    christoffelUncurried_contDiffAt (I := I) (M := M) p _ hpositionTarget
  have huncurriedDerivativeFirst : ContDiffAt ℝ 1 (fderiv ℝ uncurried)
      (position time, (velocity time, velocity time)) :=
    (huncurriedFirst.fderiv_right (m := ∞) (by simp)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have huncurriedDerivativeSecond : ContDiffAt ℝ 1 (fderiv ℝ uncurried)
      (position time, (state.1, velocity time)) :=
    (huncurriedSecond.fderiv_right (m := ∞) (by simp)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have huncurriedDerivativeFirstPair : ContDiffAt ℝ 1
      (fun input => fderiv ℝ uncurried (derivativeFirstPoint input)) (time, state) := by
    have hcomp := huncurriedDerivativeFirst.comp (time, state) hderivativeFirstPoint
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have huncurriedDerivativeSecondPair : ContDiffAt ℝ 1
      (fun input => fderiv ℝ uncurried (derivativeSecondPoint input)) (time, state) := by
    have hcomp := huncurriedDerivativeSecond.comp (time, state) hderivativeSecondPoint
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hderivativeFirst : ContDiffAt ℝ 1
      (fun input => fderiv ℝ uncurried (derivativeFirstPoint input)
        (derivativeFirstDirection input)) (time, state) :=
    huncurriedDerivativeFirstPair.clm_apply hderivativeFirstDirection
  have hderivativeSecond : ContDiffAt ℝ 1
      (fun input => fderiv ℝ uncurried (derivativeSecondPoint input)
        (derivativeSecondDirection input)) (time, state) :=
    huncurriedDerivativeSecondPair.clm_apply hderivativeSecondDirection
  have hquadraticFirst : ContDiffAt ℝ 1
      (fun input => christoffel (positionPair input) (first input)
        (christoffel (positionPair input) (velocityPair input) (velocityPair input)))
      (time, state) :=
    (hchristoffelPair.clm_apply hfirst).clm_apply
      ((hchristoffelPair.clm_apply hvelocityPair).clm_apply hvelocityPair)
  have hquadraticSecond : ContDiffAt ℝ 1
      (fun input => christoffel (positionPair input) (velocityPair input)
        (christoffel (positionPair input) (first input) (velocityPair input)))
      (time, state) :=
    (hchristoffelPair.clm_apply hvelocityPair).clm_apply
      ((hchristoffelPair.clm_apply hfirst).clm_apply hvelocityPair)
  have hcurvature : ContDiffAt ℝ 1
      (fun input => coordinateCurvatureJointFormula (I := I) (M := M) p
        (positionPair input) (first input) (velocityPair input) (velocityPair input))
      (time, state) := by
    exact (hderivativeFirst.sub hderivativeSecond).add hquadraticFirst |>.sub hquadraticSecond
  let smoothField : ℝ × (E × E) → ℝ × (E × E) := fun input =>
    (1, jacobiCoordinateStateDerivativeSmooth (I := I) (M := M) p
      (positionPair input) (velocityPair input) input.2)
  have hsmooth : ContDiffAt ℝ 1 smoothField (time, state) := by
    apply contDiffAt_const.prodMk
    exact (hsecond.sub hgammaFirst).prodMk (hgammaSecond.neg.sub hcurvature)
  have htarget : ∀ᶠ input in 𝓝 (time, state),
      positionPair input ∈ (extChartAt I p).target :=
    hpositionPair.continuousAt ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [htarget] with input hinput
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · dsimp only [smoothField, jacobiCoordinateVectorField,
        jacobiCoordinateStateDerivative, jacobiCoordinateStateDerivativeSmooth,
        positionPair, velocityPair, first, second]
      rw [coordinateCurvature_eq_jointFormula (I := I) (M := M) p hinput]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem exists_local_jacobiCoordinateState
    (p : M) (position velocity : ℝ → E) (time₀ : ℝ) (state₀ : E × E)
    (hpositionTarget : position time₀ ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time₀)
    (hvelocity : ContDiffAt ℝ 1 velocity time₀) :
    ∃ state : ℝ → E × E, state time₀ = state₀ ∧
      ∀ᶠ time in 𝓝 time₀,
        HasDerivAt state
          (jacobiCoordinateStateDerivative (I := I) (M := M) p
            (position time) (velocity time) (state time)) time := by
  let vectorField := jacobiCoordinateVectorField (I := I) (M := M) p position velocity
  have hvectorField : ContDiffAt ℝ 1 vectorField (time₀, state₀) :=
    jacobiCoordinateVectorField_contDiffAt (I := I) (M := M)
      p position velocity time₀ state₀ hpositionTarget hposition hvelocity
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨flow, hflow⟩ := hvectorField.exists_eventually_eq_hasDerivAt 0
  have horbit : ∀ᶠ time in 𝓝 (0 : ℝ),
      flow (time₀, state₀) 0 = (time₀, state₀) ∧
        HasDerivAt (flow (time₀, state₀))
          (vectorField (flow (time₀, state₀) time)) time :=
    hflow.curry.self_of_nhds
  let orbit := flow (time₀, state₀)
  have horbitInitial : orbit 0 = (time₀, state₀) :=
    (horbit.self_of_nhds).1
  have hfirstDerivative : ∀ᶠ time in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (orbit s).1) 1 time := by
    filter_upwards [horbit] with time htime
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivAt
      time htime.2
    have h' := hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    apply h'.congr_deriv
    rfl
  have hidDerivative : ∀ᶠ time in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ => time₀ + s) 1 time :=
    Filter.Eventually.of_forall fun time => by
      simpa using (hasDerivAt_id time).const_add time₀
  have hfirstEq : (fun s => (orbit s).1) =ᶠ[𝓝 0] (fun s : ℝ => time₀ + s) := by
    apply ODE_solution_unique_of_eventually
      (K := 0) (s := fun _ => Set.univ) (v := fun _ _ => (1 : ℝ))
    · exact Filter.Eventually.of_forall fun _ =>
        (LipschitzWith.const 1).lipschitzOnWith
    · filter_upwards [hfirstDerivative] with time htime
      exact ⟨by simpa using htime, Set.mem_univ _⟩
    · filter_upwards [hidDerivative] with time htime
      exact ⟨by simpa using htime, Set.mem_univ _⟩
    · simp only [horbitInitial, add_zero]
  let state : ℝ → E × E := fun time => (orbit (time - time₀)).2
  refine ⟨state, ?_, ?_⟩
  · simp only [state, sub_self, horbitInitial]
  have hshift : Filter.Tendsto (fun time : ℝ => time - time₀) (𝓝 time₀) (𝓝 0) := by
    have hcontinuous : ContinuousAt (fun time : ℝ => time - time₀) time₀ := by
      fun_prop
    simpa [ContinuousAt] using hcontinuous
  filter_upwards [hshift.eventually horbit, hshift.eventually hfirstEq] with time hODE htimeEq
  have hsecond := (ContinuousLinearMap.snd ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivAt
    (time - time₀) hODE.2
  have hsub : HasDerivAt (fun s : ℝ => s - time₀) 1 time :=
    (hasDerivAt_id time).sub_const time₀
  have htranslated := hsecond.scomp time hsub
  change HasDerivAt state
    (jacobiCoordinateStateDerivative (I := I) (M := M) p
      (position time) (velocity time) (state time)) time
  apply htranslated.congr_deriv
  simp only [one_smul]
  change jacobiCoordinateStateDerivative (I := I) (M := M) p
      (position ((orbit (time - time₀)).1))
      (velocity ((orbit (time - time₀)).1)) (orbit (time - time₀)).2 =
    jacobiCoordinateStateDerivative (I := I) (M := M) p
      (position time) (velocity time) (orbit (time - time₀)).2
  rw [htimeEq]
  ring_nf

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem local_jacobiCoordinateState_unique
    (p : M) (position velocity : ℝ → E) (first second : ℝ → E × E) (time₀ : ℝ)
    (hpositionTarget : position time₀ ∈ (extChartAt I p).target)
    (hposition : ContDiffAt ℝ 1 position time₀)
    (hvelocity : ContDiffAt ℝ 1 velocity time₀)
    (hfirst : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt first
        (jacobiCoordinateStateDerivative (I := I) (M := M) p
          (position time) (velocity time) (first time)) time)
    (hsecond : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt second
        (jacobiCoordinateStateDerivative (I := I) (M := M) p
          (position time) (velocity time) (second time)) time)
    (hinitial : first time₀ = second time₀) :
    first =ᶠ[𝓝 time₀] second := by
  let vectorField := jacobiCoordinateVectorField (I := I) (M := M) p position velocity
  have hvectorField : ContDiffAt ℝ 1 vectorField (time₀, first time₀) :=
    jacobiCoordinateVectorField_contDiffAt (I := I) (M := M)
      p position velocity time₀ (first time₀) hpositionTarget hposition hvelocity
  obtain ⟨K, neighborhood, hneighborhood, hlipschitz⟩ :=
    hvectorField.exists_lipschitzOnWith
  have hfirstAt := hfirst.self_of_nhds
  have hsecondAt := hsecond.self_of_nhds
  have hfirstPair : ContinuousAt (fun time => (time, first time)) time₀ :=
    continuousAt_id.prodMk hfirstAt.continuousAt
  have hsecondPair : ContinuousAt (fun time => (time, second time)) time₀ :=
    continuousAt_id.prodMk hsecondAt.continuousAt
  have hfirstMem : ∀ᶠ time in 𝓝 time₀, (time, first time) ∈ neighborhood :=
    hfirstPair hneighborhood
  have hsecondMem : ∀ᶠ time in 𝓝 time₀, (time, second time) ∈ neighborhood := by
    have hcenter : (time₀, second time₀) = (time₀, first time₀) := by rw [hinitial]
    rw [← hcenter] at hneighborhood
    exact hsecondPair hneighborhood
  have hfirstOrbit : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt (fun s => (s, first s)) (vectorField (time, first time)) time := by
    filter_upwards [hfirst] with time htime
    exact (hasDerivAt_id time).prodMk htime
  have hsecondOrbit : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt (fun s => (s, second s)) (vectorField (time, second time)) time := by
    filter_upwards [hsecond] with time htime
    exact (hasDerivAt_id time).prodMk htime
  have hunique := ODE_solution_unique_of_eventually
    (K := K) (s := fun _ => neighborhood) (v := fun _ point => vectorField point)
    (f := fun time => (time, first time)) (g := fun time => (time, second time))
    (Filter.Eventually.of_forall fun _ => hlipschitz)
    (by
      filter_upwards [hfirstOrbit, hfirstMem] with time horbit hmem
      exact ⟨horbit, hmem⟩)
    (by
      filter_upwards [hsecondOrbit, hsecondMem] with time horbit hmem
      exact ⟨horbit, hmem⟩)
    (by rw [hinitial])
  filter_upwards [hunique] with time heq
  exact congrArg Prod.snd heq


theorem isJacobiStateEquationAt_iff_coordinate
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve)
    (time : ℝ) (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hposition : DifferentiableAt ℝ (curveCoordinate (I := I) p curve) time)
    (hstatePosition : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve state.position) time)
    (hstateDerivative : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve state.derivative) time) :
    IsJacobiStateEquationAt (I := I) (M := M) cov htor curve state time ↔
      IsJacobiCoordinateStateAt (I := I) (M := M) p curve state time := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let first := fieldAlongCoordinate (I := I) p curve state.position
  let second := fieldAlongCoordinate (I := I) p curve state.derivative
  let coordinateState : ℝ → E × E := fun s => (first s, second s)
  let christoffel := Submission.GeodesicODE.christoffel I M p
  let curvature := coordinateCurvature (I := I) (M := M) p
    (position time) (first time) (velocity time) (velocity time)
  let trivialization := trivializationAt E (TangentSpace I) p
  have hbase : curve time ∈ trivialization.baseSet := by
    simpa [trivialization, extChartAt_source] using hsource
  let coordinate := trivialization.linearEquivAt ℝ (curve time) hbase
  have hpair : deriv coordinateState time =
      (deriv first time, deriv second time) := by
    exact (hstatePosition.hasDerivAt.prodMk hstateDerivative.hasDerivAt).deriv
  have hfirstDerivative := fieldAlongCoordinate_covariantDerivativeAlong
    (I := I) (M := M) p curve state.position time hcurve hsource hposition hstatePosition
  have hsecondDerivative := fieldAlongCoordinate_covariantDerivativeAlong
    (I := I) (M := M) p curve state.derivative time hcurve hsource hposition
      hstateDerivative
  have hfirstDerivative' :
      fieldAlongCoordinate (I := I) p curve
          (fun s => covariantDerivativeAlong (I := I) (M := M) curve state.position s)
          time =
        deriv first time + christoffel (position time) (velocity time) (first time) := by
    simpa only [covariantCoordinateDerivative, position, velocity, first, christoffel] using
      hfirstDerivative
  have hsecondDerivative' :
      fieldAlongCoordinate (I := I) p curve
          (fun s => covariantDerivativeAlong (I := I) (M := M) curve state.derivative s)
          time =
        deriv second time + christoffel (position time) (velocity time) (second time) := by
    simpa only [covariantCoordinateDerivative, position, velocity, second, christoffel] using
      hsecondDerivative
  have hfirstValue : Submission.GeodesicODE.modelToTangent I p (curve time)
      (first time) = state.position time := by
    exact modelToTangent_coordinate p (curve time) hbase (state.position time)
  have hsecondValue : Submission.GeodesicODE.modelToTangent I p (curve time)
      (second time) = state.derivative time := by
    exact modelToTangent_coordinate p (curve time) hbase (state.derivative time)
  have hvelocityValue : Submission.GeodesicODE.modelToTangent I p (curve time)
      (velocity time) = curveVelocity (I := I) curve time := by
    exact (curveVelocity_eq_modelToTangent (I := I) (M := M)
      p curve time hcurve hsource hposition).symm
  have hcurvatureValue : Submission.GeodesicODE.modelToTangent I p (curve time) curvature =
      curvatureAt (I := I) cov htor (curve time) (state.position time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) := by
    rw [show curvature = coordinateCurvature (I := I) (M := M) p
        (extChartAt I p (curve time)) (first time) (velocity time) (velocity time) by rfl]
    rw [coordinateCurvature_eq_curvatureAt_inChart
      (I := I) (M := M) cov htor hmet p (curve time) hsource]
    rw [hfirstValue, hvelocityValue]
  have hcurvatureCoordinate : coordinate
      (curvatureAt (I := I) cov htor (curve time) (state.position time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)) =
      curvature := by
    rw [← hcurvatureValue]
    exact coordinate_modelToTangent (I := I) p (curve time) hbase curvature
  constructor
  · rintro ⟨hfirstEquation, hsecondEquation⟩
    have hfirstCoordinate := congrArg coordinate hfirstEquation
    have hsecondCoordinate := congrArg coordinate hsecondEquation
    change fieldAlongCoordinate (I := I) p curve
        (fun s => covariantDerivativeAlong (I := I) (M := M) curve state.position s)
          time = second time at hfirstCoordinate
    rw [hfirstDerivative'] at hfirstCoordinate
    change coordinate
        (covariantDerivativeAlong (I := I) (M := M) curve state.derivative time +
          curvatureAt (I := I) cov htor (curve time) (state.position time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)) =
      coordinate 0 at hsecondCoordinate
    rw [map_add, map_zero] at hsecondCoordinate
    change fieldAlongCoordinate (I := I) p curve
        (fun s => covariantDerivativeAlong (I := I) (M := M) curve state.derivative s)
          time + _ = 0 at hsecondCoordinate
    rw [hsecondDerivative', hcurvatureCoordinate] at hsecondCoordinate
    unfold IsJacobiCoordinateStateAt
    dsimp only [position, velocity, coordinateState, first, second]
    rw [show deriv (fun s => (first s, second s)) time =
        (deriv first time, deriv second time) from hpair]
    apply Prod.ext
    · change deriv first time = second time -
        christoffel (position time) (velocity time) (first time)
      rw [← hfirstCoordinate]
      abel
    · change deriv second time =
        -christoffel (position time) (velocity time) (second time) - curvature
      calc
        deriv second time =
            (deriv second time + christoffel (position time) (velocity time) (second time) +
              curvature) - christoffel (position time) (velocity time) (second time) -
              curvature := by abel
        _ = 0 - christoffel (position time) (velocity time) (second time) - curvature := by
          rw [hsecondCoordinate]
        _ = -christoffel (position time) (velocity time) (second time) - curvature := by abel
  · intro hcoordinate
    unfold IsJacobiCoordinateStateAt at hcoordinate
    dsimp only [position, velocity, coordinateState, first, second] at hcoordinate
    rw [show deriv (fun s => (first s, second s)) time =
        (deriv first time, deriv second time) from hpair] at hcoordinate
    have hfirstCoordinate := congrArg Prod.fst hcoordinate
    have hsecondCoordinate := congrArg Prod.snd hcoordinate
    simp only [jacobiCoordinateStateDerivative] at hfirstCoordinate hsecondCoordinate
    constructor
    · apply coordinate.injective
      change fieldAlongCoordinate (I := I) p curve
          (fun s => covariantDerivativeAlong (I := I) (M := M) curve state.position s)
            time = second time
      rw [hfirstDerivative']
      rw [hfirstCoordinate]
      abel
    · apply coordinate.injective
      rw [map_add, map_zero]
      change fieldAlongCoordinate (I := I) p curve
          (fun s => covariantDerivativeAlong (I := I) (M := M) curve state.derivative s)
            time + _ = 0
      rw [hsecondDerivative', hcurvatureCoordinate]
      rw [hsecondCoordinate]
      abel

theorem exists_local_jacobiStateAlongInChart
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) (time₀ : ℝ)
    (positionValue₀ derivativeValue₀ : TangentSpace I (curve time₀))
    (hcurve : Continuous curve)
    (hsource : curve time₀ ∈ (extChartAt I p).source)
    (hposition : ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time₀) :
    ∃ state : JacobiStateAlong (I := I) curve,
      state.position time₀ = positionValue₀ ∧
        state.derivative time₀ = derivativeValue₀ ∧
          ∀ᶠ time in 𝓝 time₀,
            FieldAlongDifferentiableAt (I := I) curve state.position time ∧
              FieldAlongDifferentiableAt (I := I) curve state.derivative time ∧
                IsJacobiStateEquationAt (I := I) (M := M)
                  cov htor curve state time := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let trivialization := trivializationAt E (TangentSpace I) p
  let initialState : E × E :=
    ((trivialization ⟨curve time₀, positionValue₀⟩).2,
      (trivialization ⟨curve time₀, derivativeValue₀⟩).2)
  have hpositionTarget : position time₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hsource
  have hpositionOne : ContDiffAt ℝ 1 position time₀ := hposition.of_le (by norm_num)
  have hvelocity : ContDiffAt ℝ 1 velocity time₀ := by
    have hderivative := (hposition.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    change ContDiffAt ℝ 1 (fun time => fderiv ℝ position time 1) time₀
    simpa only [position] using hderivative
  obtain ⟨coordinateState, hcoordinateInitial, hcoordinateODE⟩ :=
    exists_local_jacobiCoordinateState (I := I) (M := M)
      p position velocity time₀ initialState hpositionTarget hpositionOne hvelocity
  let state : JacobiStateAlong (I := I) curve := {
    position := fun time =>
      Submission.GeodesicODE.modelToTangent I p (curve time) (coordinateState time).1
    derivative := fun time =>
      Submission.GeodesicODE.modelToTangent I p (curve time) (coordinateState time).2 }
  let times := curve ⁻¹' (extChartAt I p).source
  have htimesOpen : IsOpen times := (isOpen_extChartAt_source p).preimage hcurve
  have htime₀ : time₀ ∈ times := hsource
  have htimes : times ∈ 𝓝 time₀ := htimesOpen.mem_nhds htime₀
  have hpositionNear : ∀ᶠ time in 𝓝 time₀, ContDiffAt ℝ 2 position time :=
    hposition.eventually (by norm_num)
  have hcoordinatePositionOn : ∀ time ∈ times,
      fieldAlongCoordinate (I := I) p curve state.position time = (coordinateState time).1 := by
    intro time htime
    exact coordinate_modelToTangent (I := I) p (curve time)
      (by simpa [times, extChartAt_source] using htime) (coordinateState time).1
  have hcoordinateDerivativeOn : ∀ time ∈ times,
      fieldAlongCoordinate (I := I) p curve state.derivative time = (coordinateState time).2 := by
    intro time htime
    exact coordinate_modelToTangent (I := I) p (curve time)
      (by simpa [times, extChartAt_source] using htime) (coordinateState time).2
  have hcoordinatePositionGerm (time : ℝ) (htime : time ∈ times) :
      fieldAlongCoordinate (I := I) p curve state.position =ᶠ[𝓝 time]
        (fun s => (coordinateState s).1) := by
    filter_upwards [htimesOpen.mem_nhds htime] with s hs
    exact hcoordinatePositionOn s hs
  have hcoordinateDerivativeGerm (time : ℝ) (htime : time ∈ times) :
      fieldAlongCoordinate (I := I) p curve state.derivative =ᶠ[𝓝 time]
        (fun s => (coordinateState s).2) := by
    filter_upwards [htimesOpen.mem_nhds htime] with s hs
    exact hcoordinateDerivativeOn s hs
  refine ⟨state, ?_, ?_, ?_⟩
  · change Submission.GeodesicODE.modelToTangent I p (curve time₀)
      (coordinateState time₀).1 = positionValue₀
    rw [hcoordinateInitial]
    exact modelToTangent_coordinate p (curve time₀)
      (by simpa [extChartAt_source] using hsource) positionValue₀
  · change Submission.GeodesicODE.modelToTangent I p (curve time₀)
      (coordinateState time₀).2 = derivativeValue₀
    rw [hcoordinateInitial]
    exact modelToTangent_coordinate p (curve time₀)
      (by simpa [extChartAt_source] using hsource) derivativeValue₀
  filter_upwards [hcoordinateODE, htimes, hpositionNear] with time hODE htime hpositionAt
  have hpositionGerm := hcoordinatePositionGerm time htime
  have hderivativeGerm := hcoordinateDerivativeGerm time htime
  have hfirstDifferentiable : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve state.position) time :=
    hpositionGerm.differentiableAt_iff.mpr hODE.differentiableAt.fst
  have hsecondDifferentiable : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve state.derivative) time :=
    hderivativeGerm.differentiableAt_iff.mpr hODE.differentiableAt.snd
  refine ⟨⟨p, htime, hfirstDifferentiable⟩,
    ⟨p, htime, hsecondDifferentiable⟩, ?_⟩
  apply (isJacobiStateEquationAt_iff_coordinate
    (I := I) (M := M) cov htor hmet p curve state time hcurve htime
      (hpositionAt.differentiableAt (by norm_num))
      hfirstDifferentiable hsecondDifferentiable).mpr
  unfold IsJacobiCoordinateStateAt
  let intrinsicCoordinateState : ℝ → E × E := fun s =>
    (fieldAlongCoordinate (I := I) p curve state.position s,
      fieldAlongCoordinate (I := I) p curve state.derivative s)
  have hstateGerm : intrinsicCoordinateState =ᶠ[𝓝 time] coordinateState := by
    filter_upwards [hpositionGerm, hderivativeGerm] with s hfirst hsecond
    exact Prod.ext hfirst hsecond
  change deriv intrinsicCoordinateState time =
    jacobiCoordinateStateDerivative (I := I) (M := M) p
      (position time) (velocity time) (intrinsicCoordinateState time)
  rw [hstateGerm.deriv_eq, hstateGerm.self_of_nhds]
  exact hODE.deriv

theorem local_jacobiStateAlongInChart_unique
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M)
    (first second : JacobiStateAlong (I := I) curve) (time₀ : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time₀ ∈ (extChartAt I p).source)
    (hposition : ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time₀)
    (hfirst : ∀ᶠ time in 𝓝 time₀,
      FieldAlongDifferentiableAt (I := I) curve first.position time ∧
        FieldAlongDifferentiableAt (I := I) curve first.derivative time ∧
          IsJacobiStateEquationAt (I := I) (M := M) cov htor curve first time)
    (hsecond : ∀ᶠ time in 𝓝 time₀,
      FieldAlongDifferentiableAt (I := I) curve second.position time ∧
        FieldAlongDifferentiableAt (I := I) curve second.derivative time ∧
          IsJacobiStateEquationAt (I := I) (M := M) cov htor curve second time)
    (hinitialPosition : first.position time₀ = second.position time₀)
    (hinitialDerivative : first.derivative time₀ = second.derivative time₀) :
    first.position =ᶠ[𝓝 time₀] second.position ∧
      first.derivative =ᶠ[𝓝 time₀] second.derivative := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let firstCoordinate : ℝ → E × E := fun time =>
    (fieldAlongCoordinate (I := I) p curve first.position time,
      fieldAlongCoordinate (I := I) p curve first.derivative time)
  let secondCoordinate : ℝ → E × E := fun time =>
    (fieldAlongCoordinate (I := I) p curve second.position time,
      fieldAlongCoordinate (I := I) p curve second.derivative time)
  have hpositionTarget : position time₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hsource
  have hpositionOne : ContDiffAt ℝ 1 position time₀ := hposition.of_le (by norm_num)
  have hvelocity : ContDiffAt ℝ 1 velocity time₀ := by
    have hderivative := (hposition.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    change ContDiffAt ℝ 1 (fun time => fderiv ℝ position time 1) time₀
    simpa only [position] using hderivative
  have hsourceNear : ∀ᶠ time in 𝓝 time₀,
      curve time ∈ (extChartAt I p).source :=
    hcurve.continuousAt ((isOpen_extChartAt_source p).mem_nhds hsource)
  have hpositionNear : ∀ᶠ time in 𝓝 time₀, ContDiffAt ℝ 2 position time :=
    hposition.eventually (by norm_num)
  have hfirstCoordinateODE : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt firstCoordinate
        (jacobiCoordinateStateDerivative (I := I) (M := M) p
          (position time) (velocity time) (firstCoordinate time)) time := by
    filter_upwards [hfirst, hsourceNear, hpositionNear] with time hstate hsourceAt hpositionAt
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, p, hsourceAt,
        hpositionAt.differentiableAt (by norm_num)⟩
    have hfirstPosition : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve first.position) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve first.position time hcurve hsourceAt hcurveDifferentiable).mp
          hstate.1
    have hfirstDerivative : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve first.derivative) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve first.derivative time hcurve hsourceAt hcurveDifferentiable).mp
          hstate.2.1
    have hequation := (isJacobiStateEquationAt_iff_coordinate
      (I := I) (M := M) cov htor hmet p curve first time hcurve hsourceAt
        (hpositionAt.differentiableAt (by norm_num)) hfirstPosition hfirstDerivative).mp
          hstate.2.2
    have hdifferentiable : DifferentiableAt ℝ firstCoordinate time :=
      hfirstPosition.prodMk hfirstDerivative
    rw [← hequation]
    exact hdifferentiable.hasDerivAt
  have hsecondCoordinateODE : ∀ᶠ time in 𝓝 time₀,
      HasDerivAt secondCoordinate
        (jacobiCoordinateStateDerivative (I := I) (M := M) p
          (position time) (velocity time) (secondCoordinate time)) time := by
    filter_upwards [hsecond, hsourceNear, hpositionNear] with time hstate hsourceAt hpositionAt
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, p, hsourceAt,
        hpositionAt.differentiableAt (by norm_num)⟩
    have hsecondPosition : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve second.position) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve second.position time hcurve hsourceAt hcurveDifferentiable).mp
          hstate.1
    have hsecondDerivative : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve second.derivative) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve second.derivative time hcurve hsourceAt hcurveDifferentiable).mp
          hstate.2.1
    have hequation := (isJacobiStateEquationAt_iff_coordinate
      (I := I) (M := M) cov htor hmet p curve second time hcurve hsourceAt
        (hpositionAt.differentiableAt (by norm_num)) hsecondPosition hsecondDerivative).mp
          hstate.2.2
    have hdifferentiable : DifferentiableAt ℝ secondCoordinate time :=
      hsecondPosition.prodMk hsecondDerivative
    rw [← hequation]
    exact hdifferentiable.hasDerivAt
  have hinitialCoordinate : firstCoordinate time₀ = secondCoordinate time₀ := by
    dsimp only [firstCoordinate, secondCoordinate]
    apply Prod.ext
    · change ((trivializationAt E (TangentSpace I) p)
          ⟨curve time₀, first.position time₀⟩).2 =
        ((trivializationAt E (TangentSpace I) p)
          ⟨curve time₀, second.position time₀⟩).2
      rw [hinitialPosition]
    · change ((trivializationAt E (TangentSpace I) p)
          ⟨curve time₀, first.derivative time₀⟩).2 =
        ((trivializationAt E (TangentSpace I) p)
          ⟨curve time₀, second.derivative time₀⟩).2
      rw [hinitialDerivative]
  have hcoordinateEq := local_jacobiCoordinateState_unique
    (I := I) (M := M) p position velocity firstCoordinate secondCoordinate time₀
      hpositionTarget hpositionOne hvelocity hfirstCoordinateODE hsecondCoordinateODE
      hinitialCoordinate
  have hstateEq : ∀ᶠ time in 𝓝 time₀,
      first.position time = second.position time ∧
        first.derivative time = second.derivative time := by
    filter_upwards [hcoordinateEq, hsourceNear] with time hcoordinate hsourceAt
    have hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      simpa [extChartAt_source] using hsourceAt
    have hpositionCoordinate := congrArg Prod.fst hcoordinate
    have hderivativeCoordinate := congrArg Prod.snd hcoordinate
    constructor
    · calc
        first.position time = Submission.GeodesicODE.modelToTangent I p (curve time)
            (fieldAlongCoordinate (I := I) p curve first.position time) :=
          (modelToTangent_coordinate p (curve time) hbase (first.position time)).symm
        _ = Submission.GeodesicODE.modelToTangent I p (curve time)
            (fieldAlongCoordinate (I := I) p curve second.position time) := by
          rw [show fieldAlongCoordinate (I := I) p curve first.position time =
              fieldAlongCoordinate (I := I) p curve second.position time by
            simpa only [firstCoordinate, secondCoordinate] using hpositionCoordinate]
        _ = second.position time :=
          modelToTangent_coordinate p (curve time) hbase (second.position time)
    · calc
        first.derivative time = Submission.GeodesicODE.modelToTangent I p (curve time)
            (fieldAlongCoordinate (I := I) p curve first.derivative time) :=
          (modelToTangent_coordinate p (curve time) hbase (first.derivative time)).symm
        _ = Submission.GeodesicODE.modelToTangent I p (curve time)
            (fieldAlongCoordinate (I := I) p curve second.derivative time) := by
          rw [show fieldAlongCoordinate (I := I) p curve first.derivative time =
              fieldAlongCoordinate (I := I) p curve second.derivative time by
            simpa only [firstCoordinate, secondCoordinate] using hderivativeCoordinate]
        _ = second.derivative time :=
          modelToTangent_coordinate p (curve time) hbase (second.derivative time)
  exact ⟨hstateEq.mono fun _ h => h.1, hstateEq.mono fun _ h => h.2⟩

noncomputable def IsJacobiStateDataAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve) (time : ℝ) : Prop :=
  FieldAlongDifferentiableAt (I := I) curve state.position time ∧
    FieldAlongDifferentiableAt (I := I) curve state.derivative time ∧
      IsJacobiStateEquationAt (I := I) (M := M) cov htor curve state time

noncomputable def IsLocallyJacobiStateOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve) (times : Set ℝ) : Prop :=
  ∀ time ∈ times,
    ∀ᶠ nearby in 𝓝 time,
      IsJacobiStateDataAt (I := I) (M := M) cov htor curve state nearby

noncomputable def jacobiStateAdd
    (curve : ℝ → M) (first second : JacobiStateAlong (I := I) curve) :
    JacobiStateAlong (I := I) curve where
  position time := first.position time + second.position time
  derivative time := first.derivative time + second.derivative time

noncomputable def jacobiStateConstSMul
    (curve : ℝ → M) (scalar : ℝ) (state : JacobiStateAlong (I := I) curve) :
    JacobiStateAlong (I := I) curve where
  position time := scalar • state.position time
  derivative time := scalar • state.derivative time

theorem isJacobiStateDataAt_add
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (first second : JacobiStateAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfirst : IsJacobiStateDataAt (I := I) (M := M)
      cov htor curve first time)
    (hsecond : IsJacobiStateDataAt (I := I) (M := M)
      cov htor curve second time) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (jacobiStateAdd curve first second) time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfirstPosition := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve first.position time hcurve hsource
      hcurveDifferentiable).mp hfirst.1
  have hsecondPosition := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve second.position time hcurve hsource
      hcurveDifferentiable).mp hsecond.1
  have hfirstDerivative := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve first.derivative time hcurve hsource
      hcurveDifferentiable).mp hfirst.2.1
  have hsecondDerivative := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve second.derivative time hcurve hsource
      hcurveDifferentiable).mp hsecond.2.1
  refine ⟨fieldAlongDifferentiableAt_add
      (I := I) curve first.position second.position time hcurve hcurveDifferentiable
        hfirst.1 hsecond.1,
    fieldAlongDifferentiableAt_add
      (I := I) curve first.derivative second.derivative time hcurve hcurveDifferentiable
        hfirst.2.1 hsecond.2.1, ?_⟩
  constructor
  · simpa only [jacobiStateAdd] using
      (covariantDerivativeAlong_add
        (I := I) (M := M) curve first.position second.position time
          hcurve.continuousAt hfirstPosition hsecondPosition).trans
        (congrArg₂ (· + ·) hfirst.2.2.1 hsecond.2.2.1)
  · rw [show covariantDerivativeAlong (I := I) (M := M) curve
          (jacobiStateAdd curve first second).derivative time =
        covariantDerivativeAlong (I := I) (M := M) curve first.derivative time +
          covariantDerivativeAlong (I := I) (M := M) curve second.derivative time by
      exact covariantDerivativeAlong_add
        (I := I) (M := M) curve first.derivative second.derivative time
          hcurve.continuousAt hfirstDerivative hsecondDerivative]
    simp only [jacobiStateAdd, map_add]
    change covariantDerivativeAlong (I := I) (M := M) curve first.derivative time +
        covariantDerivativeAlong (I := I) (M := M) curve second.derivative time +
          (curvatureAt (I := I) cov htor (curve time) (first.position time)
              (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) +
            curvatureAt (I := I) cov htor (curve time) (second.position time)
              (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)) = 0
    calc
      _ = (covariantDerivativeAlong (I := I) (M := M) curve first.derivative time +
            curvatureAt (I := I) cov htor (curve time) (first.position time)
              (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)) +
          (covariantDerivativeAlong (I := I) (M := M) curve second.derivative time +
            curvatureAt (I := I) cov htor (curve time) (second.position time)
              (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)) := by
            abel
      _ = 0 := by rw [hfirst.2.2.2, hsecond.2.2.2, add_zero]

theorem isJacobiStateDataAt_const_smul
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (scalar : ℝ)
    (state : JacobiStateAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hstate : IsJacobiStateDataAt (I := I) (M := M)
      cov htor curve state time) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (jacobiStateConstSMul curve scalar state) time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hposition := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve state.position time hcurve hsource
      hcurveDifferentiable).mp hstate.1
  have hderivative := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve state.derivative time hcurve hsource
      hcurveDifferentiable).mp hstate.2.1
  refine ⟨fieldAlongDifferentiableAt_const_smul
      (I := I) curve state.position scalar time hcurve hcurveDifferentiable hstate.1,
    fieldAlongDifferentiableAt_const_smul
      (I := I) curve state.derivative scalar time hcurve hcurveDifferentiable
        hstate.2.1, ?_⟩
  constructor
  · simpa only [jacobiStateConstSMul] using
      (covariantDerivativeAlong_smul
        (I := I) (M := M) curve state.position (fun _ => scalar) time
          hcurve.continuousAt hposition (differentiableAt_const scalar)).trans
        (by simp only [deriv_const, zero_smul, zero_add, hstate.2.2.1])
  · change covariantDerivativeAlong (I := I) (M := M) curve
        (fun s => scalar • state.derivative s) time + _ = 0
    rw [covariantDerivativeAlong_smul
      (I := I) (M := M) curve state.derivative (fun _ => scalar) time
        hcurve.continuousAt hderivative (differentiableAt_const scalar)]
    simp only [jacobiStateConstSMul, deriv_const, zero_smul, zero_add, map_smul]
    change scalar • covariantDerivativeAlong (I := I) (M := M)
        curve state.derivative time + scalar •
          curvatureAt (I := I) cov htor (curve time) (state.position time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) = 0
    rw [← smul_add, hstate.2.2.2, smul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [RiemannianBundle (TangentSpace I (M := M))]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := M))]
    [CompleteSpace E] [I.Boundaryless] in
theorem fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hfields : first =ᶠ[𝓝 time] second)
    (hfirst : FieldAlongDifferentiableAt (I := I) curve first time) :
    FieldAlongDifferentiableAt (I := I) curve second time := by
  rcases hfirst with ⟨p, hsource, hfirstDifferentiable⟩
  refine ⟨p, hsource, ?_⟩
  have hcoordinate : fieldAlongCoordinate (I := I) p curve first =ᶠ[𝓝 time]
      fieldAlongCoordinate (I := I) p curve second := by
    filter_upwards [hfields] with current hcurrent
    unfold fieldAlongCoordinate
    rw [hcurrent]
  exact hcoordinate.differentiableAt_iff.mp hfirstDifferentiable

omit [T2Space M] [CompactSpace M] [CompleteSpace E] [I.Boundaryless] in
theorem covariantDerivativeAlong_congr_of_eventuallyEq
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hfields : first =ᶠ[𝓝 time] second) :
    covariantDerivativeAlong (I := I) (M := M) curve first time =
      covariantDerivativeAlong (I := I) (M := M) curve second time := by
  have hcoordinate : fieldAlongCoordinate (I := I) (curve time) curve first =ᶠ[𝓝 time]
      fieldAlongCoordinate (I := I) (curve time) curve second := by
    filter_upwards [hfields] with current hcurrent
    unfold fieldAlongCoordinate
    rw [hcurrent]
  unfold covariantDerivativeAlong covariantDerivativeAlongInChart
  rw [hcoordinate.self_of_nhds, hcoordinate.deriv_eq]

omit [I.Boundaryless] in
theorem isJacobiStateDataAt_congr_of_eventuallyEq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (first second : JacobiStateAlong (I := I) curve) (time : ℝ)
    (hpositionFields : first.position =ᶠ[𝓝 time] second.position)
    (hderivativeFields : first.derivative =ᶠ[𝓝 time] second.derivative)
    (hfirst : IsJacobiStateDataAt (I := I) (M := M)
      cov htor curve first time) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve second time := by
  have hpositionAt := hpositionFields.self_of_nhds
  have hderivativeAt := hderivativeFields.self_of_nhds
  have hcovariantPosition := covariantDerivativeAlong_congr_of_eventuallyEq
    (I := I) (M := M) curve first.position second.position time hpositionFields
  have hcovariantDerivative := covariantDerivativeAlong_congr_of_eventuallyEq
    (I := I) (M := M) curve first.derivative second.derivative time hderivativeFields
  refine ⟨fieldAlongDifferentiableAt_congr_of_eventuallyEq
      (I := I) curve first.position second.position time hpositionFields hfirst.1,
    fieldAlongDifferentiableAt_congr_of_eventuallyEq
      (I := I) curve first.derivative second.derivative time
        hderivativeFields hfirst.2.1, ?_⟩
  constructor
  · exact hcovariantPosition.symm.trans (hfirst.2.2.1.trans hderivativeAt)
  · rw [← hcovariantDerivative, ← hpositionAt]
    exact hfirst.2.2.2

theorem locallyJacobiStateOn_Icc_unique
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (_hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstState secondState : JacobiStateAlong (I := I) curve)
    (hfirst : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve firstState (Icc first last))
    (hsecond : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve secondState (Icc first last))
    (anchor : ℝ) (hanchor : anchor ∈ Icc first last)
    (hinitialPosition : firstState.position anchor = secondState.position anchor)
    (hinitialDerivative : firstState.derivative anchor = secondState.derivative anchor) :
    ∀ time ∈ Icc first last,
      firstState.position time = secondState.position time ∧
        firstState.derivative time = secondState.derivative time := by
  let equalTimes : Set (Icc first last) := {time |
    firstState.position time = secondState.position time ∧
      firstState.derivative time = secondState.derivative time}
  have hopen : IsOpen equalTimes := by
    rw [isOpen_iff_mem_nhds]
    intro time htime
    have heq := local_jacobiStateAlongInChart_unique
      (I := I) (M := M) cov htor hmet (curve time) curve
        firstState secondState time hcurve (mem_extChartAt_source (curve time))
        (hposition time) (hfirst time time.property) (hsecond time time.property)
        htime.1 htime.2
    have heqState : ∀ᶠ nearby in 𝓝 (time : ℝ),
        firstState.position nearby = secondState.position nearby ∧
          firstState.derivative nearby = secondState.derivative nearby :=
      heq.1.and heq.2
    exact continuous_subtype_val.continuousAt heqState
  have hopenComplement : IsOpen equalTimesᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro time htime
    have hstateNe : ¬(firstState.position time = secondState.position time ∧
        firstState.derivative time = secondState.derivative time) := by
      simpa only [equalTimes, mem_compl_iff, mem_setOf_eq] using htime
    let p := curve time
    let firstCoordinate : ℝ → E × E := fun current =>
      (fieldAlongCoordinate (I := I) p curve firstState.position current,
        fieldAlongCoordinate (I := I) p curve firstState.derivative current)
    let secondCoordinate : ℝ → E × E := fun current =>
      (fieldAlongCoordinate (I := I) p curve secondState.position current,
        fieldAlongCoordinate (I := I) p curve secondState.derivative current)
    have hfirstAt := (hfirst time time.property).self_of_nhds
    have hsecondAt := (hsecond time time.property).self_of_nhds
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, p, mem_extChartAt_source p,
        (hposition time).differentiableAt (by norm_num)⟩
    have hfirstPosition : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve firstState.position) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve firstState.position time hcurve
          (mem_extChartAt_source p) hcurveDifferentiable).mp hfirstAt.1
    have hfirstDerivative : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve firstState.derivative) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve firstState.derivative time hcurve
          (mem_extChartAt_source p) hcurveDifferentiable).mp hfirstAt.2.1
    have hsecondPosition : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve secondState.position) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve secondState.position time hcurve
          (mem_extChartAt_source p) hcurveDifferentiable).mp hsecondAt.1
    have hsecondDerivative : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) p curve secondState.derivative) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) p curve secondState.derivative time hcurve
          (mem_extChartAt_source p) hcurveDifferentiable).mp hsecondAt.2.1
    have hcoordinateNe : firstCoordinate time ≠ secondCoordinate time := by
      intro hcoordinate
      apply hstateNe
      have hbase : curve time ∈
          (trivializationAt E (TangentSpace I) p).baseSet :=
        mem_baseSet_trivializationAt E (TangentSpace I) p
      have hpositionCoordinate := congrArg Prod.fst hcoordinate
      have hderivativeCoordinate := congrArg Prod.snd hcoordinate
      constructor
      · calc
          firstState.position time = Submission.GeodesicODE.modelToTangent I p (curve time)
              (fieldAlongCoordinate (I := I) p curve firstState.position time) :=
            (modelToTangent_coordinate p (curve time) hbase
              (firstState.position time)).symm
          _ = Submission.GeodesicODE.modelToTangent I p (curve time)
              (fieldAlongCoordinate (I := I) p curve secondState.position time) := by
            rw [show fieldAlongCoordinate (I := I) p curve firstState.position time =
                fieldAlongCoordinate (I := I) p curve secondState.position time by
              simpa only [firstCoordinate, secondCoordinate] using hpositionCoordinate]
          _ = secondState.position time :=
            modelToTangent_coordinate p (curve time) hbase (secondState.position time)
      · calc
          firstState.derivative time = Submission.GeodesicODE.modelToTangent I p (curve time)
              (fieldAlongCoordinate (I := I) p curve firstState.derivative time) :=
            (modelToTangent_coordinate p (curve time) hbase
              (firstState.derivative time)).symm
          _ = Submission.GeodesicODE.modelToTangent I p (curve time)
              (fieldAlongCoordinate (I := I) p curve secondState.derivative time) := by
            rw [show fieldAlongCoordinate (I := I) p curve firstState.derivative time =
                fieldAlongCoordinate (I := I) p curve secondState.derivative time by
              simpa only [firstCoordinate, secondCoordinate] using hderivativeCoordinate]
          _ = secondState.derivative time :=
            modelToTangent_coordinate p (curve time) hbase (secondState.derivative time)
    have hcoordinateNeNear : ∀ᶠ nearby in 𝓝 (time : ℝ),
        firstCoordinate nearby ≠ secondCoordinate nearby :=
      ((hfirstPosition.prodMk hfirstDerivative).continuousAt.ne_iff_eventually_ne
        (hsecondPosition.prodMk hsecondDerivative).continuousAt).mp hcoordinateNe
    have hstateNeNear : ∀ᶠ nearby in 𝓝 (time : ℝ),
        ¬(firstState.position nearby = secondState.position nearby ∧
          firstState.derivative nearby = secondState.derivative nearby) := by
      filter_upwards [hcoordinateNeNear] with nearby hnearby
      intro heq
      apply hnearby
      exact Prod.ext
        (by unfold firstCoordinate secondCoordinate fieldAlongCoordinate; rw [heq.1])
        (by unfold firstCoordinate secondCoordinate fieldAlongCoordinate; rw [heq.2])
    filter_upwards [continuous_subtype_val.continuousAt hstateNeNear] with nearby hnearby
    exact hnearby
  letI : PreconnectedSpace (Icc first last) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hequalTimes : equalTimes = Set.univ :=
    IsClopen.eq_univ
      ⟨by simpa using hopenComplement.isClosed_compl, hopen⟩
      ⟨⟨anchor, hanchor⟩, hinitialPosition, hinitialDerivative⟩
  intro time htime
  have hmem : (⟨time, htime⟩ : Icc first last) ∈ equalTimes := by
    rw [hequalTimes]
    exact Set.mem_univ _
  exact hmem

noncomputable def tangentPairLinearEquiv (p : M) :
    (E × E) ≃ₗ[ℝ] (TangentSpace I p × TangentSpace I p) :=
  (((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ p
      (mem_baseSet_trivializationAt E (TangentSpace I) p)).symm).prodCongr
    (((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ p
      (mem_baseSet_trivializationAt E (TangentSpace I) p)).symm)

noncomputable def tangentPairFinBasis (p : M) :
    Module.Basis (Fin (Module.finrank ℝ (E × E))) ℝ
      (TangentSpace I p × TangentSpace I p) :=
  (Module.finBasis ℝ (E × E)).map (tangentPairLinearEquiv (I := I) p)

structure LocalJacobiFamilyGerm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (time₀ : ℝ) where
  basis : Module.Basis (Fin (Module.finrank ℝ (E × E))) ℝ
    (TangentSpace I (curve time₀) × TangentSpace I (curve time₀))
  state : Fin (Module.finrank ℝ (E × E)) → JacobiStateAlong (I := I) curve
  initial : ∀ index,
    ((state index).position time₀, (state index).derivative time₀) = basis index
  baseState : JacobiStateAlong (I := I) curve
  eventually_data : ∀ᶠ time in 𝓝 time₀, ∀ index,
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve (state index) time
  base_eventually_data : ∀ᶠ time in 𝓝 time₀,
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve baseState time

theorem exists_localJacobiFamilyGerm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (time₀ : ℝ) (hcurve : Continuous curve)
    (hposition : ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time₀) curve) time₀) :
    Nonempty (LocalJacobiFamilyGerm
      (I := I) (M := M) cov htor curve time₀) := by
  classical
  let basis := tangentPairFinBasis (I := I) (curve time₀)
  have hexists (index : Fin (Module.finrank ℝ (E × E))) :
      ∃ state : JacobiStateAlong (I := I) curve,
        state.position time₀ = (basis index).1 ∧
          state.derivative time₀ = (basis index).2 ∧
            ∀ᶠ time in 𝓝 time₀,
              IsJacobiStateDataAt (I := I) (M := M)
                cov htor curve state time :=
    exists_local_jacobiStateAlongInChart
      (I := I) (M := M) cov htor hmet (curve time₀) curve time₀
        (basis index).1 (basis index).2 hcurve
        (mem_extChartAt_source (curve time₀)) hposition
  let state (index : Fin (Module.finrank ℝ (E × E))) :
      JacobiStateAlong (I := I) curve := Classical.choose (hexists index)
  have hbase : ∃ state : JacobiStateAlong (I := I) curve,
      state.position time₀ = 0 ∧ state.derivative time₀ = 0 ∧
        ∀ᶠ time in 𝓝 time₀,
          IsJacobiStateDataAt (I := I) (M := M) cov htor curve state time :=
    exists_local_jacobiStateAlongInChart
      (I := I) (M := M) cov htor hmet (curve time₀) curve time₀
        0 0 hcurve (mem_extChartAt_source (curve time₀)) hposition
  exact ⟨{
    basis := basis
    state := state
    initial := fun index => Prod.ext
      (Classical.choose_spec (hexists index)).1
      (Classical.choose_spec (hexists index)).2.1
    baseState := Classical.choose hbase
    eventually_data := Filter.eventually_all.mpr fun index =>
      (Classical.choose_spec (hexists index)).2.2
    base_eventually_data := (Classical.choose_spec hbase).2.2
  }⟩

structure LocalJacobiFrameGerm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (time₀ : ℝ) where
  family : LocalJacobiFamilyGerm (I := I) (M := M) cov htor curve time₀
  radius : ℝ
  radius_pos : 0 < radius
  data_on : ∀ time ∈ Metric.ball time₀ radius, ∀ index,
    IsJacobiStateDataAt (I := I) (M := M)
      cov htor curve (family.state index) time
  base_data_on : ∀ time ∈ Metric.ball time₀ radius,
    IsJacobiStateDataAt (I := I) (M := M)
      cov htor curve family.baseState time

theorem exists_localJacobiFrameGerm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (time₀ : ℝ) (hcurve : Continuous curve)
    (hposition : ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time₀) curve) time₀) :
    Nonempty (LocalJacobiFrameGerm
      (I := I) (M := M) cov htor curve time₀) := by
  rcases exists_localJacobiFamilyGerm
    (I := I) (M := M) cov htor hmet curve time₀ hcurve hposition with ⟨family⟩
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp
    (family.eventually_data.and family.base_eventually_data)
  exact ⟨{
    family := family
    radius := radius
    radius_pos := hradius
    data_on := fun time htime index => (hball htime).1 index
    base_data_on := fun time htime => (hball htime).2
  }⟩

noncomputable def jacobiStateFinsetCombination
    {ι : Type*} (curve : ℝ → M) (state : ι → JacobiStateAlong (I := I) curve)
    (coefficient : ι → ℝ) (indices : Finset ι) :
    JacobiStateAlong (I := I) curve where
  position time := ∑ index ∈ indices, coefficient index • (state index).position time
  derivative time := ∑ index ∈ indices, coefficient index • (state index).derivative time

noncomputable def LocalJacobiFrameGerm.fieldThrough
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (initial : TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) :
    JacobiStateAlong (I := I) curve :=
  jacobiStateFinsetCombination curve frame.family.state
    (frame.family.basis.equivFun initial) Finset.univ

theorem LocalJacobiFrameGerm.finsetCombination_data
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    {time : ℝ} (htime : time ∈ Metric.ball time₀ frame.radius)
    (coefficient : Fin (Module.finrank ℝ (E × E)) → ℝ)
    (indices : Finset (Fin (Module.finrank ℝ (E × E)))) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (jacobiStateFinsetCombination curve frame.family.state coefficient indices) time := by
  classical
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      (hposition time).differentiableAt (by norm_num)⟩
  induction indices using Finset.induction with
  | empty =>
      have hzero := isJacobiStateDataAt_const_smul
        (I := I) (M := M) cov htor curve 0 frame.family.baseState time
          hcurve hcurveDifferentiable (frame.base_data_on time htime)
      simpa [jacobiStateFinsetCombination, jacobiStateConstSMul] using hzero
  | @insert index indices hindex inductionHypothesis =>
      have hscaled := isJacobiStateDataAt_const_smul
        (I := I) (M := M) cov htor curve (coefficient index)
          (frame.family.state index) time hcurve hcurveDifferentiable
          (frame.data_on time htime index)
      have hadd := isJacobiStateDataAt_add
        (I := I) (M := M) cov htor curve
          (jacobiStateConstSMul curve (coefficient index) (frame.family.state index))
          (jacobiStateFinsetCombination curve frame.family.state coefficient indices)
          time hcurve hcurveDifferentiable hscaled inductionHypothesis
      simpa [jacobiStateFinsetCombination, jacobiStateConstSMul,
        jacobiStateAdd, Finset.sum_insert hindex] using hadd

theorem LocalJacobiFrameGerm.fieldThrough_data
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    {time : ℝ} (htime : time ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (frame.fieldThrough initial) time := by
  exact frame.finsetCombination_data hcurve hposition htime
    (frame.family.basis.equivFun initial) Finset.univ

omit [I.Boundaryless] in
@[simp] theorem LocalJacobiFrameGerm.fieldThrough_source
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (initial : TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) :
    ((frame.fieldThrough initial).position time₀,
      (frame.fieldThrough initial).derivative time₀) = initial := by
  apply Prod.ext
  · change (∑ index, (frame.family.basis.equivFun initial) index •
        (frame.family.state index).position time₀) = initial.1
    simp_rw [show ∀ index, (frame.family.state index).position time₀ =
        (frame.family.basis index).1 from fun index =>
      congrArg Prod.fst (frame.family.initial index)]
    simpa only [map_sum, map_smul, LinearMap.fst_apply] using
      congrArg (LinearMap.fst ℝ _ _) (frame.family.basis.sum_equivFun initial)
  · change (∑ index, (frame.family.basis.equivFun initial) index •
        (frame.family.state index).derivative time₀) = initial.2
    simp_rw [show ∀ index, (frame.family.state index).derivative time₀ =
        (frame.family.basis index).2 from fun index =>
      congrArg Prod.snd (frame.family.initial index)]
    simpa only [map_sum, map_smul, LinearMap.snd_apply] using
      congrArg (LinearMap.snd ℝ _ _) (frame.family.basis.sum_equivFun initial)

noncomputable def LocalJacobiFrameGerm.linearMap
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (time : ℝ) :
    (TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) →ₗ[ℝ]
      (TangentSpace I (curve time) × TangentSpace I (curve time)) :=
  frame.family.basis.constr ℝ fun index =>
    ((frame.family.state index).position time,
      (frame.family.state index).derivative time)

omit [I.Boundaryless] in
theorem LocalJacobiFrameGerm.fieldThrough_eq_linearMap
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {time₀ time : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (initial : TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) :
    ((frame.fieldThrough initial).position time,
      (frame.fieldThrough initial).derivative time) = frame.linearMap time initial := by
  rw [LocalJacobiFrameGerm.linearMap, Module.Basis.constr_apply_fintype]
  apply Prod.ext
  · change (∑ index, (frame.family.basis.equivFun initial) index •
        (frame.family.state index).position time) =
      (∑ index, ((frame.family.basis.equivFun initial) index •
        (frame.family.state index).position time,
        (frame.family.basis.equivFun initial) index •
          (frame.family.state index).derivative time)).1
    symm
    simp only [Prod.fst_sum]
  · change (∑ index, (frame.family.basis.equivFun initial) index •
        (frame.family.state index).derivative time) =
      (∑ index, ((frame.family.basis.equivFun initial) index •
        (frame.family.state index).position time,
        (frame.family.basis.equivFun initial) index •
          (frame.family.state index).derivative time)).2
    symm
    simp only [Prod.snd_sum]

theorem Icc_min_max_subset_ball
    {center target radius : ℝ} (htarget : target ∈ Metric.ball center radius) :
    Icc (min center target) (max center target) ⊆ Metric.ball center radius := by
  intro time htime
  rw [Metric.mem_ball] at htarget ⊢
  rcases le_total center target with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at htime
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htime.1)]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at htarget
    linarith [htime.2]
  · rw [min_eq_right hle, max_eq_left hle] at htime
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htime.2)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at htarget
    linarith [htime.1]

theorem LocalJacobiFrameGerm.linearMap_injective
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    {time : ℝ} (htime : time ∈ Metric.ball time₀ frame.radius) :
    Function.Injective (frame.linearMap time) := by
  apply (injective_iff_map_eq_zero (frame.linearMap time)).mpr
  intro initial hinitial
  let state := frame.fieldThrough initial
  let zeroState := jacobiStateConstSMul curve 0 state
  have hinterval : Icc (min time₀ time) (max time₀ time) ⊆
      Metric.ball time₀ frame.radius := Icc_min_max_subset_ball htime
  have hstateLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve state (Icc (min time₀ time) (max time₀ time)) := by
    intro current hcurrent
    have hball := hinterval hcurrent
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with nearby hnearby
    exact frame.fieldThrough_data hcurve hposition hnearby initial
  have hzeroLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve zeroState
        (Icc (min time₀ time) (max time₀ time)) := by
    intro current hcurrent
    have hball := hinterval hcurrent
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with nearby hnearby
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve nearby :=
      ⟨hcurve.continuousAt, curve nearby, mem_extChartAt_source (curve nearby),
        (hposition nearby).differentiableAt (by norm_num)⟩
    exact isJacobiStateDataAt_const_smul
      (I := I) (M := M) cov htor curve 0 state nearby hcurve
        hcurveDifferentiable (frame.fieldThrough_data hcurve hposition hnearby initial)
  have htargetPair : (state.position time, state.derivative time) = 0 := by
    simpa only [state, frame.fieldThrough_eq_linearMap] using hinitial
  have hunique := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet curve (min_le_max : min time₀ time ≤ max time₀ time)
      hcurve hposition state zeroState hstateLocal hzeroLocal time
      ⟨min_le_right time₀ time, le_max_right time₀ time⟩
      (by simpa [zeroState, jacobiStateConstSMul] using congrArg Prod.fst htargetPair)
      (by simpa [zeroState, jacobiStateConstSMul] using congrArg Prod.snd htargetPair)
  have hsourcePair : (state.position time₀, state.derivative time₀) = initial := by
    exact frame.fieldThrough_source initial
  have hsourceEq := hunique time₀
    ⟨min_le_left time₀ time, le_max_left time₀ time⟩
  rw [← hsourcePair]
  exact Prod.ext
    (by simpa [zeroState, jacobiStateConstSMul] using hsourceEq.1)
    (by simpa [zeroState, jacobiStateConstSMul] using hsourceEq.2)

noncomputable def LocalJacobiFrameGerm.linearEquiv
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    {time : ℝ} (htime : time ∈ Metric.ball time₀ frame.radius) :
    (TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) ≃ₗ[ℝ]
      (TangentSpace I (curve time) × TangentSpace I (curve time)) :=
  letI : FiniteDimensional ℝ
      (TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) :=
    frame.family.basis.finiteDimensional_of_finite
  let targetBasis := tangentPairFinBasis (I := I) (curve time)
  letI : FiniteDimensional ℝ
      (TangentSpace I (curve time) × TangentSpace I (curve time)) :=
    targetBasis.finiteDimensional_of_finite
  LinearEquiv.ofInjectiveOfFinrankEq (frame.linearMap time)
    (frame.linearMap_injective hmet hcurve hposition htime) (by
      rw [Module.finrank_eq_card_basis frame.family.basis,
        Module.finrank_eq_card_basis targetBasis])

@[simp] theorem LocalJacobiFrameGerm.linearEquiv_apply
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    {time : ℝ} (htime : time ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve time₀) × TangentSpace I (curve time₀)) :
    frame.linearEquiv hmet hcurve hposition htime initial = frame.linearMap time initial := rfl

noncomputable def LocalJacobiFrameGerm.transport
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    {source target : ℝ}
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius) :
    (TangentSpace I (curve source) × TangentSpace I (curve source)) ≃ₗ[ℝ]
      (TangentSpace I (curve target) × TangentSpace I (curve target)) :=
  (frame.linearEquiv hmet hcurve hposition hsource).symm.trans
    (frame.linearEquiv hmet hcurve hposition htarget)

@[simp] theorem LocalJacobiFrameGerm.transport_self
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ time : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    frame.transport hmet hcurve hposition htime htime = LinearEquiv.refl ℝ _ := by
  apply LinearEquiv.ext
  intro value
  change (frame.linearEquiv hmet hcurve hposition htime)
      ((frame.linearEquiv hmet hcurve hposition htime).symm value) = value
  exact LinearEquiv.apply_symm_apply _ _

theorem LocalJacobiFrameGerm.transport_trans
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ first second third : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : first ∈ Metric.ball time₀ frame.radius)
    (hsecond : second ∈ Metric.ball time₀ frame.radius)
    (hthird : third ∈ Metric.ball time₀ frame.radius) :
    (frame.transport hmet hcurve hposition hfirst hsecond).trans
        (frame.transport hmet hcurve hposition hsecond hthird) =
      frame.transport hmet hcurve hposition hfirst hthird := by
  apply LinearEquiv.ext
  intro value
  change (frame.linearEquiv hmet hcurve hposition hthird)
      ((frame.linearEquiv hmet hcurve hposition hsecond).symm
        ((frame.linearEquiv hmet hcurve hposition hsecond)
          ((frame.linearEquiv hmet hcurve hposition hfirst).symm value))) =
    (frame.linearEquiv hmet hcurve hposition hthird)
      ((frame.linearEquiv hmet hcurve hposition hfirst).symm value)
  rw [LinearEquiv.symm_apply_apply]

noncomputable def LocalJacobiFrameGerm.stateThrough
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ source : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    JacobiStateAlong (I := I) curve :=
  frame.fieldThrough ((frame.linearEquiv hmet hcurve hposition hsource).symm initial)

@[simp] theorem LocalJacobiFrameGerm.stateThrough_source
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ source : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    ((frame.stateThrough hmet hcurve hposition hsource initial).position source,
      (frame.stateThrough hmet hcurve hposition hsource initial).derivative source) = initial := by
  rw [LocalJacobiFrameGerm.stateThrough, frame.fieldThrough_eq_linearMap]
  rw [← frame.linearEquiv_apply hmet hcurve hposition hsource]
  exact LinearEquiv.apply_symm_apply _ _

theorem LocalJacobiFrameGerm.stateThrough_target
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ source target : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (htarget : target ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    ((frame.stateThrough hmet hcurve hposition hsource initial).position target,
      (frame.stateThrough hmet hcurve hposition hsource initial).derivative target) =
      frame.transport hmet hcurve hposition hsource htarget initial := by
  rw [LocalJacobiFrameGerm.stateThrough, frame.fieldThrough_eq_linearMap]
  rw [← frame.linearEquiv_apply hmet hcurve hposition htarget]
  rfl

theorem LocalJacobiFrameGerm.stateThrough_data
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {time₀ source time : ℝ}
    (frame : LocalJacobiFrameGerm (I := I) (M := M) cov htor curve time₀)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hsource : source ∈ Metric.ball time₀ frame.radius)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source))
    (htime : time ∈ Metric.ball time₀ frame.radius) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (frame.stateThrough hmet hcurve hposition hsource initial) time := by
  exact frame.fieldThrough_data hcurve hposition htime _

structure CompactJacobiFramePartition
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ) where
  point : ℕ → Icc first last
  point_zero : (point 0 : ℝ) = first
  monotone : Monotone point
  stationary : ∃ index, ∀ n ≥ index, (point n : ℝ) = last
  center : ℕ → ℝ
  frame : (n : ℕ) →
    LocalJacobiFrameGerm (I := I) (M := M) cov htor curve (center n)
  segment_mem : ∀ n (time : Icc first last),
    time ∈ Icc (point n) (point (n + 1)) →
      (time : ℝ) ∈ Metric.ball (center n) (frame n).radius

theorem exists_compactJacobiFramePartition
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    Nonempty (CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last) := by
  classical
  let frameAt (center : ℝ) :
      LocalJacobiFrameGerm (I := I) (M := M) cov htor curve center :=
    Classical.choice (exists_localJacobiFrameGerm
      (I := I) (M := M) cov htor hmet curve center hcurve (hposition center))
  let cover (center : ℝ) : Set (Icc first last) :=
    Subtype.val ⁻¹' Metric.ball center (frameAt center).radius
  have hcoverOpen : ∀ center, IsOpen (cover center) := fun center =>
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hcover : Set.univ ⊆ ⋃ center, cover center := by
    intro time _
    apply Set.mem_iUnion.2
    exact ⟨(time : ℝ), Metric.mem_ball_self (frameAt (time : ℝ)).radius_pos⟩
  obtain ⟨point, hpointZero, hmonotone, hstationary, hsegment⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hfirstLast hcoverOpen hcover
  choose center hcenter using hsegment
  exact ⟨{
    point := point
    point_zero := hpointZero
    monotone := hmonotone
    stationary := hstationary
    center := center
    frame := fun n => frameAt (center n)
    segment_mem := fun n time htime => hcenter n htime
  }⟩

namespace CompactJacobiFramePartition

omit [I.Boundaryless] in
theorem segmentLeftMem
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last) (n : ℕ) :
    (partition.point n : ℝ) ∈
      Metric.ball (partition.center n) (partition.frame n).radius := by
  apply partition.segment_mem n (partition.point n)
  exact ⟨le_rfl, partition.monotone (Nat.le_succ n)⟩

omit [I.Boundaryless] in
theorem segmentRightMem
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last) (n : ℕ) :
    (partition.point (n + 1) : ℝ) ∈
      Metric.ball (partition.center n) (partition.frame n).radius := by
  apply partition.segment_mem n (partition.point (n + 1))
  exact ⟨partition.monotone (Nat.le_succ n), le_rfl⟩

noncomputable def stepTransport
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (n : ℕ) :
    (TangentSpace I (curve (partition.point n : ℝ)) ×
      TangentSpace I (curve (partition.point n : ℝ))) ≃ₗ[ℝ]
    (TangentSpace I (curve (partition.point (n + 1) : ℝ)) ×
      TangentSpace I (curve (partition.point (n + 1) : ℝ))) :=
  (partition.frame n).transport hmet hcurve hposition
    (partition.segmentLeftMem n) (partition.segmentRightMem n)

noncomputable def prefixTransport
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) : (n : ℕ) →
    (TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) ≃ₗ[ℝ]
    (TangentSpace I (curve (partition.point n : ℝ)) ×
      TangentSpace I (curve (partition.point n : ℝ)))
  | 0 => LinearEquiv.refl ℝ _
  | n + 1 => (partition.prefixTransport hmet hcurve hposition n).trans
      (partition.stepTransport hmet hcurve hposition n)

noncomputable def segmentState
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    JacobiStateAlong (I := I) curve :=
  (partition.frame n).stateThrough hmet hcurve hposition
    (partition.segmentLeftMem n) (partition.prefixTransport hmet hcurve hposition n initial)

@[simp] theorem segmentState_source
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    ((partition.segmentState hmet hcurve hposition initial n).position
        (partition.point n : ℝ),
      (partition.segmentState hmet hcurve hposition initial n).derivative
        (partition.point n : ℝ)) =
      partition.prefixTransport hmet hcurve hposition n initial := by
  exact (partition.frame n).stateThrough_source hmet hcurve hposition
    (partition.segmentLeftMem n) _

@[simp] theorem segmentState_target
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    ((partition.segmentState hmet hcurve hposition initial n).position
        (partition.point (n + 1) : ℝ),
      (partition.segmentState hmet hcurve hposition initial n).derivative
        (partition.point (n + 1) : ℝ)) =
      partition.prefixTransport hmet hcurve hposition (n + 1) initial := by
  rw [segmentState, (partition.frame n).stateThrough_target hmet hcurve hposition
    (partition.segmentLeftMem n) (partition.segmentRightMem n)]
  rw [prefixTransport, LinearEquiv.trans_apply]
  rfl

theorem segmentState_data_of_mem_ball
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) {time : ℝ}
    (htime : time ∈ Metric.ball (partition.center n) (partition.frame n).radius) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (partition.segmentState hmet hcurve hposition initial n) time := by
  exact (partition.frame n).stateThrough_data hmet hcurve hposition
    (partition.segmentLeftMem n) _ htime

theorem segmentState_data
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ)
    (time : Icc first last)
    (htime : time ∈ Icc (partition.point n) (partition.point (n + 1))) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (partition.segmentState hmet hcurve hposition initial n) time := by
  exact partition.segmentState_data_of_mem_ball hmet hcurve hposition initial n
    (partition.segment_mem n time htime)

theorem neighboring_segmentState_eventuallyEq
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    (partition.segmentState hmet hcurve hposition initial n).position =ᶠ[
        𝓝 (partition.point (n + 1) : ℝ)]
      (partition.segmentState hmet hcurve hposition initial (n + 1)).position ∧
    (partition.segmentState hmet hcurve hposition initial n).derivative =ᶠ[
        𝓝 (partition.point (n + 1) : ℝ)]
      (partition.segmentState hmet hcurve hposition initial (n + 1)).derivative := by
  let knot := (partition.point (n + 1) : ℝ)
  have hfirst : ∀ᶠ time in 𝓝 knot,
      IsJacobiStateDataAt (I := I) (M := M) cov htor curve
        (partition.segmentState hmet hcurve hposition initial n) time := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (partition.segmentRightMem n)] with time htime
    exact partition.segmentState_data_of_mem_ball hmet hcurve hposition initial n htime
  have hsecond : ∀ᶠ time in 𝓝 knot,
      IsJacobiStateDataAt (I := I) (M := M) cov htor curve
        (partition.segmentState hmet hcurve hposition initial (n + 1)) time := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (partition.segmentLeftMem (n + 1))] with time htime
    exact partition.segmentState_data_of_mem_ball
      hmet hcurve hposition initial (n + 1) htime
  have hpairs :
      ((partition.segmentState hmet hcurve hposition initial n).position knot,
        (partition.segmentState hmet hcurve hposition initial n).derivative knot) =
      ((partition.segmentState hmet hcurve hposition initial (n + 1)).position knot,
        (partition.segmentState hmet hcurve hposition initial (n + 1)).derivative knot) := by
    rw [segmentState_target, segmentState_source]
  exact local_jacobiStateAlongInChart_unique
    (I := I) (M := M) cov htor hmet (curve knot) curve
      (partition.segmentState hmet hcurve hposition initial n)
      (partition.segmentState hmet hcurve hposition initial (n + 1)) knot
      hcurve (mem_extChartAt_source (curve knot)) (hposition knot) hfirst hsecond
      (congrArg Prod.fst hpairs) (congrArg Prod.snd hpairs)

noncomputable def stateValues
    (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve) (time : ℝ) :
    E × E :=
  ((state.position time : E), (state.derivative time : E))

theorem neighboring_segmentStateValues_eventuallyEq
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    stateValues curve (partition.segmentState hmet hcurve hposition initial n) =ᶠ[
        𝓝 (partition.point (n + 1) : ℝ)]
      stateValues curve (partition.segmentState hmet hcurve hposition initial (n + 1)) := by
  rcases partition.neighboring_segmentState_eventuallyEq
    hmet hcurve hposition initial n with ⟨hpositionEq, hderivativeEq⟩
  filter_upwards [hpositionEq, hderivativeEq] with time hpositionTime hderivativeTime
  exact Prod.ext hpositionTime hderivativeTime

noncomputable def stitchedStateValues
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) :
    (n : ℕ) → ℝ → E × E
  | 0 => stateValues curve (partition.segmentState hmet hcurve hposition initial 0)
  | n + 1 => fun time =>
      if time ≤ (partition.point (n + 1) : ℝ) then
        partition.stitchedStateValues hmet hcurve hposition initial n time
      else
        stateValues curve (partition.segmentState hmet hcurve hposition initial (n + 1)) time

noncomputable def stitchedState
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    JacobiStateAlong (I := I) curve where
  position time := (partition.stitchedStateValues hmet hcurve hposition initial n time).1
  derivative time := (partition.stitchedStateValues hmet hcurve hposition initial n time).2

theorem stitchedStateValues_eventuallyEq_segmentState
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    partition.stitchedStateValues hmet hcurve hposition initial n =ᶠ[
        𝓝 (partition.point (n + 1) : ℝ)]
      stateValues curve (partition.segmentState hmet hcurve hposition initial n) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | succ n inductionHypothesis =>
      have hseam := inductionHypothesis.trans
        (partition.neighboring_segmentStateValues_eventuallyEq
          hmet hcurve hposition initial n)
      by_cases heq : (partition.point (n + 1) : ℝ) =
          (partition.point (n + 2) : ℝ)
      · have hseamRight : partition.stitchedStateValues
            hmet hcurve hposition initial n =ᶠ[𝓝 (partition.point (n + 2) : ℝ)]
            stateValues curve
              (partition.segmentState hmet hcurve hposition initial (n + 1)) := by
          rw [← heq]
          exact hseam
        filter_upwards [hseamRight] with time htime
        rw [stitchedStateValues]
        change (if time ≤ (partition.point (n + 1) : ℝ) then
            partition.stitchedStateValues hmet hcurve hposition initial n time
          else stateValues curve
            (partition.segmentState hmet hcurve hposition initial (n + 1)) time) = _
        split_ifs
        · exact htime
        · rfl
      · have hle : (partition.point (n + 1) : ℝ) ≤
            (partition.point (n + 2) : ℝ) :=
          partition.monotone (Nat.le_succ (n + 1))
        have hlt := lt_of_le_of_ne hle heq
        filter_upwards [isOpen_Ioi.mem_nhds hlt] with time htime
        rw [stitchedStateValues]
        change (if time ≤ (partition.point (n + 1) : ℝ) then _ else _) = _
        rw [if_neg (not_le_of_gt htime)]

theorem stitchedStateValues_eventuallyEq_firstSegmentState
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    partition.stitchedStateValues hmet hcurve hposition initial n =ᶠ[
        𝓝 (partition.point 0 : ℝ)]
      stateValues curve (partition.segmentState hmet hcurve hposition initial 0) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | succ n inductionHypothesis =>
      let knot := (partition.point (n + 1) : ℝ)
      let oldValues := partition.stitchedStateValues hmet hcurve hposition initial n
      let newValues := stateValues curve
        (partition.segmentState hmet hcurve hposition initial (n + 1))
      have hle : (partition.point 0 : ℝ) ≤ knot :=
        partition.monotone (Nat.zero_le (n + 1))
      by_cases heq : (partition.point 0 : ℝ) = knot
      · have hseam : oldValues =ᶠ[𝓝 knot] newValues :=
          (partition.stitchedStateValues_eventuallyEq_segmentState
            hmet hcurve hposition initial n).trans
            (partition.neighboring_segmentStateValues_eventuallyEq
              hmet hcurve hposition initial n)
        have hseamFirst : oldValues =ᶠ[𝓝 (partition.point 0 : ℝ)] newValues := by
          rw [heq]
          exact hseam
        have hglueOld : partition.stitchedStateValues hmet hcurve hposition
            initial (n + 1) =ᶠ[𝓝 (partition.point 0 : ℝ)] oldValues := by
          filter_upwards [hseamFirst] with time htime
          rw [stitchedStateValues]
          change (if time ≤ knot then oldValues time else newValues time) = oldValues time
          split_ifs
          · rfl
          · exact htime.symm
        exact hglueOld.trans inductionHypothesis
      · have hlt : (partition.point 0 : ℝ) < knot := lt_of_le_of_ne hle heq
        have hglueOld : partition.stitchedStateValues hmet hcurve hposition
            initial (n + 1) =ᶠ[𝓝 (partition.point 0 : ℝ)] oldValues := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with time htime
          rw [stitchedStateValues]
          change (if time ≤ knot then oldValues time else newValues time) = oldValues time
          rw [if_pos htime.le]
        exact hglueOld.trans inductionHypothesis

theorem stitchedState_data
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ)
    (time : Icc first last)
    (htime : time ∈ Icc (partition.point 0) (partition.point (n + 1))) :
    IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      (partition.stitchedState hmet hcurve hposition initial n) time := by
  induction n with
  | zero =>
      exact partition.segmentState_data hmet hcurve hposition initial 0 time htime
  | succ n inductionHypothesis =>
      let knot := (partition.point (n + 1) : ℝ)
      let oldState := partition.stitchedState hmet hcurve hposition initial n
      let newState := partition.segmentState hmet hcurve hposition initial (n + 1)
      have hseam : stateValues curve oldState =ᶠ[𝓝 knot] stateValues curve newState :=
        (partition.stitchedStateValues_eventuallyEq_segmentState
          hmet hcurve hposition initial n).trans
          (partition.neighboring_segmentStateValues_eventuallyEq
            hmet hcurve hposition initial n)
      by_cases hleft : (time : ℝ) ≤ knot
      · have hold : IsJacobiStateDataAt (I := I) (M := M)
            cov htor curve oldState time := inductionHypothesis ⟨htime.1, hleft⟩
        have hglue : stateValues curve oldState =ᶠ[𝓝 (time : ℝ)]
            stateValues curve
              (partition.stitchedState hmet hcurve hposition initial (n + 1)) := by
          by_cases heq : (time : ℝ) = knot
          · have hseamTime : stateValues curve oldState =ᶠ[𝓝 (time : ℝ)]
                stateValues curve newState := by rw [heq]; exact hseam
            filter_upwards [hseamTime] with current hcurrent
            change stateValues curve oldState current =
              (if current ≤ knot then stateValues curve oldState current
                else stateValues curve newState current)
            split_ifs
            · rfl
            · exact hcurrent
          · have hlt : (time : ℝ) < knot := lt_of_le_of_ne hleft heq
            filter_upwards [isOpen_Iio.mem_nhds hlt] with current hcurrent
            change stateValues curve oldState current =
              (if current ≤ knot then stateValues curve oldState current
                else stateValues curve newState current)
            rw [if_pos hcurrent.le]
        apply isJacobiStateDataAt_congr_of_eventuallyEq
          (I := I) (M := M) cov htor curve oldState
            (partition.stitchedState hmet hcurve hposition initial (n + 1)) time
        · exact hglue.mono fun _ h => congrArg Prod.fst h
        · exact hglue.mono fun _ h => congrArg Prod.snd h
        · exact hold
      · have hright : knot < (time : ℝ) := lt_of_not_ge hleft
        have hnew : IsJacobiStateDataAt (I := I) (M := M)
            cov htor curve newState time := by
          apply partition.segmentState_data hmet hcurve hposition initial (n + 1) time
          exact ⟨hright.le, htime.2⟩
        have hglue : stateValues curve newState =ᶠ[𝓝 (time : ℝ)]
            stateValues curve
              (partition.stitchedState hmet hcurve hposition initial (n + 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hright] with current hcurrent
          change stateValues curve newState current =
            (if current ≤ knot then stateValues curve oldState current
              else stateValues curve newState current)
          rw [if_neg (not_le_of_gt hcurrent)]
        apply isJacobiStateDataAt_congr_of_eventuallyEq
          (I := I) (M := M) cov htor curve newState
            (partition.stitchedState hmet hcurve hposition initial (n + 1)) time
        · exact hglue.mono fun _ h => congrArg Prod.fst h
        · exact hglue.mono fun _ h => congrArg Prod.snd h
        · exact hnew

@[simp] theorem stitchedState_source
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ) :
    ((partition.stitchedState hmet hcurve hposition initial n).position
        (partition.point 0 : ℝ),
      (partition.stitchedState hmet hcurve hposition initial n).derivative
        (partition.point 0 : ℝ)) = initial := by
  induction n with
  | zero => exact partition.segmentState_source hmet hcurve hposition initial 0
  | succ n inductionHypothesis =>
      have hle : (partition.point 0 : ℝ) ≤ (partition.point (n + 1) : ℝ) :=
        partition.monotone (Nat.zero_le (n + 1))
      change partition.stitchedStateValues hmet hcurve hposition initial (n + 1)
          (partition.point 0 : ℝ) = initial
      rw [stitchedStateValues]
      change (if (partition.point 0 : ℝ) ≤ (partition.point (n + 1) : ℝ) then
          partition.stitchedStateValues hmet hcurve hposition initial n
            (partition.point 0 : ℝ)
        else stateValues curve
          (partition.segmentState hmet hcurve hposition initial (n + 1))
            (partition.point 0 : ℝ)) = initial
      rw [if_pos hle]
      exact inductionHypothesis

theorem stitchedState_locallyData
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} (hmet : IsMetricCompatible cov)
    {curve : ℝ → M} {first last : ℝ}
    (partition : CompactJacobiFramePartition
      (I := I) (M := M) cov htor curve first last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve (partition.point 0 : ℝ)) ×
      TangentSpace I (curve (partition.point 0 : ℝ))) (n : ℕ)
    (time : Icc first last)
    (htime : time ∈ Icc (partition.point 0) (partition.point (n + 1))) :
    ∀ᶠ nearby in 𝓝 (time : ℝ),
      IsJacobiStateDataAt (I := I) (M := M) cov htor curve
        (partition.stitchedState hmet hcurve hposition initial n) nearby := by
  by_cases hleft : (time : ℝ) = (partition.point 0 : ℝ)
  · have heq := partition.stitchedStateValues_eventuallyEq_firstSegmentState
      hmet hcurve hposition initial n
    have heqAt : stateValues curve
        (partition.stitchedState hmet hcurve hposition initial n) =ᶠ[
        𝓝 (time : ℝ)] stateValues curve
          (partition.segmentState hmet hcurve hposition initial 0) := by
      rw [hleft]
      exact heq
    have hball : ∀ᶠ nearby in 𝓝 (time : ℝ),
        nearby ∈ Metric.ball (partition.center 0) (partition.frame 0).radius := by
      rw [hleft]
      exact Metric.isOpen_ball.mem_nhds (partition.segmentLeftMem 0)
    filter_upwards [heqAt.eventuallyEq_nhds, hball] with nearby hnearby hnearbyBall
    apply isJacobiStateDataAt_congr_of_eventuallyEq
      (I := I) (M := M) cov htor curve
        (partition.segmentState hmet hcurve hposition initial 0)
        (partition.stitchedState hmet hcurve hposition initial n) nearby
    · exact hnearby.symm.mono fun _ h => congrArg Prod.fst h
    · exact hnearby.symm.mono fun _ h => congrArg Prod.snd h
    · exact partition.segmentState_data_of_mem_ball
        hmet hcurve hposition initial 0 hnearbyBall
  · by_cases hright : (time : ℝ) = (partition.point (n + 1) : ℝ)
    · have heq := partition.stitchedStateValues_eventuallyEq_segmentState
        hmet hcurve hposition initial n
      have heqAt : stateValues curve
          (partition.stitchedState hmet hcurve hposition initial n) =ᶠ[
          𝓝 (time : ℝ)] stateValues curve
            (partition.segmentState hmet hcurve hposition initial n) := by
        rw [hright]
        exact heq
      have hball : ∀ᶠ nearby in 𝓝 (time : ℝ),
          nearby ∈ Metric.ball (partition.center n) (partition.frame n).radius := by
        rw [hright]
        exact Metric.isOpen_ball.mem_nhds (partition.segmentRightMem n)
      filter_upwards [heqAt.eventuallyEq_nhds, hball] with nearby hnearby hnearbyBall
      apply isJacobiStateDataAt_congr_of_eventuallyEq
        (I := I) (M := M) cov htor curve
          (partition.segmentState hmet hcurve hposition initial n)
          (partition.stitchedState hmet hcurve hposition initial n) nearby
      · exact hnearby.symm.mono fun _ h => congrArg Prod.fst h
      · exact hnearby.symm.mono fun _ h => congrArg Prod.snd h
      · exact partition.segmentState_data_of_mem_ball
          hmet hcurve hposition initial n hnearbyBall
    · have hinterior : (time : ℝ) ∈ Ioo
          (partition.point 0 : ℝ) (partition.point (n + 1) : ℝ) :=
        ⟨lt_of_le_of_ne htime.1 (Ne.symm hleft),
          lt_of_le_of_ne htime.2 hright⟩
      filter_upwards [Ioo_mem_nhds hinterior.1 hinterior.2] with nearby hnearby
      let nearbyInInterval : Icc first last := ⟨nearby,
        le_trans (partition.point 0).property.1 hnearby.1.le,
        le_trans hnearby.2.le (partition.point (n + 1)).property.2⟩
      exact partition.stitchedState_data hmet hcurve hposition initial n
        nearbyInInterval ⟨hnearby.1.le, hnearby.2.le⟩

end CompactJacobiFramePartition

open CompactJacobiFramePartition

theorem exists_locallyJacobiStateOn_Icc
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve first)) :
    ∃ state : JacobiStateAlong (I := I) curve,
      state.position first = initialPosition ∧
        state.derivative first = initialDerivative ∧
          IsLocallyJacobiStateOn
            (I := I) (M := M) cov htor curve state (Icc first last) := by
  rcases eq_or_lt_of_le hfirstLast with hfirstLastEq | hfirstLastLt
  · subst last
    rcases exists_local_jacobiStateAlongInChart
      (I := I) (M := M) cov htor hmet (curve first) curve first
        initialPosition initialDerivative hcurve
        (mem_extChartAt_source (curve first)) (hposition first) with
      ⟨state, hstatePosition, hstateDerivative, hstateData⟩
    refine ⟨state, hstatePosition, hstateDerivative, fun time htime => ?_⟩
    have htimeEq : time = first := le_antisymm htime.2 htime.1
    subst time
    exact hstateData
  · rcases exists_compactJacobiFramePartition
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition with
      ⟨partition⟩
    obtain ⟨index, hindex⟩ := partition.stationary
    have hindexPos : 0 < index := by
      by_contra hnot
      have hindexZero : index = 0 := Nat.eq_zero_of_not_pos hnot
      have hpointLast : (partition.point 0 : ℝ) = last := by
        simpa [hindexZero] using hindex index le_rfl
      exact hfirstLastLt.ne (partition.point_zero.symm.trans hpointLast)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hindexPos)
    let initialAtPoint :
        TangentSpace I (curve (partition.point 0 : ℝ)) ×
          TangentSpace I (curve (partition.point 0 : ℝ)) :=
      (initialPosition, initialDerivative)
    let state := partition.stitchedState hmet hcurve hposition initialAtPoint n
    refine ⟨state, ?_, ?_, fun time htime => ?_⟩
    · have hsource := partition.stitchedState_source
        hmet hcurve hposition initialAtPoint n
      have hsourcePosition := congrArg Prod.fst hsource
      have happly := congrArg state.position partition.point_zero
      exact happly.symm.trans hsourcePosition
    · have hsource := partition.stitchedState_source
        hmet hcurve hposition initialAtPoint n
      have hsourceDerivative := congrArg Prod.snd hsource
      have happly := congrArg state.derivative partition.point_zero
      exact happly.symm.trans hsourceDerivative
    · let timeInInterval : Icc first last := ⟨time, htime⟩
      have hleft : partition.point 0 ≤ timeInInterval := by
        change (partition.point 0 : ℝ) ≤ time
        rw [partition.point_zero]
        exact htime.1
      have hpointLast : (partition.point (n + 1) : ℝ) = last :=
        hindex (n + 1) le_rfl
      have hright : timeInInterval ≤ partition.point (n + 1) := by
        change time ≤ (partition.point (n + 1) : ℝ)
        rw [hpointLast]
        exact htime.2
      exact partition.stitchedState_locallyData hmet hcurve hposition
        initialAtPoint n timeInInterval ⟨hleft, hright⟩

theorem exists_jacobiStateOn_Icc
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve first)) :
    ∃ state : JacobiStateAlong (I := I) curve,
      state.position first = initialPosition ∧
        state.derivative first = initialDerivative ∧
          ∀ time ∈ Icc first last,
            IsJacobiStateDataAt (I := I) (M := M) cov htor curve state time := by
  rcases exists_locallyJacobiStateOn_Icc
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initialPosition initialDerivative with
    ⟨state, hstatePosition, hstateDerivative, hstateData⟩
  exact ⟨state, hstatePosition, hstateDerivative,
    fun time htime => (hstateData time htime).self_of_nhds⟩

theorem isLocallyJacobiStateOn_add
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (first second : JacobiStateAlong (I := I) curve) (times : Set ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve first times)
    (hsecond : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve second times) :
    IsLocallyJacobiStateOn (I := I) (M := M) cov htor curve
      (jacobiStateAdd curve first second) times := by
  intro time htime
  filter_upwards [hfirst time htime, hsecond time htime] with nearby hfirstNear hsecondNear
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve nearby :=
    ⟨hcurve.continuousAt, curve nearby, mem_extChartAt_source (curve nearby),
      (hposition nearby).differentiableAt (by norm_num)⟩
  exact isJacobiStateDataAt_add
    (I := I) (M := M) cov htor curve first second nearby hcurve
      hcurveDifferentiable hfirstNear hsecondNear

theorem isLocallyJacobiStateOn_const_smul
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (scalar : ℝ)
    (state : JacobiStateAlong (I := I) curve) (times : Set ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hstate : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve state times) :
    IsLocallyJacobiStateOn (I := I) (M := M) cov htor curve
      (jacobiStateConstSMul curve scalar state) times := by
  intro time htime
  filter_upwards [hstate time htime] with nearby hstateNear
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve nearby :=
    ⟨hcurve.continuousAt, curve nearby, mem_extChartAt_source (curve nearby),
      (hposition nearby).differentiableAt (by norm_num)⟩
  exact isJacobiStateDataAt_const_smul
    (I := I) (M := M) cov htor curve scalar state nearby hcurve
      hcurveDifferentiable hstateNear

noncomputable def compactJacobiState
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve first)) :
    JacobiStateAlong (I := I) curve :=
  Classical.choose (exists_locallyJacobiStateOn_Icc
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initialPosition initialDerivative)

@[simp] theorem compactJacobiState_sourcePosition
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve first)) :
    (compactJacobiState (I := I) (M := M) cov htor hmet curve hfirstLast
      hcurve hposition initialPosition initialDerivative).position first = initialPosition :=
  (Classical.choose_spec (exists_locallyJacobiStateOn_Icc
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initialPosition initialDerivative)).1

@[simp] theorem compactJacobiState_sourceDerivative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve first)) :
    (compactJacobiState (I := I) (M := M) cov htor hmet curve hfirstLast
      hcurve hposition initialPosition initialDerivative).derivative first = initialDerivative :=
  (Classical.choose_spec (exists_locallyJacobiStateOn_Icc
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initialPosition initialDerivative)).2.1

theorem compactJacobiState_locallyData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve first)) :
    IsLocallyJacobiStateOn (I := I) (M := M) cov htor curve
      (compactJacobiState (I := I) (M := M) cov htor hmet curve hfirstLast
        hcurve hposition initialPosition initialDerivative) (Icc first last) :=
  (Classical.choose_spec (exists_locallyJacobiStateOn_Icc
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initialPosition initialDerivative)).2.2

noncomputable def compactJacobiTransportLinearMap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (TangentSpace I (curve first) × TangentSpace I (curve first)) →ₗ[ℝ]
      (TangentSpace I (curve last) × TangentSpace I (curve last)) where
  toFun initial :=
    let state := compactJacobiState
      (I := I) (M := M) cov htor hmet curve hfirstLast
        hcurve hposition initial.1 initial.2
    (state.position last, state.derivative last)
  map_add' firstInitial secondInitial := by
    let firstState := compactJacobiState
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        firstInitial.1 firstInitial.2
    let secondState := compactJacobiState
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        secondInitial.1 secondInitial.2
    let sumState := jacobiStateAdd curve firstState secondState
    have hsumLocal := isLocallyJacobiStateOn_add
      (I := I) (M := M) cov htor curve firstState secondState (Icc first last)
        hcurve hposition
        (compactJacobiState_locallyData
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            firstInitial.1 firstInitial.2)
        (compactJacobiState_locallyData
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            secondInitial.1 secondInitial.2)
    let canonicalState := compactJacobiState
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        (firstInitial + secondInitial).1 (firstInitial + secondInitial).2
    have hcanonicalLocal := compactJacobiState_locallyData
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        (firstInitial + secondInitial).1 (firstInitial + secondInitial).2
    have hsourcePosition : canonicalState.position first = sumState.position first := by
      change canonicalState.position first =
        firstState.position first + secondState.position first
      simp [canonicalState, firstState, secondState]
    have hsourceDerivative : canonicalState.derivative first = sumState.derivative first := by
      change canonicalState.derivative first =
        firstState.derivative first + secondState.derivative first
      simp [canonicalState, firstState, secondState]
    have heq := locallyJacobiStateOn_Icc_unique
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        canonicalState sumState hcanonicalLocal hsumLocal first
        ⟨le_rfl, hfirstLast⟩ hsourcePosition hsourceDerivative last
        ⟨hfirstLast, le_rfl⟩
    exact Prod.ext heq.1 heq.2
  map_smul' scalar initial := by
    let state := compactJacobiState
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        initial.1 initial.2
    let scaledState := jacobiStateConstSMul curve scalar state
    have hscaledLocal := isLocallyJacobiStateOn_const_smul
      (I := I) (M := M) cov htor curve scalar state (Icc first last)
        hcurve hposition
        (compactJacobiState_locallyData
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            initial.1 initial.2)
    let canonicalState := compactJacobiState
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        (scalar • initial).1 (scalar • initial).2
    have hcanonicalLocal := compactJacobiState_locallyData
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        (scalar • initial).1 (scalar • initial).2
    have hsourcePosition : canonicalState.position first = scaledState.position first := by
      change canonicalState.position first = scalar • state.position first
      simp [canonicalState, state]
    have hsourceDerivative : canonicalState.derivative first = scaledState.derivative first := by
      change canonicalState.derivative first = scalar • state.derivative first
      simp [canonicalState, state]
    have heq := locallyJacobiStateOn_Icc_unique
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
        canonicalState scaledState hcanonicalLocal hscaledLocal first
        ⟨le_rfl, hfirstLast⟩ hsourcePosition hsourceDerivative last
        ⟨hfirstLast, le_rfl⟩
    exact Prod.ext heq.1 heq.2

theorem compactJacobiTransportLinearMap_apply
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first) × TangentSpace I (curve first)) :
    compactJacobiTransportLinearMap
        (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition initial =
      ((compactJacobiState
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            initial.1 initial.2).position last,
        (compactJacobiState
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            initial.1 initial.2).derivative last) := rfl

theorem compactJacobiTransportLinearMap_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    Function.Injective (compactJacobiTransportLinearMap
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro initial hinitial
  let state := compactJacobiState
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initial.1 initial.2
  let zeroState := jacobiStateConstSMul curve 0 state
  have hstateLocal := compactJacobiState_locallyData
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initial.1 initial.2
  have hzeroLocal := isLocallyJacobiStateOn_const_smul
    (I := I) (M := M) cov htor curve 0 state (Icc first last)
      hcurve hposition hstateLocal
  have htarget : (state.position last, state.derivative last) = 0 := by
    simpa only [state, compactJacobiTransportLinearMap_apply] using hinitial
  have heq := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      state zeroState hstateLocal hzeroLocal last ⟨hfirstLast, le_rfl⟩
      (by simpa [zeroState, jacobiStateConstSMul, stateValues] using congrArg Prod.fst htarget)
      (by simpa [zeroState, jacobiStateConstSMul, stateValues] using congrArg Prod.snd htarget)
      first ⟨le_rfl, hfirstLast⟩
  apply Prod.ext
  · simpa [state, zeroState, jacobiStateConstSMul] using heq.1
  · simpa [state, zeroState, jacobiStateConstSMul] using heq.2

noncomputable def compactJacobiTransport
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (TangentSpace I (curve first) × TangentSpace I (curve first)) ≃ₗ[ℝ]
      (TangentSpace I (curve last) × TangentSpace I (curve last)) := by
  let sourceBasis := tangentPairFinBasis (I := I) (curve first)
  let targetBasis := tangentPairFinBasis (I := I) (curve last)
  letI : FiniteDimensional ℝ
      (TangentSpace I (curve first) × TangentSpace I (curve first)) :=
    sourceBasis.finiteDimensional_of_finite
  letI : FiniteDimensional ℝ
      (TangentSpace I (curve last) × TangentSpace I (curve last)) :=
    targetBasis.finiteDimensional_of_finite
  exact LinearEquiv.ofInjectiveOfFinrankEq
    (compactJacobiTransportLinearMap
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition)
    (compactJacobiTransportLinearMap_injective
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition)
    (by
      rw [Module.finrank_eq_card_basis sourceBasis,
        Module.finrank_eq_card_basis targetBasis])

@[simp] theorem compactJacobiTransport_apply
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve first) × TangentSpace I (curve first)) :
    compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition initial =
      ((compactJacobiState
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            initial.1 initial.2).position last,
        (compactJacobiState
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            initial.1 initial.2).derivative last) := rfl

@[simp] theorem compactJacobiTransport_self
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (time : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current) :
    compactJacobiTransport
      (I := I) (M := M) cov htor hmet curve le_rfl hcurve hposition =
        LinearEquiv.refl ℝ
          (TangentSpace I (curve time) × TangentSpace I (curve time)) := by
  apply LinearEquiv.ext
  intro initial
  exact Prod.ext
    (compactJacobiState_sourcePosition
      (I := I) (M := M) cov htor hmet curve le_rfl hcurve hposition
        initial.1 initial.2)
    (compactJacobiState_sourceDerivative
      (I := I) (M := M) cov htor hmet curve le_rfl hcurve hposition
        initial.1 initial.2)

theorem compactJacobiTransport_trans
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first middle last : ℝ}
    (hfirstMiddle : first ≤ middle) (hmiddleLast : middle ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (compactJacobiTransport
      (I := I) (M := M) cov htor hmet curve hfirstMiddle hcurve hposition).trans
        (compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hmiddleLast hcurve hposition) =
      compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve (hfirstMiddle.trans hmiddleLast)
          hcurve hposition := by
  let hfirstLast := hfirstMiddle.trans hmiddleLast
  apply LinearEquiv.ext
  intro initial
  let longState := compactJacobiState
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initial.1 initial.2
  let firstState := compactJacobiState
    (I := I) (M := M) cov htor hmet curve hfirstMiddle hcurve hposition
      initial.1 initial.2
  have hlongLocal := compactJacobiState_locallyData
    (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
      initial.1 initial.2
  have hfirstLocal := compactJacobiState_locallyData
    (I := I) (M := M) cov htor hmet curve hfirstMiddle hcurve hposition
      initial.1 initial.2
  have hlongFirstLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve longState (Icc first middle) := by
    intro time htime
    exact hlongLocal time ⟨htime.1, htime.2.trans hmiddleLast⟩
  have hsourceFirstPosition : longState.position first = firstState.position first := by
    simp [longState, firstState]
  have hsourceFirstDerivative : longState.derivative first = firstState.derivative first := by
    simp [longState, firstState]
  have heqFirst := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet curve hfirstMiddle hcurve hposition
      longState firstState hlongFirstLocal hfirstLocal first
      ⟨le_rfl, hfirstMiddle⟩ hsourceFirstPosition hsourceFirstDerivative
  have hmiddle : (longState.position middle, longState.derivative middle) =
      compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve hfirstMiddle hcurve hposition initial := by
    have heq := heqFirst middle ⟨hfirstMiddle, le_rfl⟩
    exact Prod.ext heq.1 heq.2
  let middleInitial := compactJacobiTransport
    (I := I) (M := M) cov htor hmet curve hfirstMiddle hcurve hposition initial
  let secondState := compactJacobiState
    (I := I) (M := M) cov htor hmet curve hmiddleLast hcurve hposition
      middleInitial.1 middleInitial.2
  have hsecondLocal := compactJacobiState_locallyData
    (I := I) (M := M) cov htor hmet curve hmiddleLast hcurve hposition
      middleInitial.1 middleInitial.2
  have hlongSecondLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve longState (Icc middle last) := by
    intro time htime
    exact hlongLocal time ⟨hfirstMiddle.trans htime.1, htime.2⟩
  have hsourceSecond :
      (longState.position middle, longState.derivative middle) =
        (secondState.position middle, secondState.derivative middle) := by
    calc
      _ = middleInitial := hmiddle
      _ = _ := (Prod.ext
        (compactJacobiState_sourcePosition
          (I := I) (M := M) cov htor hmet curve hmiddleLast hcurve hposition
            middleInitial.1 middleInitial.2)
        (compactJacobiState_sourceDerivative
          (I := I) (M := M) cov htor hmet curve hmiddleLast hcurve hposition
            middleInitial.1 middleInitial.2)).symm
  have heqSecond := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet curve hmiddleLast hcurve hposition
      longState secondState hlongSecondLocal hsecondLocal middle
      ⟨le_rfl, hmiddleLast⟩ (congrArg Prod.fst hsourceSecond)
      (congrArg Prod.snd hsourceSecond) last ⟨hmiddleLast, le_rfl⟩
  exact Prod.ext heqSecond.1.symm heqSecond.2.symm

noncomputable def jacobiDataTransport
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first last : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (TangentSpace I (curve first) × TangentSpace I (curve first)) ≃ₗ[ℝ]
      (TangentSpace I (curve last) × TangentSpace I (curve last)) :=
  if hfirstLast : first ≤ last then
    compactJacobiTransport
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
  else
    (compactJacobiTransport
      (I := I) (M := M) cov htor hmet curve (le_of_not_ge hfirstLast)
        hcurve hposition).symm

theorem jacobiDataTransport_of_le
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    jacobiDataTransport
      (I := I) (M := M) cov htor hmet curve first last hcurve hposition =
        compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition := by
  rw [jacobiDataTransport, dif_pos hfirstLast]

theorem jacobiDataTransport_of_ge
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first last : ℝ} (hlastFirst : last ≤ first)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    jacobiDataTransport
      (I := I) (M := M) cov htor hmet curve first last hcurve hposition =
        (compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hlastFirst hcurve hposition).symm := by
  by_cases hfirstLast : first ≤ last
  · have heq : first = last := le_antisymm hfirstLast hlastFirst
    subst last
    rw [jacobiDataTransport_of_le
      (I := I) (M := M) cov htor hmet curve le_rfl hcurve hposition]
    rw [compactJacobiTransport_self]
    rfl
  · rw [jacobiDataTransport, dif_neg hfirstLast]

@[simp] theorem jacobiDataTransport_self
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (time : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current) :
    jacobiDataTransport
      (I := I) (M := M) cov htor hmet curve time time hcurve hposition =
        LinearEquiv.refl ℝ
          (TangentSpace I (curve time) × TangentSpace I (curve time)) := by
  rw [jacobiDataTransport_of_le
    (I := I) (M := M) cov htor hmet curve le_rfl hcurve hposition]
  exact compactJacobiTransport_self
    (I := I) (M := M) cov htor hmet curve time hcurve hposition

theorem jacobiDataTransport_eq_commonLower
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {lower first last : ℝ}
    (hlowerFirst : lower ≤ first) (hlowerLast : lower ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    jacobiDataTransport
      (I := I) (M := M) cov htor hmet curve first last hcurve hposition =
        (compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition).symm.trans
            (compactJacobiTransport
              (I := I) (M := M) cov htor hmet curve hlowerLast hcurve hposition) := by
  rcases le_total first last with hfirstLast | hlastFirst
  · rw [jacobiDataTransport_of_le
      (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition]
    have hcompose := compactJacobiTransport_trans
      (I := I) (M := M) cov htor hmet curve hlowerFirst hfirstLast hcurve hposition
    apply LinearEquiv.ext
    intro initial
    change compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition initial =
      compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve hlowerLast hcurve hposition
          ((compactJacobiTransport
            (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition).symm initial)
    calc
      _ = compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hfirstLast hcurve hposition
            (compactJacobiTransport
              (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition
                ((compactJacobiTransport
                  (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition).symm
                    initial)) := by rw [LinearEquiv.apply_symm_apply]
      _ = _ := LinearEquiv.congr_fun hcompose
        ((compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition).symm
            initial)
  · rw [jacobiDataTransport_of_ge
      (I := I) (M := M) cov htor hmet curve hlastFirst hcurve hposition]
    have hcompose := compactJacobiTransport_trans
      (I := I) (M := M) cov htor hmet curve hlowerLast hlastFirst hcurve hposition
    apply LinearEquiv.ext
    intro initial
    apply (compactJacobiTransport
      (I := I) (M := M) cov htor hmet curve hlastFirst hcurve hposition).injective
    rw [LinearEquiv.apply_symm_apply]
    change initial = compactJacobiTransport
      (I := I) (M := M) cov htor hmet curve hlastFirst hcurve hposition
        (compactJacobiTransport
          (I := I) (M := M) cov htor hmet curve hlowerLast hcurve hposition
            ((compactJacobiTransport
              (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition).symm
                initial))
    have happly := LinearEquiv.congr_fun hcompose
      ((compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve hlowerFirst hcurve hposition).symm initial)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using happly.symm

theorem jacobiDataTransport_trans
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first middle last : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (jacobiDataTransport
      (I := I) (M := M) cov htor hmet curve first middle hcurve hposition).trans
        (jacobiDataTransport
          (I := I) (M := M) cov htor hmet curve middle last hcurve hposition) =
      jacobiDataTransport
        (I := I) (M := M) cov htor hmet curve first last hcurve hposition := by
  let lower := min first (min middle last)
  have hlowerFirst : lower ≤ first := min_le_left _ _
  have hlowerMiddle : lower ≤ middle :=
    (min_le_right first (min middle last)).trans (min_le_left middle last)
  have hlowerLast : lower ≤ last :=
    (min_le_right first (min middle last)).trans (min_le_right middle last)
  rw [jacobiDataTransport_eq_commonLower
      (I := I) (M := M) cov htor hmet curve hlowerFirst hlowerMiddle hcurve hposition,
    jacobiDataTransport_eq_commonLower
      (I := I) (M := M) cov htor hmet curve hlowerMiddle hlowerLast hcurve hposition,
    jacobiDataTransport_eq_commonLower
      (I := I) (M := M) cov htor hmet curve hlowerFirst hlowerLast hcurve hposition]
  apply LinearEquiv.ext
  intro initial
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem compactJacobiState_eq_transport
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {first time last : ℝ}
    (hfirstTime : first ≤ time) (htimeLast : time ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (initial : TangentSpace I (curve first) × TangentSpace I (curve first)) :
    ((compactJacobiState
        (I := I) (M := M) cov htor hmet curve (hfirstTime.trans htimeLast)
          hcurve hposition initial.1 initial.2).position time,
      (compactJacobiState
        (I := I) (M := M) cov htor hmet curve (hfirstTime.trans htimeLast)
          hcurve hposition initial.1 initial.2).derivative time) =
      compactJacobiTransport
        (I := I) (M := M) cov htor hmet curve hfirstTime hcurve hposition initial := by
  let longState := compactJacobiState
    (I := I) (M := M) cov htor hmet curve (hfirstTime.trans htimeLast)
      hcurve hposition initial.1 initial.2
  let shortState := compactJacobiState
    (I := I) (M := M) cov htor hmet curve hfirstTime hcurve hposition
      initial.1 initial.2
  have hlongLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve longState (Icc first time) := by
    intro current hcurrent
    exact compactJacobiState_locallyData
      (I := I) (M := M) cov htor hmet curve (hfirstTime.trans htimeLast)
        hcurve hposition initial.1 initial.2 current
          ⟨hcurrent.1, hcurrent.2.trans htimeLast⟩
  have hshortLocal := compactJacobiState_locallyData
    (I := I) (M := M) cov htor hmet curve hfirstTime hcurve hposition
      initial.1 initial.2
  have heq := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet curve hfirstTime hcurve hposition
      longState shortState hlongLocal hshortLocal first ⟨le_rfl, hfirstTime⟩
      (by simp [longState, shortState]) (by simp [longState, shortState])
      time ⟨hfirstTime, le_rfl⟩
  exact Prod.ext heq.1 heq.2

noncomputable def jacobiTransportState
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    JacobiStateAlong (I := I) curve where
  position time := (jacobiDataTransport
    (I := I) (M := M) cov htor hmet curve source time hcurve hposition initial).1
  derivative time := (jacobiDataTransport
    (I := I) (M := M) cov htor hmet curve source time hcurve hposition initial).2

@[simp] theorem jacobiTransportState_source
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    ((jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial).position source,
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial).derivative source) =
      initial := by
  change jacobiDataTransport
    (I := I) (M := M) cov htor hmet curve source source hcurve hposition initial = initial
  rw [jacobiDataTransport_self]
  rfl

theorem jacobiTransportState_locallyData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    IsLocallyJacobiStateOn (I := I) (M := M) cov htor curve
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
      Set.univ := by
  intro time _
  let lower := min source (time - 1)
  let upper := max source (time + 1)
  have hlowerSource : lower ≤ source := min_le_left _ _
  have hlowerTime : lower ≤ time := by
    exact (min_le_right source (time - 1)).trans (by linarith)
  have htimeUpper : time ≤ upper := by
    exact (by linarith : time ≤ time + 1).trans (le_max_right source (time + 1))
  have hlowerTimeStrict : lower < time := by
    exact (min_le_right source (time - 1)).trans_lt (by linarith)
  have htimeUpperStrict : time < upper := by
    exact (by linarith : time < time + 1).trans_le (le_max_right source (time + 1))
  let initialAtLower := (compactJacobiTransport
    (I := I) (M := M) cov htor hmet curve hlowerSource hcurve hposition).symm initial
  let localState := compactJacobiState
    (I := I) (M := M) cov htor hmet curve (hlowerTime.trans htimeUpper)
      hcurve hposition initialAtLower.1 initialAtLower.2
  have hlocalNear := compactJacobiState_locallyData
    (I := I) (M := M) cov htor hmet curve (hlowerTime.trans htimeUpper)
      hcurve hposition initialAtLower.1 initialAtLower.2 time
        ⟨hlowerTime, htimeUpper⟩
  have heqValues : stateValues curve
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial) =ᶠ[𝓝 time]
      stateValues curve localState := by
    filter_upwards [Ioo_mem_nhds hlowerTimeStrict htimeUpperStrict] with current hcurrent
    have hlowerCurrent : lower ≤ current := hcurrent.1.le
    have hcurrentUpper : current ≤ upper := hcurrent.2.le
    have htransport := LinearEquiv.congr_fun
      (jacobiDataTransport_eq_commonLower
        (I := I) (M := M) cov htor hmet curve hlowerSource hlowerCurrent
          hcurve hposition) initial
    have hlocal := compactJacobiState_eq_transport
      (I := I) (M := M) cov htor hmet curve hlowerCurrent hcurrentUpper
        hcurve hposition initialAtLower
    have hpair :
        ((jacobiTransportState
            (I := I) (M := M) cov htor hmet curve source hcurve hposition initial).position current,
          (jacobiTransportState
            (I := I) (M := M) cov htor hmet curve source hcurve hposition initial).derivative current) =
        (localState.position current, localState.derivative current) := by
      exact htransport.trans hlocal.symm
    exact hpair
  filter_upwards [heqValues.eventuallyEq_nhds, hlocalNear] with nearby hnearby hlocalData
  apply isJacobiStateDataAt_congr_of_eventuallyEq
    (I := I) (M := M) cov htor curve localState
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
      nearby
  · exact hnearby.symm.mono fun _ h => congrArg Prod.fst h
  · exact hnearby.symm.mono fun _ h => congrArg Prod.snd h
  · exact hlocalData

noncomputable def IsJacobiStateOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (state : JacobiStateAlong (I := I) curve) (times : Set ℝ) : Prop :=
  IsGlobalGeodesic (I := I) (M := M) curve ∧
    ∀ time ∈ times,
      FieldAlongDifferentiableAt (I := I) curve state.position time ∧
        FieldAlongDifferentiableAt (I := I) curve state.derivative time ∧
          IsJacobiStateEquationAt (I := I) (M := M) cov htor curve state time

noncomputable def jacobiState
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) :
    JacobiStateAlong (I := I) curve where
  position := field
  derivative := fun time =>
    covariantDerivativeAlong (I := I) (M := M) curve field time

theorem isJacobiFieldOn_iff_isJacobiStateOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (times : Set ℝ) :
    IsJacobiFieldOn (I := I) (M := M) cov htor curve field times ↔
      IsJacobiStateOn (I := I) (M := M) cov htor curve
        (jacobiState curve field) times := by
  constructor
  · rintro ⟨hgeodesic, hfield⟩
    refine ⟨hgeodesic, fun time htime => ?_⟩
    exact ⟨(hfield time htime).1.1, (hfield time htime).1.2,
      rfl, (hfield time htime).2⟩
  · rintro ⟨hgeodesic, hstate⟩
    refine ⟨hgeodesic, fun time htime => ?_⟩
    exact ⟨⟨(hstate time htime).1, (hstate time htime).2.1⟩,
      (hstate time htime).2.2.2⟩

theorem isJacobiField_iff_isJacobiState
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) :
    IsJacobiField (I := I) (M := M) cov htor curve field ↔
      IsJacobiStateOn (I := I) (M := M) cov htor curve
        (jacobiState curve field) Set.univ := by
  exact isJacobiFieldOn_iff_isJacobiStateOn
    (I := I) (M := M) cov htor curve field Set.univ

theorem jacobiTransportState_isJacobiState
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    IsJacobiStateOn (I := I) (M := M) cov htor curve
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
      Set.univ := by
  refine ⟨hgeodesic, fun time _ => ?_⟩
  exact (jacobiTransportState_locallyData
    (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
      time (Set.mem_univ time)).self_of_nhds

theorem jacobiTransportState_position_isJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initial : TangentSpace I (curve source) × TangentSpace I (curve source)) :
    IsJacobiField (I := I) (M := M) cov htor curve
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial).position := by
  let state := jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
  have hstate := jacobiTransportState_isJacobiState
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition initial
  change IsJacobiStateOn (I := I) (M := M) cov htor curve state Set.univ at hstate
  have hstateEq : jacobiState curve state.position = state := by
    cases hstateValue : state with
    | mk position derivative =>
        apply congrArg (fun derivativeField =>
          ({ position := position, derivative := derivativeField } :
            JacobiStateAlong (I := I) curve))
        funext time
        have heq := (hstate.2 time (Set.mem_univ time)).2.2.1
        rw [hstateValue] at heq
        exact heq
  apply (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor curve state.position).mpr
  rw [hstateEq]
  exact hstate

theorem exists_jacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialPosition initialDerivative : TangentSpace I (curve source)) :
    ∃ field : FieldAlong (I := I) curve,
      IsJacobiField (I := I) (M := M) cov htor curve field ∧
        field source = initialPosition ∧
          covariantDerivativeAlong (I := I) (M := M) curve field source =
            initialDerivative := by
  let initial := (initialPosition, initialDerivative)
  let state := jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
  refine ⟨state.position,
    jacobiTransportState_position_isJacobiField
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition initial,
    ?_, ?_⟩
  · exact congrArg Prod.fst (jacobiTransportState_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
  · have hdata := (jacobiTransportState_locallyData
      (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
        source (Set.mem_univ source)).self_of_nhds
    exact hdata.2.2.1.trans (congrArg Prod.snd (jacobiTransportState_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition initial))

theorem jacobiField_unique
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (firstField secondField : FieldAlong (I := I) curve)
    (hfirst : IsJacobiField (I := I) (M := M) cov htor curve firstField)
    (hsecond : IsJacobiField (I := I) (M := M) cov htor curve secondField)
    (hinitialPosition : firstField source = secondField source)
    (hinitialDerivative :
      covariantDerivativeAlong (I := I) (M := M) curve firstField source =
        covariantDerivativeAlong (I := I) (M := M) curve secondField source) :
    firstField = secondField := by
  let firstState := jacobiState curve firstField
  let secondState := jacobiState curve secondField
  have hfirstState := (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor curve firstField).mp hfirst
  have hsecondState := (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor curve secondField).mp hsecond
  funext time
  let lower := min source time
  let upper := max source time
  have hfirstLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve firstState (Icc lower upper) := by
    intro current _
    exact Filter.Eventually.of_forall fun nearby =>
      hfirstState.2 nearby (Set.mem_univ nearby)
  have hsecondLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor curve secondState (Icc lower upper) := by
    intro current _
    exact Filter.Eventually.of_forall fun nearby =>
      hsecondState.2 nearby (Set.mem_univ nearby)
  have heq := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet curve (min_le_max : lower ≤ upper)
      hcurve hposition firstState secondState hfirstLocal hsecondLocal source
      ⟨min_le_left source time, le_max_left source time⟩
      hinitialPosition hinitialDerivative time
      ⟨min_le_right source time, le_max_right source time⟩
  exact heq.1

noncomputable def jacobiFieldLinearMap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (TangentSpace I (curve source) × TangentSpace I (curve source)) →ₗ[ℝ]
      FieldAlong (I := I) curve where
  toFun initial := (jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition initial).position
  map_add' first second := by
    funext time
    exact congrArg Prod.fst (map_add
      (jacobiDataTransport
        (I := I) (M := M) cov htor hmet curve source time hcurve hposition)
      first second)
  map_smul' scalar initial := by
    funext time
    exact congrArg Prod.fst (map_smul
      (jacobiDataTransport
        (I := I) (M := M) cov htor hmet curve source time hcurve hposition)
      scalar initial)

theorem jacobiFieldLinearMap_injective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    Function.Injective (jacobiFieldLinearMap
      (I := I) (M := M) cov htor hmet curve source hcurve hposition) := by
  intro first second hfields
  let firstState := jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition first
  let secondState := jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition second
  have hfirstSource := jacobiTransportState_source
    (I := I) (M := M) cov htor hmet curve source hcurve hposition first
  have hsecondSource := jacobiTransportState_source
    (I := I) (M := M) cov htor hmet curve source hcurve hposition second
  have hfirstData := (jacobiTransportState_locallyData
    (I := I) (M := M) cov htor hmet curve source hcurve hposition first
      source (Set.mem_univ source)).self_of_nhds
  have hsecondData := (jacobiTransportState_locallyData
    (I := I) (M := M) cov htor hmet curve source hcurve hposition second
      source (Set.mem_univ source)).self_of_nhds
  have hpositionFields : firstState.position = secondState.position := hfields
  have hcovariant := covariantDerivativeAlong_congr_of_eventuallyEq
    (I := I) (M := M) curve firstState.position secondState.position source
      (Filter.Eventually.of_forall fun time => congrFun hpositionFields time)
  apply Prod.ext
  · exact (congrArg Prod.fst hfirstSource).symm.trans
      ((congrFun hpositionFields source).trans (congrArg Prod.fst hsecondSource))
  · exact (congrArg Prod.snd hfirstSource).symm.trans
      (hfirstData.2.2.1.symm.trans
        (hcovariant.trans (hsecondData.2.2.1.trans (congrArg Prod.snd hsecondSource))))

noncomputable def jacobiInitialDataLinearEquiv
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (TangentSpace I (curve source) × TangentSpace I (curve source)) ≃ₗ[ℝ]
      (jacobiFieldLinearMap
        (I := I) (M := M) cov htor hmet curve source hcurve hposition).range :=
  LinearEquiv.ofInjective
    (jacobiFieldLinearMap
      (I := I) (M := M) cov htor hmet curve source hcurve hposition)
    (jacobiFieldLinearMap_injective
      (I := I) (M := M) cov htor hmet curve source hcurve hposition)

noncomputable def jacobiFieldsLinearEquivInitialData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (jacobiFieldLinearMap
      (I := I) (M := M) cov htor hmet curve source hcurve hposition).range ≃ₗ[ℝ]
      (TangentSpace I (curve source) × TangentSpace I (curve source)) :=
  (jacobiInitialDataLinearEquiv
    (I := I) (M := M) cov htor hmet curve source hcurve hposition).symm

theorem mem_jacobiFieldLinearMap_range_iff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (field : FieldAlong (I := I) curve) :
    field ∈ (jacobiFieldLinearMap
      (I := I) (M := M) cov htor hmet curve source hcurve hposition).range ↔
      IsJacobiField (I := I) (M := M) cov htor curve field := by
  constructor
  · rintro ⟨initial, rfl⟩
    exact jacobiTransportState_position_isJacobiField
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition initial
  · intro hfield
    let initial : TangentSpace I (curve source) × TangentSpace I (curve source) :=
      (field source, covariantDerivativeAlong (I := I) (M := M) curve field source)
    refine ⟨initial, ?_⟩
    apply jacobiField_unique
      (I := I) (M := M) cov htor hmet curve source hcurve hposition
        (jacobiFieldLinearMap
          (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
        field
        (jacobiTransportState_position_isJacobiField
          (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition initial)
        hfield
    · exact congrArg Prod.fst (jacobiTransportState_source
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
    · have hdata := (jacobiTransportState_locallyData
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
          source (Set.mem_univ source)).self_of_nhds
      exact hdata.2.2.1.trans (congrArg Prod.snd (jacobiTransportState_source
        (I := I) (M := M) cov htor hmet curve source hcurve hposition initial))

noncomputable def IsConjugateTime
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (source target : ℝ) : Prop :=
  ∃ field : FieldAlong (I := I) curve,
    IsJacobiField (I := I) (M := M) cov htor curve field ∧
      field source = 0 ∧ field target = 0 ∧ field ≠ 0

noncomputable def HasNoConjugateTimesOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (source : ℝ) (times : Set ℝ) : Prop :=
  ∀ target ∈ times,
    ¬ IsConjugateTime (I := I) (M := M) cov htor curve source target

noncomputable def zeroInitialJacobiEndpointLinearMap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve source) →ₗ[ℝ] TangentSpace I (curve target) :=
  (LinearMap.fst ℝ (TangentSpace I (curve target))
      (TangentSpace I (curve target))).comp
    ((jacobiDataTransport
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition).toLinearMap.comp
        (LinearMap.inr ℝ (TangentSpace I (curve source))
          (TangentSpace I (curve source))))

@[simp] theorem zeroInitialJacobiEndpointLinearMap_apply
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialDerivative : TangentSpace I (curve source)) :
    zeroInitialJacobiEndpointLinearMap
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition
        initialDerivative =
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition
          (0, initialDerivative)).position target := rfl

noncomputable def IsZeroInitialJacobiEndpointInjective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) : Prop :=
  Function.Injective (zeroInitialJacobiEndpointLinearMap
    (I := I) (M := M) cov htor hmet curve source target hcurve hposition)

noncomputable def jacobiExponentialDifferential
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    TangentSpace I (curve source) →ₗ[ℝ] TangentSpace I (curve target) :=
  zeroInitialJacobiEndpointLinearMap
    (I := I) (M := M) cov htor hmet curve source target hcurve hposition

noncomputable def expMapTangentMap
    (p : M) (velocity : TangentSpace I p) :
    TangentSpace I p →L[ℝ]
      TangentSpace I (expMap (I := I) (M := M) p velocity) :=
  mfderiv 𝓘(ℝ, TangentSpace I p) I
    (fun tangent => expMap (I := I) (M := M) p tangent) velocity

noncomputable def geodesicTimeTangentMap
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    TangentSpace I p →L[ℝ]
      TangentSpace I (geodesic (I := I) (M := M) p velocity time) :=
  mfderiv 𝓘(ℝ, TangentSpace I p) I
    (fun tangent => geodesic (I := I) (M := M) p tangent time) velocity

noncomputable def geodesicVelocityVariation
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    FieldAlong (I := I) (geodesic (I := I) (M := M) p velocity) :=
  fun time => geodesicTimeTangentMap
    (I := I) (M := M) p velocity time initialDerivative

omit [CompleteSpace E] in
@[simp] theorem geodesicVelocityVariation_zero
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    geodesicVelocityVariation
      (I := I) (M := M) p velocity initialDerivative 0 = 0 := by
  have hconstant :
      (fun tangent : TangentSpace I p =>
        geodesic (I := I) (M := M) p tangent 0) = fun _ => p := by
    funext tangent
    simp only [geodesic, globalGeodesicOrbit_initial]
  unfold geodesicVelocityVariation geodesicTimeTangentMap
  rw [hconstant, mfderiv_const]
  rfl

omit [CompleteSpace E] in
@[simp] theorem geodesicVelocityVariation_one
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    geodesicVelocityVariation
        (I := I) (M := M) p velocity initialDerivative 1 =
      expMapTangentMap (I := I) (M := M) p velocity initialDerivative := by
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mfderiv_eq_modelToTangent_fderiv_chart
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : M) (f : V → M) (x w : V)
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x)
    (hsource : f x ∈ (extChartAt I q).source) :
    mfderiv 𝓘(ℝ, V) I f x w =
      Submission.GeodesicODE.modelToTangent I q (f x)
        (fderiv ℝ (fun y => extChartAt I q (f y)) x w) := by
  apply (isInvertible_mfderiv_extChartAt hsource).injective
  rw [mfderiv_extChartAt_apply_modelToTangent q (f x) hsource]
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I q) (f x) :=
    mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hsource)
  have hcomp := mfderiv_comp_apply x hchart hf w
  rw [mfderiv_eq_fderiv] at hcomp
  exact hcomp.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tangentFiberInclusion_contMDiff_two (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I.tangent 2
      (fun tangent : TangentSpace I p =>
        (⟨p, tangent⟩ : TangentBundle I M)) := by
  intro velocity
  let trivialization :=
    FiberBundle.trivializationAt E (fun x : M => TangentSpace I x) p
  have hp : p ∈ trivialization.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (fun x : M => TangentSpace I x) p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  have hlinear : (fun tangent : TangentSpace I p =>
      (trivialization (⟨p, tangent⟩ : TangentBundle I M)).2) =
      trivialization.continuousLinearEquivAt ℝ p hp := by
    funext tangent
    exact congrArg Prod.snd
      (trivialization.apply_eq_prod_continuousLinearEquivAt ℝ p hp tangent)
  rw [hlinear]
  exact (trivialization.continuousLinearEquivAt ℝ p hp).contDiff.contMDiff.contMDiffAt

omit [CompleteSpace E] in
theorem geodesic_fixedTime_contMDiffAt_two
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 2
      (fun tangent => geodesic (I := I) (M := M) p tangent time) velocity := by
  have hstate := (globalGeodesicOrbit_fixedTime_contMDiffAt_two
    (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M) time).comp velocity
      ((tangentFiberInclusion_contMDiff_two (I := I) (M := M) p) velocity)
  exact (Bundle.contMDiffAt_proj (IB := I) (n := 2) (TangentSpace I)).comp
    velocity hstate

omit [CompleteSpace E] in
theorem expMapFiber_contMDiff_two (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I 2
      (fun tangent => expMap (I := I) (M := M) p tangent) := by
  intro velocity
  have hcomp := (totalExpMap_contMDiff_two
    (I := I) (M := M)).contMDiffAt.comp velocity
      ((tangentFiberInclusion_contMDiff_two (I := I) (M := M) p) velocity)
  apply hcomp.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun tangent => by
    rfl

omit [CompleteSpace E] in
theorem geodesicTimeTangentMap_eq_expMapTangentMap_smul
    (p : M) (velocity initialDerivative : TangentSpace I p) (time : ℝ) :
    geodesicTimeTangentMap (I := I) (M := M) p velocity time initialDerivative =
      expMapTangentMap (I := I) (M := M) p (time • velocity)
        (time • initialDerivative) := by
  let scaleMap : TangentSpace I p →L[ℝ] TangentSpace I p :=
    time • ContinuousLinearMap.id ℝ (TangentSpace I p)
  let scale : TangentSpace I p → TangentSpace I p := fun tangent => time • tangent
  have hscaleEq : scale = scaleMap := by
    funext tangent
    simp only [scale, scaleMap, smul_apply, ContinuousLinearMap.id_apply]
  have hscaleDeriv : HasMFDerivAt 𝓘(ℝ, TangentSpace I p)
      𝓘(ℝ, TangentSpace I p) scale velocity scaleMap := by
    apply HasFDerivAt.hasMFDerivAt
    rw [hscaleEq]
    exact scaleMap.hasFDerivAt
  let exponential : TangentSpace I p → M := fun tangent =>
    expMap (I := I) (M := M) p tangent
  have hexponential : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I exponential
      (scale velocity) :=
    (expMapFiber_contMDiff_two (I := I) (M := M) p (scale velocity)).mdifferentiableAt
      (by norm_num)
  have hcomp := mfderiv_comp_apply velocity hexponential
    hscaleDeriv.mdifferentiableAt initialDerivative
  have hfunctions : exponential ∘ scale =
      fun tangent => geodesic (I := I) (M := M) p tangent time := by
    funext tangent
    dsimp only [Function.comp_apply, exponential, scale]
    exact expMap_smul (I := I) (M := M) p tangent time
  rw [mfderiv_congr hfunctions] at hcomp
  have hscaleMap := congrArg (fun linearMap => linearMap initialDerivative)
    hscaleDeriv.mfderiv
  change geodesicTimeTangentMap (I := I) (M := M) p velocity time
      initialDerivative = expMapTangentMap (I := I) (M := M) p (time • velocity)
        (time • initialDerivative)
  change geodesicTimeTangentMap (I := I) (M := M) p velocity time
      initialDerivative = _ at hcomp
  rw [show scale velocity = time • velocity from rfl] at hcomp
  have hscaleApply : scaleMap initialDerivative = time • initialDerivative := by
    simp only [scaleMap, smul_apply, ContinuousLinearMap.id_apply]
  rw [show mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
      scale velocity initialDerivative = time • initialDerivative by
    exact hscaleMap.trans hscaleApply] at hcomp
  exact hcomp

@[simp] theorem jacobiExponentialDifferential_apply
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (initialDerivative : TangentSpace I (curve source)) :
    jacobiExponentialDifferential
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition
        initialDerivative =
      (jacobiTransportState
        (I := I) (M := M) cov htor hmet curve source hcurve hposition
          (0, initialDerivative)).position target := by
  rfl

theorem jacobiExponentialDifferential_injective_iff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    Function.Injective (jacobiExponentialDifferential
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition) ↔
      IsZeroInitialJacobiEndpointInjective
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition := by
  rfl

theorem isZeroInitialJacobiEndpointInjective_of_not_isConjugateTime
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hnotConjugate : ¬ IsConjugateTime
      (I := I) (M := M) cov htor curve source target) :
    IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition := by
  intro first second hequal
  let difference := first - second
  let field := (jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
      (0, difference)).position
  have hfieldJacobi : IsJacobiField
      (I := I) (M := M) cov htor curve field :=
    jacobiTransportState_position_isJacobiField
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
        (0, difference)
  have hfieldSource : field source = 0 := by
    exact congrArg Prod.fst (jacobiTransportState_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition
        (0, difference))
  have hfieldTarget : field target = 0 := by
    have hdifference : zeroInitialJacobiEndpointLinearMap
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition
          difference = 0 := by
      rw [map_sub, hequal, sub_self]
    exact hdifference
  have hfieldZero : field = 0 := by
    by_contra hfieldNonzero
    exact hnotConjugate
      ⟨field, hfieldJacobi, hfieldSource, hfieldTarget, hfieldNonzero⟩
  have hinitial : ((0 : TangentSpace I (curve source)), difference) =
      ((0 : TangentSpace I (curve source)),
        (0 : TangentSpace I (curve source))) := by
    have hinjective := jacobiFieldLinearMap_injective
      (I := I) (M := M) cov htor hmet curve source hcurve hposition
    apply hinjective
    change (jacobiFieldLinearMap
      (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        ((0 : TangentSpace I (curve source)), difference) =
      (jacobiFieldLinearMap
        (I := I) (M := M) cov htor hmet curve source hcurve hposition) 0
    rw [map_zero]
    exact hfieldZero
  have hdifference : difference = 0 := congrArg Prod.snd hinitial
  exact sub_eq_zero.mp hdifference

theorem not_isConjugateTime_of_isZeroInitialJacobiEndpointInjective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition) :
    ¬ IsConjugateTime
      (I := I) (M := M) cov htor curve source target := by
  rintro ⟨field, hfieldJacobi, hfieldSource, hfieldTarget, hfieldNonzero⟩
  have hfieldRange := (mem_jacobiFieldLinearMap_range_iff
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      field).2 hfieldJacobi
  rcases hfieldRange with ⟨⟨initialPosition, initialDerivative⟩, hfield⟩
  have hsourceData := congrArg Prod.fst (jacobiTransportState_source
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
      (initialPosition, initialDerivative))
  have hinitialPosition : initialPosition = 0 := by
    exact hsourceData.symm.trans ((congrFun hfield source).trans hfieldSource)
  subst initialPosition
  have hinitialDerivative : initialDerivative = 0 := by
    apply hinjective
    rw [map_zero]
    exact (congrFun hfield target).trans hfieldTarget
  subst initialDerivative
  apply hfieldNonzero
  exact hfield.symm.trans (map_zero _)

theorem not_isConjugateTime_iff_isZeroInitialJacobiEndpointInjective
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    (¬ IsConjugateTime
      (I := I) (M := M) cov htor curve source target) ↔
      IsZeroInitialJacobiEndpointInjective
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition := by
  exact ⟨isZeroInitialJacobiEndpointInjective_of_not_isConjugateTime
    (I := I) (M := M) cov htor hmet curve source target hgeodesic hcurve hposition,
    not_isConjugateTime_of_isZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hgeodesic hcurve hposition⟩

noncomputable def zeroInitialJacobiEndpointLinearEquiv
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition) :
    TangentSpace I (curve source) ≃ₗ[ℝ] TangentSpace I (curve target) := by
  let sourceBasis := tangentFinBasis (I := I) (curve source)
  let targetBasis := tangentFinBasis (I := I) (curve target)
  letI : FiniteDimensional ℝ (TangentSpace I (curve source)) :=
    sourceBasis.finiteDimensional_of_finite
  letI : FiniteDimensional ℝ (TangentSpace I (curve target)) :=
    targetBasis.finiteDimensional_of_finite
  exact LinearEquiv.ofInjectiveOfFinrankEq
    (zeroInitialJacobiEndpointLinearMap
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition)
    hinjective
    (by
      rw [Module.finrank_eq_card_basis sourceBasis,
        Module.finrank_eq_card_basis targetBasis])

@[simp] theorem zeroInitialJacobiEndpointLinearEquiv_apply
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition)
    (initialDerivative : TangentSpace I (curve source)) :
    zeroInitialJacobiEndpointLinearEquiv
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition hinjective
        initialDerivative =
      zeroInitialJacobiEndpointLinearMap
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition
        initialDerivative := rfl

noncomputable def zeroInitialJacobiBasisField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (index : Fin (Module.finrank ℝ E)) : FieldAlong (I := I) curve :=
  (jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
      (0, tangentFinBasis (I := I) (curve source) index)).position

@[simp] theorem zeroInitialJacobiBasisField_source
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (index : Fin (Module.finrank ℝ E)) :
    zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index source = 0 := by
  exact congrArg Prod.fst (jacobiTransportState_source
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
      (0, tangentFinBasis (I := I) (curve source) index))

theorem zeroInitialJacobiBasisField_isJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (index : Fin (Module.finrank ℝ E)) :
    IsJacobiField (I := I) (M := M) cov htor curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index) := by
  exact jacobiTransportState_position_isJacobiField
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      (0, tangentFinBasis (I := I) (curve source) index)

theorem zeroInitialJacobiBasisField_isJacobiFieldOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (index : Fin (Module.finrank ℝ E)) :
    IsJacobiFieldOn (I := I) (M := M) cov htor curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index) times := by
  have hfield := zeroInitialJacobiBasisField_isJacobiField
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition index
  exact ⟨hfield.1, fun time _ => hfield.2 time (Set.mem_univ time)⟩

noncomputable def zeroInitialJacobiEndpointBasis
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (curve target)) :=
  (tangentFinBasis (I := I) (curve source)).map
    (zeroInitialJacobiEndpointLinearEquiv
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition hinjective)

@[simp] theorem zeroInitialJacobiEndpointBasis_apply
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition)
    (index : Fin (Module.finrank ℝ E)) :
    zeroInitialJacobiEndpointBasis
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition hinjective index =
      zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index target := by
  rw [zeroInitialJacobiEndpointBasis, Module.Basis.map_apply,
    zeroInitialJacobiEndpointLinearEquiv_apply,
    zeroInitialJacobiEndpointLinearMap_apply]
  rfl

theorem zeroInitialJacobiEndpointBasis_sum_repr
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source target : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition)
    (vector : TangentSpace I (curve target)) :
    (∑ index,
      (zeroInitialJacobiEndpointBasis
        (I := I) (M := M) cov htor hmet curve source target hcurve hposition
          hinjective).repr vector index •
        zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition index target) =
      vector := by
  simpa only [zeroInitialJacobiEndpointBasis_apply] using
    (zeroInitialJacobiEndpointBasis
      (I := I) (M := M) cov htor hmet curve source target hcurve hposition
        hinjective).sum_repr vector

noncomputable def IsZeroInitialJacobiEndpointInjectiveOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) : Prop :=
  ∀ target ∈ times, IsZeroInitialJacobiEndpointInjective
    (I := I) (M := M) cov htor hmet curve source target hcurve hposition

theorem hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    HasNoConjugateTimesOn
        (I := I) (M := M) cov htor curve source times ↔
      IsZeroInitialJacobiEndpointInjectiveOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition := by
  constructor
  · intro hnoConjugate target htarget
    exact (not_isConjugateTime_iff_isZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hgeodesic hcurve hposition).mp
        (hnoConjugate target htarget)
  · intro hinjective target htarget
    exact (not_isConjugateTime_iff_isZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source target hgeodesic hcurve hposition).mpr
        (hinjective target htarget)

noncomputable def zeroInitialJacobiCoordinatesOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve) (index : Fin (Module.finrank ℝ E))
    (time : ℝ) : ℝ := by
  classical
  exact if htime : time ∈ times then
      (zeroInitialJacobiEndpointBasis
        (I := I) (M := M) cov htor hmet curve source time hcurve hposition
          (hinjective time htime)).repr (field time) index
    else 0

theorem sum_zeroInitialJacobiCoordinatesOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve) (time : ℝ) (htime : time ∈ times) :
    (∑ index,
      zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field index time •
        zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition index time) =
      field time := by
  classical
  simp only [zeroInitialJacobiCoordinatesOn, dif_pos htime]
  exact zeroInitialJacobiEndpointBasis_sum_repr
    (I := I) (M := M) cov htor hmet curve source time hcurve hposition
      (hinjective time htime) (field time)

noncomputable def zeroInitialJacobiCoordinateMatrix
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (time : ℝ) : Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ :=
  (Module.finBasis ℝ E).toMatrix fun index =>
    fieldAlongCoordinate (I := I) p curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index) time

noncomputable def fieldAlongCoordinateVector
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    Fin (Module.finrank ℝ E) → ℝ :=
  (Module.finBasis ℝ E).equivFun
    (fieldAlongCoordinate (I := I) p curve field time)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongCoordinate_eq_linearEquivAt
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    fieldAlongCoordinate (I := I) p curve field time =
      (trivializationAt E (TangentSpace I) p).linearEquivAt
        ℝ (curve time) hbase (field time) := by
  rfl

theorem zeroInitialJacobiCoordinateMatrix_differentiableAt
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source time : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (hsource : curve time ∈ (extChartAt I p).source) :
    DifferentiableAt ℝ
      (zeroInitialJacobiCoordinateMatrix
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition) time := by
  change DifferentiableAt ℝ (fun current row column =>
    ((Module.finBasis ℝ E).repr
      (fieldAlongCoordinate (I := I) p curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition column)
        current)) row) time
  rw [differentiableAt_pi]
  intro row
  rw [differentiableAt_pi]
  intro column
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      (hposition time).differentiableAt (by norm_num)⟩
  have hfield := (zeroInitialJacobiBasisField_isJacobiField
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      column).2 time (Set.mem_univ time)
  have hcoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition column)
      time hcurve hsource hcurveDifferentiable).mp hfield.1.1
  have hcoordinates : DifferentiableAt ℝ (fun current =>
      (Module.finBasis ℝ E).equivFun
        (fieldAlongCoordinate (I := I) p curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition column)
          current)) time :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.differentiableAt.comp
      time hcoordinate
  exact (differentiableAt_pi.mp hcoordinates) row

theorem deriv_zeroInitialJacobiBasisFieldCoordinate_source
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (index : Fin (Module.finrank ℝ E)) :
    deriv (fieldAlongCoordinate (I := I) (curve source) curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index)) source =
      Module.finBasis ℝ E index := by
  let p := curve source
  let initial : TangentSpace I p × TangentSpace I p :=
    (0, tangentFinBasis (I := I) p index)
  let state := jacobiTransportState
    (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
  let field : FieldAlong (I := I) curve := state.position
  have hsource : curve source ∈ (extChartAt I p).source :=
    mem_extChartAt_source p
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve source :=
    ⟨hcurve.continuousAt, p, hsource,
      (hposition source).differentiableAt (by norm_num)⟩
  have hdata := (jacobiTransportState_locallyData
    (I := I) (M := M) cov htor hmet curve source hcurve hposition initial
      source (Set.mem_univ source)).self_of_nhds
  have hfieldDifferentiable : FieldAlongDifferentiableAt
      (I := I) curve field source := hdata.1
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve field source hcurve hsource hcurveDifferentiable).mp
      hfieldDifferentiable
  have hfieldCoordinateZero : fieldAlongCoordinate
      (I := I) p curve field source = 0 := by
    rw [fieldAlongCoordinate_eq_linearEquivAt
      (I := I) p curve field source
        (mem_baseSet_trivializationAt E (TangentSpace I) p)]
    have hstateSource := congrArg Prod.fst (jacobiTransportState_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition initial)
    rw [show field source = 0 by exact hstateSource]
    exact map_zero _
  have hcoordinateDerivative := fieldAlongCoordinate_covariantDerivativeAlong
    (I := I) (M := M) p curve field source hcurve hsource
      ((hposition source).differentiableAt (by norm_num)) hfieldCoordinate
  have hderivEq : deriv (fieldAlongCoordinate (I := I) p curve field) source =
      fieldAlongCoordinate (I := I) p curve
        (fun time => covariantDerivativeAlong
          (I := I) (M := M) curve field time) source := by
    rw [hcoordinateDerivative]
    simp only [covariantCoordinateDerivative, hfieldCoordinateZero, map_zero, add_zero]
  have hcovariant : covariantDerivativeAlong
      (I := I) (M := M) curve field source = tangentFinBasis (I := I) p index := by
    exact hdata.2.2.1.trans (congrArg Prod.snd (jacobiTransportState_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition initial))
  change deriv (fieldAlongCoordinate (I := I) p curve field) source =
    Module.finBasis ℝ E index
  rw [hderivEq, fieldAlongCoordinate_eq_linearEquivAt
    (I := I) p curve
      (fun time => covariantDerivativeAlong (I := I) (M := M) curve field time)
      source (mem_baseSet_trivializationAt E (TangentSpace I) p), hcovariant]
  simp only [tangentFinBasis, Module.Basis.map_apply]
  let hp := mem_baseSet_trivializationAt E (TangentSpace I) p
  change ((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ p hp)
    (((trivializationAt E (TangentSpace I) p).linearEquivAt ℝ p hp).symm
      (Module.finBasis ℝ E index)) = Module.finBasis ℝ E index
  exact LinearEquiv.apply_symm_apply _ _

theorem deriv_zeroInitialJacobiCoordinateMatrix_source
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    deriv (zeroInitialJacobiCoordinateMatrix
      (I := I) (M := M) (curve source) cov htor hmet curve source hcurve hposition)
      source = 1 := by
  let matrix := zeroInitialJacobiCoordinateMatrix
    (I := I) (M := M) (curve source) cov htor hmet curve source hcurve hposition
  have hmatrix := zeroInitialJacobiCoordinateMatrix_differentiableAt
    (I := I) (M := M) (curve source) cov htor hmet curve source source hgeodesic
      hcurve hposition (mem_extChartAt_source (curve source))
  change DifferentiableAt ℝ matrix source at hmatrix
  change deriv matrix source = 1
  have houter := deriv_pi (𝕜 := ℝ)
    (fun row => (differentiableAt_pi.mp hmatrix row))
  change deriv matrix source =
    (fun row => deriv (fun current => matrix current row) source) at houter
  rw [houter]
  funext row
  rw [deriv_pi (fun column =>
    differentiableAt_pi.mp (differentiableAt_pi.mp hmatrix row) column)]
  funext column
  let field := zeroInitialJacobiBasisField
    (I := I) (M := M) cov htor hmet curve source hcurve hposition column
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve source :=
    ⟨hcurve.continuousAt, curve source, mem_extChartAt_source (curve source),
      (hposition source).differentiableAt (by norm_num)⟩
  have hfieldData := (zeroInitialJacobiBasisField_isJacobiField
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      column).2 source (Set.mem_univ source)
  have hcoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve source) curve field source hcurve
      (mem_extChartAt_source (curve source)) hcurveDifferentiable).mp hfieldData.1.1
  have hvectorHasDerivative :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      source hcoordinate.hasDerivAt
  have hvectorDerivative := hvectorHasDerivative.deriv
  have hentryDerivative := congrFun hvectorDerivative row
  have hbasisDerivative :=
    deriv_zeroInitialJacobiBasisFieldCoordinate_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition column
  rw [hbasisDerivative] at hentryDerivative
  have hcomponentDerivative := congrFun (deriv_pi (𝕜 := ℝ)
    (fun current => (differentiableAt_pi.mp
      hvectorHasDerivative.differentiableAt current))) row
  have hscalarDerivative := hcomponentDerivative.symm.trans hentryDerivative
  change deriv (fun current => ((Module.finBasis ℝ E).repr
    (fieldAlongCoordinate (I := I) (curve source) curve field current)) row) source =
      (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) row column
  change deriv (fun current => ((Module.finBasis ℝ E).repr
    (fieldAlongCoordinate (I := I) (curve source) curve field current)) row) source =
      ((Module.finBasis ℝ E).repr (Module.finBasis ℝ E column)) row at hscalarDerivative
  rw [hscalarDerivative]
  simp only [Module.Basis.repr_self, Matrix.one_apply]
  by_cases hrow : row = column
  · subst row
    simp
  · simp [hrow]

omit [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongCoordinateVector_differentiableAt
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    DifferentiableAt ℝ
      (fieldAlongCoordinateVector (I := I) p curve field) time := by
  have hcoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve field time hcurve hsource hcurveDifferentiable).mp hfield
  exact (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.differentiableAt.comp
    time hcoordinate

theorem zeroInitialJacobiCoordinateMatrix_eq_toMatrix
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source time : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source time hcurve hposition) :
    zeroInitialJacobiCoordinateMatrix
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition time =
      (Module.finBasis ℝ E).toMatrix
        ((zeroInitialJacobiEndpointBasis
          (I := I) (M := M) cov htor hmet curve source time hcurve hposition
            hinjective).map
          ((trivializationAt E (TangentSpace I) p).linearEquivAt
            ℝ (curve time) hbase)) := by
  classical
  ext row column
  simp only [zeroInitialJacobiCoordinateMatrix, Module.Basis.toMatrix_apply,
    Module.Basis.map_apply, zeroInitialJacobiEndpointBasis_apply]
  rw [fieldAlongCoordinate_eq_linearEquivAt
    (I := I) p curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition column)
      time hbase]

theorem zeroInitialJacobiCoordinateMatrix_isUnit
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source time : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source time hcurve hposition) :
    IsUnit (zeroInitialJacobiCoordinateMatrix
      (I := I) (M := M) p cov htor hmet curve source hcurve hposition time) := by
  classical
  let coordinateEquiv :=
    (trivializationAt E (TangentSpace I) p).linearEquivAt
      ℝ (curve time) hbase
  let endpointBasis := zeroInitialJacobiEndpointBasis
    (I := I) (M := M) cov htor hmet curve source time hcurve hposition hinjective
  let coordinateBasis := endpointBasis.map coordinateEquiv
  have hmatrix : zeroInitialJacobiCoordinateMatrix
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition time =
      (Module.finBasis ℝ E).toMatrix coordinateBasis :=
    zeroInitialJacobiCoordinateMatrix_eq_toMatrix
      (I := I) (M := M) p cov htor hmet curve source time hcurve hposition
        hbase hinjective
  rw [hmatrix]
  apply IsUnit.of_mul_eq_one (coordinateBasis.toMatrix (Module.finBasis ℝ E))
  rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]

noncomputable def zeroInitialJacobiMatrixCoordinates
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (field : FieldAlong (I := I) curve) (index : Fin (Module.finrank ℝ E))
    (time : ℝ) : ℝ :=
  let matrix := zeroInitialJacobiCoordinateMatrix
    (I := I) (M := M) p cov htor hmet curve source hcurve hposition time
  matrix.det⁻¹ * ∑ column, matrix.adjugate index column *
    fieldAlongCoordinateVector (I := I) p curve field time column

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem cramerCoordinate_eq_inv_mulVec
    {n : Type*} [Fintype n] [DecidableEq n]
    (matrix : Matrix n n ℝ) (vector : n → ℝ) (index : n) :
    matrix.det⁻¹ * ∑ column, matrix.adjugate index column * vector column =
      ((matrix⁻¹).mulVec vector) index := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

theorem zeroInitialJacobiCoordinateMatrix_source
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    zeroInitialJacobiCoordinateMatrix
      (I := I) (M := M) (curve source) cov htor hmet curve source hcurve hposition
        source = 0 := by
  classical
  ext row column
  simp only [zeroInitialJacobiCoordinateMatrix, Module.Basis.toMatrix_apply]
  have hcoordinate : fieldAlongCoordinate (I := I) (curve source) curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition column)
      source = 0 := by
    rw [fieldAlongCoordinate_eq_linearEquivAt
      (I := I) (curve source) curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition column)
        source (mem_baseSet_trivializationAt E (TangentSpace I) (curve source))]
    rw [zeroInitialJacobiBasisField_source]
    exact map_zero _
  rw [hcoordinate]
  simp

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongCoordinateVector_eq_zero
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hfield : field time = 0) :
    fieldAlongCoordinateVector (I := I) p curve field time = 0 := by
  have hcoordinate : fieldAlongCoordinate (I := I) p curve field time = 0 := by
    rw [fieldAlongCoordinate_eq_linearEquivAt (I := I) p curve field time hbase,
      hfield]
    exact map_zero _
  funext row
  unfold fieldAlongCoordinateVector
  rw [hcoordinate]
  simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem inv_slope_mulVec_slope
    {n : Type*} [Fintype n] [DecidableEq n]
    (matrix : ℝ → Matrix n n ℝ) (vector : ℝ → n → ℝ) (source time : ℝ)
    (htime : time ≠ source) (hmatrixSource : matrix source = 0)
    (hvectorSource : vector source = 0) (hunit : IsUnit (matrix time).det) :
    ((matrix time)⁻¹).mulVec (vector time) =
      ((slope matrix source time)⁻¹).mulVec (slope vector source time) := by
  rw [slope_def_module, slope_def_module, hmatrixSource, hvectorSource, sub_zero,
    sub_zero]
  letI : Invertible ((time - source)⁻¹) :=
    invertibleOfNonzero (inv_ne_zero (sub_ne_zero.mpr htime))
  rw [Matrix.inv_smul (matrix time) ((time - source)⁻¹) hunit,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, invOf_mul_self, one_smul]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem matrixDet_differentiableAt
    {n : Type*} [Fintype n] [DecidableEq n]
    (matrix : ℝ → Matrix n n ℝ) (time : ℝ)
    (hmatrix : ∀ row column,
      DifferentiableAt ℝ (fun current => matrix current row column) time) :
    DifferentiableAt ℝ (fun current => (matrix current).det) time := by
  simp only [Matrix.det_apply]
  apply DifferentiableAt.fun_sum
  intro permutation _
  apply DifferentiableAt.const_smul
  apply DifferentiableAt.fun_finsetProd
  intro index _
  exact hmatrix (permutation index) index

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem matrixAdjugateEntry_differentiableAt
    {n : Type*} [Fintype n] [DecidableEq n]
    (matrix : ℝ → Matrix n n ℝ) (time : ℝ)
    (hmatrix : ∀ row column,
      DifferentiableAt ℝ (fun current => matrix current row column) time)
    (row column : n) :
    DifferentiableAt ℝ (fun current => (matrix current).adjugate row column) time := by
  simp only [Matrix.adjugate_apply]
  apply matrixDet_differentiableAt
  intro currentRow currentColumn
  simp only [Matrix.updateRow_apply]
  by_cases hrow : currentRow = column
  · simp only [hrow, if_pos]
    exact differentiableAt_const _
  · simp only [hrow]
    exact hmatrix currentRow currentColumn

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem basisCramerCoordinate_eq_repr
    {n : Type*} [Fintype n] [DecidableEq n]
    (model target : Module.Basis n ℝ E) (vector : E) (index : n) :
    let matrix := model.toMatrix target
    matrix.det⁻¹ * ∑ column, matrix.adjugate index column *
      (model.repr vector) column =
    (target.repr vector) index := by
  classical
  dsimp only
  let matrix := model.toMatrix target
  have hunit : IsUnit matrix := by
    apply IsUnit.of_mul_eq_one (target.toMatrix model)
    dsimp only [matrix]
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hdet : matrix.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det matrix).mp hunit).ne_zero
  let coefficients : n → ℝ := fun row =>
    matrix.det⁻¹ * ∑ column, matrix.adjugate row column *
      (model.repr vector) column
  have hcoefficients : coefficients =
      matrix.det⁻¹ • Matrix.cramer matrix (model.repr vector) := by
    funext row
    simp only [coefficients, Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  have hsolve : matrix.mulVec coefficients = fun row => (model.repr vector) row := by
    rw [hcoefficients, Matrix.mulVec_smul, Matrix.mulVec_cramer]
    simp only [smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have htarget := target.toMatrix_mulVec_repr model vector
  apply congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hunit) ?_) index
  exact hsolve.trans htarget.symm

theorem zeroInitialJacobiMatrixCoordinates_differentiableAt
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (field : FieldAlong (I := I) curve)
    (index : Fin (Module.finrank ℝ E)) (time : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source time hcurve hposition) :
    DifferentiableAt ℝ
      (zeroInitialJacobiMatrixCoordinates
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition field index)
      time := by
  classical
  let matrix := zeroInitialJacobiCoordinateMatrix
    (I := I) (M := M) p cov htor hmet curve source hcurve hposition
  let vector := fieldAlongCoordinateVector (I := I) p curve field
  have hmatrix : DifferentiableAt ℝ matrix time :=
    zeroInitialJacobiCoordinateMatrix_differentiableAt
      (I := I) (M := M) p cov htor hmet curve source time hgeodesic hcurve
        hposition hsource
  have hunit : IsUnit (matrix time) :=
    zeroInitialJacobiCoordinateMatrix_isUnit
      (I := I) (M := M) p cov htor hmet curve source time hcurve hposition
        hbase hinjective
  have hmatrixEntries : ∀ row column,
      DifferentiableAt ℝ (fun current => matrix current row column) time := by
    intro row column
    have hexplicit : DifferentiableAt ℝ
        (fun current row column => matrix current row column) time := by
      exact hmatrix
    exact (differentiableAt_pi.mp
      (differentiableAt_pi.mp hexplicit row)) column
  have hdet : DifferentiableAt ℝ (fun current => (matrix current).det) time :=
    matrixDet_differentiableAt matrix time hmatrixEntries
  have hdetUnit : IsUnit (matrix time).det :=
    (Matrix.isUnit_iff_isUnit_det (matrix time)).mp hunit
  have hinverseDet : DifferentiableAt ℝ
      (fun current => (matrix current).det⁻¹) time :=
    hdet.inv hdetUnit.ne_zero
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      (hposition time).differentiableAt (by norm_num)⟩
  have hvector : DifferentiableAt ℝ vector time :=
    fieldAlongCoordinateVector_differentiableAt
      (I := I) p curve field time hcurve hsource hcurveDifferentiable hfield
  change DifferentiableAt ℝ (fun current =>
    (matrix current).det⁻¹ * ∑ column,
      (matrix current).adjugate index column * vector current column) time
  apply hinverseDet.mul
  apply DifferentiableAt.fun_sum
  intro column _
  exact (matrixAdjugateEntry_differentiableAt
    matrix time hmatrixEntries index column).mul
      ((differentiableAt_pi.mp hvector) column)

theorem zeroInitialJacobiMatrixCoordinates_eq_endpoint_repr
    (p : M) (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source time : ℝ) (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (field : FieldAlong (I := I) curve) (index : Fin (Module.finrank ℝ E))
    (hbase : curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hinjective : IsZeroInitialJacobiEndpointInjective
      (I := I) (M := M) cov htor hmet curve source time hcurve hposition) :
    zeroInitialJacobiMatrixCoordinates
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition field index time =
      (zeroInitialJacobiEndpointBasis
        (I := I) (M := M) cov htor hmet curve source time hcurve hposition
          hinjective).repr (field time) index := by
  classical
  let coordinateEquiv :=
    (trivializationAt E (TangentSpace I) p).linearEquivAt
      ℝ (curve time) hbase
  let endpointBasis := zeroInitialJacobiEndpointBasis
    (I := I) (M := M) cov htor hmet curve source time hcurve hposition hinjective
  let coordinateBasis := endpointBasis.map coordinateEquiv
  let coordinateVector := coordinateEquiv (field time)
  have hmatrix : zeroInitialJacobiCoordinateMatrix
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition time =
      (Module.finBasis ℝ E).toMatrix coordinateBasis :=
    zeroInitialJacobiCoordinateMatrix_eq_toMatrix
      (I := I) (M := M) p cov htor hmet curve source time hcurve hposition
        hbase hinjective
  have hfieldCoordinate :
      fieldAlongCoordinate (I := I) p curve field time = coordinateVector :=
    fieldAlongCoordinate_eq_linearEquivAt (I := I) p curve field time hbase
  have hvector : fieldAlongCoordinateVector (I := I) p curve field time =
      fun row => ((Module.finBasis ℝ E).repr coordinateVector) row := by
    funext row
    unfold fieldAlongCoordinateVector
    rw [hfieldCoordinate]
    rfl
  have hcramer := basisCramerCoordinate_eq_repr
    (Module.finBasis ℝ E) coordinateBasis coordinateVector index
  unfold zeroInitialJacobiMatrixCoordinates
  rw [hmatrix, hvector]
  change _ = (endpointBasis.repr (field time)) index
  have hcoordinateRepr : coordinateBasis.repr coordinateVector =
      endpointBasis.repr (field time) := by
    simp only [coordinateBasis, coordinateVector, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [hcoordinateRepr] at hcramer
  exact hcramer

set_option maxHeartbeats 1000000 in
theorem zeroInitialJacobiCoordinatesOn_tendsto_source
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (times : Set ℝ)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (htimes : times ∈ 𝓝[>] source)
    (index : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index)
      (𝓝[>] source)
      (𝓝 ((deriv (fieldAlongCoordinateVector
        (I := I) (curve source) curve field) source) index)) := by
  let p := curve source
  let matrix := zeroInitialJacobiCoordinateMatrix
    (I := I) (M := M) p cov htor hmet curve source hcurve hposition
  let vector := fieldAlongCoordinateVector (I := I) p curve field
  have hmatrixSource : matrix source = 0 :=
    zeroInitialJacobiCoordinateMatrix_source
      (I := I) (M := M) cov htor hmet curve source hcurve hposition
  have hvectorSource : vector source = 0 :=
    fieldAlongCoordinateVector_eq_zero
      (I := I) p curve field source
        (mem_baseSet_trivializationAt E (TangentSpace I) p) hfieldSource
  have hmatrixDifferentiable : DifferentiableAt ℝ matrix source :=
    zeroInitialJacobiCoordinateMatrix_differentiableAt
      (I := I) (M := M) p cov htor hmet curve source source hgeodesic hcurve
        hposition (mem_extChartAt_source p)
  have hmatrixDeriv : deriv matrix source = 1 := by
    simpa only [matrix, p] using deriv_zeroInitialJacobiCoordinateMatrix_source
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve source :=
    ⟨hcurve.continuousAt, p, mem_extChartAt_source p,
      (hposition source).differentiableAt (by norm_num)⟩
  have hvectorDifferentiable : DifferentiableAt ℝ vector source :=
    fieldAlongCoordinateVector_differentiableAt
      (I := I) p curve field source hcurve (mem_extChartAt_source p)
        hcurveDifferentiable hfield
  have hmatrixSlope : Filter.Tendsto (slope matrix source) (𝓝[>] source) (𝓝 1) := by
    apply tendsto_pi_nhds.2
    intro row
    apply tendsto_pi_nhds.2
    intro column
    have hrowDifferentiable := differentiableAt_pi.mp hmatrixDifferentiable row
    have hentryDifferentiable := differentiableAt_pi.mp hrowDifferentiable column
    have hmatrixDerivRows := deriv_pi
      (fun current => differentiableAt_pi.mp hmatrixDifferentiable current)
    have hrowDerivEntries := deriv_pi
      (fun current => differentiableAt_pi.mp hrowDifferentiable current)
    have hentryDeriv : deriv (fun time => matrix time row column) source =
        (1 : Matrix (Fin (Module.finrank ℝ E))
          (Fin (Module.finrank ℝ E)) ℝ) row column := by
      calc
        deriv (fun time => matrix time row column) source =
            deriv (fun time => matrix time row) source column :=
          (congrFun hrowDerivEntries column).symm
        _ = deriv matrix source row column :=
          congrArg (fun vector => vector column)
            (congrFun hmatrixDerivRows row).symm
        _ = (1 : Matrix (Fin (Module.finrank ℝ E))
            (Fin (Module.finrank ℝ E)) ℝ) row column := by
          rw [hmatrixDeriv]
    change Filter.Tendsto (slope (fun time => matrix time row column) source)
      (𝓝[>] source) (𝓝 ((1 : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ) row column))
    have hentryHasDeriv : HasDerivAt (fun time => matrix time row column)
        ((1 : Matrix (Fin (Module.finrank ℝ E))
          (Fin (Module.finrank ℝ E)) ℝ) row column) source := by
      rw [← hentryDeriv]
      exact hentryDifferentiable.hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope_left_right.mp hentryHasDeriv).2
  have hvectorSlope : Filter.Tendsto (slope vector source) (𝓝[>] source)
      (𝓝 (deriv vector source)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp
      hvectorDifferentiable.hasDerivAt).2
  have hinverseContinuous : ContinuousAt Inv.inv
      (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
    apply continuousAt_matrix_inv
    simpa only [Matrix.det_one, Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0))
  have hinverseSlope : Filter.Tendsto
      (fun time => (slope matrix source time)⁻¹) (𝓝[>] source) (𝓝 (1⁻¹)) :=
    hinverseContinuous.tendsto.comp hmatrixSlope
  have hmulContinuous : ContinuousAt
      (fun pair : Matrix (Fin (Module.finrank ℝ E))
          (Fin (Module.finrank ℝ E)) ℝ ×
          (Fin (Module.finrank ℝ E) → ℝ) => pair.1.mulVec pair.2)
      ((1 : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ)⁻¹, deriv vector source) :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt
  have hproduct : Filter.Tendsto
      (fun time => (slope matrix source time)⁻¹ |>.mulVec (slope vector source time))
      (𝓝[>] source) (𝓝 (deriv vector source)) := by
    have hcombined := hmulContinuous.tendsto.comp
      (Filter.Tendsto.prodMk_nhds hinverseSlope hvectorSlope)
    change Filter.Tendsto
      (fun time => (slope matrix source time)⁻¹ |>.mulVec (slope vector source time))
      (𝓝[>] source) (𝓝 (((1 : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ)⁻¹).mulVec (deriv vector source))) at hcombined
    simpa only [inv_one, Matrix.one_mulVec] using hcombined
  have hnearBase : ∀ᶠ time in 𝓝[>] source,
      curve time ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    Filter.Eventually.filter_mono inf_le_left (hcurve.continuousAt
      ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) p)))
  have hcoordinateEq : zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index =ᶠ[𝓝[>] source]
      fun time => ((slope matrix source time)⁻¹).mulVec
        (slope vector source time) index := by
    filter_upwards [htimes, hnearBase, self_mem_nhdsWithin] with time htime hbase hgt
    rw [zeroInitialJacobiCoordinatesOn, dif_pos htime]
    rw [← zeroInitialJacobiMatrixCoordinates_eq_endpoint_repr
      (I := I) (M := M) p cov htor hmet curve source time hcurve hposition
        field index hbase (hinjective time htime)]
    unfold zeroInitialJacobiMatrixCoordinates
    rw [cramerCoordinate_eq_inv_mulVec]
    have hunitMatrix := zeroInitialJacobiCoordinateMatrix_isUnit
      (I := I) (M := M) p cov htor hmet curve source time hcurve hposition
        hbase (hinjective time htime)
    have hunitDet := (Matrix.isUnit_iff_isUnit_det (matrix time)).mp hunitMatrix
    rw [inv_slope_mulVec_slope matrix vector source time
      (ne_of_gt hgt) hmatrixSource hvectorSource hunitDet]
  have hcomponent := (continuous_apply index).continuousAt.tendsto.comp hproduct
  exact hcomponent.congr' hcoordinateEq.symm

theorem zeroInitialJacobiCoordinatesOn_abs_isBoundedUnder_nhdsGT
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (times : Set ℝ)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (htimes : times ∈ 𝓝[>] source)
    (index : Fin (Module.finrank ℝ E)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => |zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index time|) := by
  exact (zeroInitialJacobiCoordinatesOn_tendsto_source
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      times hinjective field hfield hfieldSource htimes index).abs.isBoundedUnder_le

theorem zeroInitialJacobiCoordinatesOn_differentiableAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ) (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve) (index : Fin (Module.finrank ℝ E))
    (time : ℝ) (htimes : times ∈ 𝓝 time)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    DifferentiableAt ℝ
      (zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index) time := by
  let p := curve time
  let trivialization := trivializationAt E (TangentSpace I) p
  have hp : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have htime : time ∈ times := mem_of_mem_nhds htimes
  have hsource : curve time ∈ (extChartAt I p).source :=
    mem_extChartAt_source (curve time)
  have hlocalDifferentiable := zeroInitialJacobiMatrixCoordinates_differentiableAt
    (I := I) (M := M) p cov htor hmet curve source field index time hgeodesic
      hcurve hposition hfield hsource hp (hinjective time htime)
  have hnearBase : ∀ᶠ current in 𝓝 time, curve current ∈ trivialization.baseSet :=
    hcurve.continuousAt (trivialization.open_baseSet.mem_nhds hp)
  have heq : zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index =ᶠ[𝓝 time]
      zeroInitialJacobiMatrixCoordinates
        (I := I) (M := M) p cov htor hmet curve source hcurve hposition
          field index := by
    filter_upwards [htimes, hnearBase] with current hcurrent hcurrentBase
    rw [zeroInitialJacobiCoordinatesOn, dif_pos hcurrent]
    exact (zeroInitialJacobiMatrixCoordinates_eq_endpoint_repr
      (I := I) (M := M) p cov htor hmet curve source current hcurve hposition
        field index hcurrentBase (hinjective current hcurrent)).symm
  exact heq.differentiableAt_iff.mpr hlocalDifferentiable

noncomputable def chartLocalFlowVariationState
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial direction : E × E) : JacobiStateAlong (I := I) curve :=
  let lower := package.toChartLocalFlowPackage
  let coordinateState := fun time => variationJacobiCoordinateState
    (I := I) (M := M) p (lower.jointFlow (initial, time))
      (lower.initialVariationAt I M p initial time direction)
  {
    position := fun time => Submission.GeodesicODE.modelToTangent
      I p (curve time) (coordinateState time).1
    derivative := fun time => Submission.GeodesicODE.modelToTangent
      I p (curve time) (coordinateState time).2
  }

noncomputable def chartLocalFlowCurve
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (time : ℝ) : M :=
  (extChartAt I p).symm (package.jointFlow (initial, time)).1

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowCurve_coordinate_mem_target
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) (time : ℝ) :
    (package.jointFlow (initial, time)).1 ∈ (extChartAt I p).target := by
  rw [package.jointFlow_eq_selected]
  exact (package.selected_mem_chart initial hinitial _).1

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowCurve_continuous
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) :
    Continuous (chartLocalFlowCurve (I := I) (M := M) p package initial) := by
  have hposition : Continuous (fun time : ℝ =>
      (package.jointFlow (initial, time)).1) := by
    simpa only [package.jointFlow_eq_selected, Function.comp_apply] using
      ((package.variation.selected initial).continuous.comp continuous_projIcc).fst
  have htarget : ∀ time : ℝ,
      (package.jointFlow (initial, time)).1 ∈ (extChartAt I p).target :=
    chartLocalFlowCurve_coordinate_mem_target
      (I := I) (M := M) p package initial hinitial
  change Continuous (fun time =>
    (extChartAt I p).symm (package.jointFlow (initial, time)).1)
  exact (continuousOn_extChartAt_symm p).comp_continuous
    hposition htarget

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowCurve_mem_source
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) (time : ℝ) :
    chartLocalFlowCurve (I := I) (M := M) p package initial time ∈
      (extChartAt I p).source :=
  (extChartAt I p).map_target
    (chartLocalFlowCurve_coordinate_mem_target
      (I := I) (M := M) p package initial hinitial time)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowCurve_coordinate
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) (time : ℝ) :
    curveCoordinate (I := I) p
        (chartLocalFlowCurve (I := I) (M := M) p package initial) time =
      (package.jointFlow (initial, time)).1 := by
  exact (extChartAt I p).right_inv
    (chartLocalFlowCurve_coordinate_mem_target
      (I := I) (M := M) p package initial hinitial time)

theorem isJacobiFieldOn_of_state_data_open
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (state : JacobiStateAlong (I := I) curve) (times : Set ℝ)
    (htimes : IsOpen times) (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hdata : ∀ time ∈ times,
      IsJacobiStateDataAt (I := I) (M := M) cov htor curve state time) :
    IsJacobiFieldOn (I := I) (M := M) cov htor curve state.position times := by
  apply (isJacobiFieldOn_iff_isJacobiStateOn
    (I := I) (M := M) cov htor curve state.position times).mpr
  refine ⟨hgeodesic, fun time htime => ?_⟩
  have hderivative : (jacobiState curve state.position).derivative =ᶠ[𝓝 time]
      state.derivative := by
    filter_upwards [htimes.mem_nhds htime] with nearby hnearby
    exact (hdata nearby hnearby).2.2.1
  apply isJacobiStateDataAt_congr_of_eventuallyEq
    (I := I) (M := M) cov htor curve state
      (jacobiState curve state.position) time
  · exact Filter.Eventually.of_forall fun _ => rfl
  · exact hderivative.symm
  · exact hdata time htime

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem chartLocalFlowVariationState_data_on
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1) :
    ∀ time ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
      IsJacobiStateDataAt (I := I) (M := M) cov htor curve
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction) time := by
  let lower := package.toChartLocalFlowPackage
  let times := Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)
  let coordinateState : ℝ → E × E := fun current =>
    variationJacobiCoordinateState (I := I) (M := M) p
      (lower.jointFlow (initial, current))
      (lower.initialVariationAt I M p initial current direction)
  let state := chartLocalFlowVariationState
    (I := I) (M := M) p curve package initial direction
  intro time htime
  change IsJacobiStateDataAt (I := I) (M := M) cov htor curve state time
  have htimes : times ∈ 𝓝 time := isOpen_Ioo.mem_nhds htime
  have hsourceAt : curve time ∈ (extChartAt I p).source := hsource time htime
  have hcoordinateODE : HasDerivAt coordinateState
      (jacobiCoordinateStateDerivative (I := I) (M := M) p
        (lower.jointFlow (initial, time)).1
        (lower.jointFlow (initial, time)).2 (coordinateState time)) time := by
    exact chartLocalFlow_variationJacobiCoordinateState_hasDerivAt
      (I := I) (M := M) p lower initial hinitial direction htime
  have hjointAt : ContDiffAt ℝ 2 package.jointFlow (initial, time) :=
    ((package.jointFlow_contDiffOn_two I M p) (initial, time) ⟨hinitial, htime⟩).contDiffAt
      ((lower.stateDomain_open.prod isOpen_Ioo).mem_nhds ⟨hinitial, htime⟩)
  have horbitContDiff : ContDiffAt ℝ 2
      (fun current => lower.jointFlow (initial, current)) time := by
    have hcomp := hjointAt.comp time (contDiffAt_const.prodMk contDiffAt_id)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hpositionGerm : curveCoordinate (I := I) p curve =ᶠ[𝓝 time]
      (fun current => (lower.jointFlow (initial, current)).1) := by
    filter_upwards [htimes] with current hcurrent
    exact hcoordinate current hcurrent
  have hpositionAt : ContDiffAt ℝ 2
      (curveCoordinate (I := I) p curve) time :=
    horbitContDiff.fst.congr_of_eventuallyEq hpositionGerm
  have horbitDerivative := lower.jointFlow_time_hasDerivAt
    I M p initial hinitial (⟨time, htime⟩ : times)
  have horbitPositionDerivative : HasDerivAt
      (fun current => (lower.jointFlow (initial, current)).1)
      (lower.jointFlow (initial, time)).2 time := by
    have hcomp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
      time horbitDerivative
    have hderivative : HasDerivAt
        (Prod.fst ∘ fun current => lower.jointFlow (initial, current))
        (lower.jointFlow (initial, time)).2 time := by
      simpa [Submission.GeodesicODE.coordinateField] using hcomp
    exact hderivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hvelocity : deriv (curveCoordinate (I := I) p curve) time =
      (lower.jointFlow (initial, time)).2 := by
    rw [hpositionGerm.deriv_eq]
    exact horbitPositionDerivative.deriv
  have hcoordinatePositionGerm :
      fieldAlongCoordinate (I := I) p curve state.position =ᶠ[𝓝 time]
        (fun current => (coordinateState current).1) := by
    filter_upwards [htimes] with current hcurrent
    change fieldAlongCoordinate (I := I) p curve
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position current = _
    exact coordinate_modelToTangent (I := I) p (curve current)
      (by simpa [extChartAt_source] using hsource current hcurrent)
      (coordinateState current).1
  have hcoordinateDerivativeGerm :
      fieldAlongCoordinate (I := I) p curve state.derivative =ᶠ[𝓝 time]
        (fun current => (coordinateState current).2) := by
    filter_upwards [htimes] with current hcurrent
    change fieldAlongCoordinate (I := I) p curve
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).derivative current = _
    exact coordinate_modelToTangent (I := I) p (curve current)
      (by simpa [extChartAt_source] using hsource current hcurrent)
      (coordinateState current).2
  have hpositionDifferentiable : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve state.position) time :=
    hcoordinatePositionGerm.differentiableAt_iff.mpr
      hcoordinateODE.differentiableAt.fst
  have hderivativeDifferentiable : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve state.derivative) time :=
    hcoordinateDerivativeGerm.differentiableAt_iff.mpr
      hcoordinateODE.differentiableAt.snd
  refine ⟨⟨p, hsourceAt, hpositionDifferentiable⟩,
    ⟨p, hsourceAt, hderivativeDifferentiable⟩, ?_⟩
  apply (isJacobiStateEquationAt_iff_coordinate
    (I := I) (M := M) cov htor hmet p curve state time hcurve hsourceAt
      (hpositionAt.differentiableAt (by norm_num))
      hpositionDifferentiable hderivativeDifferentiable).mpr
  unfold IsJacobiCoordinateStateAt
  let intrinsicCoordinateState : ℝ → E × E := fun current =>
    (fieldAlongCoordinate (I := I) p curve state.position current,
      fieldAlongCoordinate (I := I) p curve state.derivative current)
  have hstateGerm : intrinsicCoordinateState =ᶠ[𝓝 time] coordinateState := by
    filter_upwards [hcoordinatePositionGerm, hcoordinateDerivativeGerm]
      with current hfirst hsecond
    exact Prod.ext hfirst hsecond
  change deriv intrinsicCoordinateState time =
    jacobiCoordinateStateDerivative (I := I) (M := M) p
      (curveCoordinate (I := I) p curve time)
      (deriv (curveCoordinate (I := I) p curve) time)
      (intrinsicCoordinateState time)
  rw [hstateGerm.deriv_eq, hstateGerm.self_of_nhds,
    hpositionGerm.self_of_nhds, hvelocity]
  exact hcoordinateODE.deriv

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowVariationState_coordinate
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial direction : E × E) (time : ℝ)
    (hsource : curve time ∈ (extChartAt I p).source) :
    fieldAlongCoordinate (I := I) p curve
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position time =
      (package.toChartLocalFlowPackage.initialVariationAt
        I M p initial time direction).1 := by
  change fieldAlongCoordinate (I := I) p curve
      (fun current => Submission.GeodesicODE.modelToTangent I p (curve current)
        (variationJacobiCoordinateState (I := I) (M := M) p
          (package.toChartLocalFlowPackage.jointFlow (initial, current))
          (package.toChartLocalFlowPackage.initialVariationAt
            I M p initial current direction)).1) time = _
  unfold fieldAlongCoordinate
  rw [coordinate_modelToTangent (I := I) p (curve time)
    (by simpa [extChartAt_source] using hsource)]
  rfl

theorem chartLocalFlowVariation_isJacobiFieldOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1) :
    IsJacobiFieldOn (I := I) (M := M) cov htor curve
      (chartLocalFlowVariationState
        (I := I) (M := M) p curve package initial direction).position
      (Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) := by
  apply isJacobiFieldOn_of_state_data_open
    (I := I) (M := M) cov htor curve
      (chartLocalFlowVariationState
        (I := I) (M := M) p curve package initial direction)
      (Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε))
      isOpen_Ioo hgeodesic
  exact chartLocalFlowVariationState_data_on
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      hcurve hsource hcoordinate

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem coordinateEnergy_fderiv_covariantVariation
    (p : M) (state variation : E × E)
    (hstate : state.1 ∈ (extChartAt I p).target) :
    fderiv ℝ (Submission.NormalNeighborhood.coordinateEnergy I M p) state variation =
      2 * Submission.GeodesicODE.coordMetric I M p state.1 state.2
        (variationJacobiCoordinateState (I := I) (M := M) p state variation).2 := by
  rw [Submission.NormalNeighborhood.coordinateEnergy_fderiv_apply
    I M p state variation hstate]
  rw [coordMetric_christoffel_metric
    (I := I) (M := M) p state.1 hstate variation.1 state.2 state.2]
  rw [Submission.NormalNeighborhood.christoffel_symm
    I M p state.1 hstate variation.1 state.2]
  rw [Submission.GeodesicODE.coordMetric_symm I M p hstate variation.2 state.2]
  rw [Submission.GeodesicODE.coordMetric_symm I M p hstate
    (Submission.GeodesicODE.christoffel I M p state.1 state.2 variation.1) state.2]
  simp only [variationJacobiCoordinateState, map_add]
  ring

noncomputable def chartLocalFlowEnergyDensity
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter time : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * Submission.NormalNeighborhood.coordinateEnergy I M p
    (package.jointFlow (initial + parameter • direction, time))

noncomputable def chartLocalFlowEnergy
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (first last parameter : ℝ) : ℝ :=
  ∫ time in first..last,
    chartLocalFlowEnergyDensity
      (I := I) (M := M) p package initial direction parameter time

noncomputable def chartLocalFlowEnergyParameterDerivative
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter time : ℝ) : ℝ :=
  let orbit := package.jointFlow (initial + parameter • direction, time)
  let variation := package.initialVariationAt I M p
    (initial + parameter • direction) time direction
  Submission.GeodesicODE.coordMetric I M p orbit.1 orbit.2
    (variationJacobiCoordinateState (I := I) (M := M) p orbit variation).2

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_hasDerivAt
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter time : ℝ)
    (hstate : initial + parameter • direction ∈ package.stateDomain)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    HasDerivAt
      (fun current => chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction current time)
      (chartLocalFlowEnergyParameterDerivative
        (I := I) (M := M) p package initial direction parameter time) parameter := by
  let varied := initial + parameter • direction
  have haffine : HasDerivAt
      (fun current : ℝ => initial + current • direction) direction parameter := by
    simpa using ((hasDerivAt_id parameter).smul_const direction).const_add initial
  have hflowAt : HasFDerivAt
      (fun nearby => package.jointFlow (nearby, time))
      (package.initialVariationAt I M p varied time) varied := by
    simpa only [varied] using package.jointFlow_initial_hasFDerivAt
      I M p varied hstate (⟨time, htime⟩ : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε))
  have hstatePath := hflowAt.comp_hasDerivAt parameter haffine
  have horbitMem : (package.jointFlow (varied, time)).1 ∈
      (extChartAt I p).target := by
    rw [package.jointFlow_eq_selected]
    exact (package.selected_mem_chart varied hstate _).1
  have henergyAt : HasFDerivAt
      (Submission.NormalNeighborhood.coordinateEnergy I M p)
      (fderiv ℝ (Submission.NormalNeighborhood.coordinateEnergy I M p)
        (package.jointFlow (varied, time)))
      (((fun nearby => package.jointFlow (nearby, time)) ∘
        (fun current : ℝ => initial + current • direction)) parameter) := by
    simpa only [Function.comp_apply, varied] using
      Submission.NormalNeighborhood.coordinateEnergy_hasFDerivAt p horbitMem
  have henergyPath := henergyAt.comp_hasDerivAt parameter hstatePath
  have hscaled := henergyPath.const_mul (2 : ℝ)⁻¹
  apply hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv
  rw [coordinateEnergy_fderiv_covariantVariation
    (I := I) (M := M) p (package.jointFlow (varied, time))
      (package.initialVariationAt I M p varied time direction) horbitMem]
  change (2 : ℝ)⁻¹ * (2 * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  rfl

set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyParameterDerivative_continuousOn
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial direction : E × E) (parameters times : Set ℝ)
    (hparameters : ∀ parameter ∈ parameters,
      initial + parameter • direction ∈ package.stateDomain)
    (htimes : times ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ContinuousOn
      (fun input : ℝ × ℝ => chartLocalFlowEnergyParameterDerivative
        (I := I) (M := M) p package.toChartLocalFlowPackage initial direction
          input.1 input.2)
      (parameters ×ˢ times) := by
  let lower := package.toChartLocalFlowPackage
  let stateTime : ℝ × ℝ → (E × E) × ℝ := fun input =>
    (initial + input.1 • direction, input.2)
  intro input hinputMem
  have hstateTimeMem : stateTime input ∈ lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) :=
    ⟨hparameters input.1 hinputMem.1, htimes hinputMem.2⟩
  have hstateTime : ContDiffAt ℝ 1 stateTime input := by
    exact (contDiffAt_const.add (contDiffAt_fst.smul_const direction)).prodMk
      contDiffAt_snd
  have hdomain : lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) ∈
        𝓝 (stateTime input) :=
    (lower.stateDomain_open.prod isOpen_Ioo).mem_nhds hstateTimeMem
  have horbitAt : ContDiffAt ℝ 1 lower.jointFlow (stateTime input) :=
    (((package.jointFlow_contDiffOn_two I M p) (stateTime input) hstateTimeMem).contDiffAt
      hdomain).of_le (by norm_num)
  have horbit : ContDiffAt ℝ 1
      (fun current => lower.jointFlow (stateTime current)) input :=
    horbitAt.comp input hstateTime
  have hvariationOperatorAt : ContDiffAt ℝ 1
      (fun current => lower.initialVariationAt I M p current.1 current.2)
      (stateTime input) :=
    ((package.initialVariationAt_contDiffOn_one I M p
      (stateTime input) hstateTimeMem).contDiffAt hdomain)
  have hvariationOperator : ContDiffAt ℝ 1
      (fun current => lower.initialVariationAt I M p
        (stateTime current).1 (stateTime current).2) input :=
    hvariationOperatorAt.comp input hstateTime
  have hvariation : ContDiffAt ℝ 1
      (fun current => lower.initialVariationAt I M p
        (stateTime current).1 (stateTime current).2 direction) input :=
    hvariationOperator.clm_apply contDiffAt_const
  have horbitDifferentiable : DifferentiableAt ℝ
      (fun current => lower.jointFlow (stateTime current)) input :=
    horbit.differentiableAt (by norm_num)
  have hvariationDifferentiable : DifferentiableAt ℝ
      (fun current => lower.initialVariationAt I M p
        (stateTime current).1 (stateTime current).2 direction) input :=
    hvariation.differentiableAt (by norm_num)
  have horbitMem : (lower.jointFlow (stateTime input)).1 ∈
      (extChartAt I p).target := by
    rw [lower.jointFlow_eq_selected]
    exact (lower.selected_mem_chart (stateTime input).1 hstateTimeMem.1 _).1
  have hchristoffel : ContDiffAt ℝ 1
      (Submission.GeodesicODE.christoffel I M p)
      (lower.jointFlow (stateTime input)).1 :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      (lower.jointFlow (stateTime input)).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).of_le (by norm_num)
  have hchristoffelDifferentiable : DifferentiableAt ℝ
      (Submission.GeodesicODE.christoffel I M p)
      (lower.jointFlow (stateTime input)).1 :=
    hchristoffel.differentiableAt (by norm_num)
  have hchristoffelAlong : DifferentiableAt ℝ
      (fun current => Submission.GeodesicODE.christoffel I M p
        (lower.jointFlow (stateTime current)).1) input := by
    have hcomp := HasFDerivAt.comp
      (𝕜 := ℝ) (E := ℝ × ℝ) (F := E) (G := E →L[ℝ] E →L[ℝ] E)
      (f := fun current => (lower.jointFlow (stateTime current)).1)
      (f' := fderiv ℝ (fun current => (lower.jointFlow (stateTime current)).1) input)
      (g := Submission.GeodesicODE.christoffel I M p)
      (g' := fderiv ℝ (Submission.GeodesicODE.christoffel I M p)
        (lower.jointFlow (stateTime input)).1)
      input hchristoffelDifferentiable.hasFDerivAt
        horbitDifferentiable.fst.hasFDerivAt
    exact hcomp.differentiableAt
  have hcovariantVariation : DifferentiableAt ℝ
      (fun current =>
        (lower.initialVariationAt I M p
          (stateTime current).1 (stateTime current).2 direction).2 +
        Submission.GeodesicODE.christoffel I M p
          (lower.jointFlow (stateTime current)).1
          (lower.jointFlow (stateTime current)).2
          (lower.initialVariationAt I M p
            (stateTime current).1 (stateTime current).2 direction).1) input :=
    hvariationDifferentiable.snd.add
      ((hchristoffelAlong.clm_apply horbitDifferentiable.snd).clm_apply
        hvariationDifferentiable.fst)
  have hmetric : ContDiffAt ℝ 1
      (Submission.GeodesicODE.coordMetric I M p)
      (lower.jointFlow (stateTime input)).1 :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (lower.jointFlow (stateTime input)).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).of_le (by norm_num)
  have hmetricDifferentiable : DifferentiableAt ℝ
      (Submission.GeodesicODE.coordMetric I M p)
      (lower.jointFlow (stateTime input)).1 :=
    hmetric.differentiableAt (by norm_num)
  have hmetricAlong : DifferentiableAt ℝ
      (fun current => Submission.GeodesicODE.coordMetric I M p
        (lower.jointFlow (stateTime current)).1) input := by
    have hcomp := HasFDerivAt.comp
      (𝕜 := ℝ) (E := ℝ × ℝ) (F := E) (G := E →L[ℝ] E →L[ℝ] ℝ)
      (f := fun current => (lower.jointFlow (stateTime current)).1)
      (f' := fderiv ℝ (fun current => (lower.jointFlow (stateTime current)).1) input)
      (g := Submission.GeodesicODE.coordMetric I M p)
      (g' := fderiv ℝ (Submission.GeodesicODE.coordMetric I M p)
        (lower.jointFlow (stateTime input)).1)
      input hmetricDifferentiable.hasFDerivAt
        horbitDifferentiable.fst.hasFDerivAt
    exact hcomp.differentiableAt
  have hterm : DifferentiableAt ℝ
      (fun current => Submission.GeodesicODE.coordMetric I M p
        (lower.jointFlow (stateTime current)).1
        (lower.jointFlow (stateTime current)).2
        ((lower.initialVariationAt I M p
          (stateTime current).1 (stateTime current).2 direction).2 +
        Submission.GeodesicODE.christoffel I M p
          (lower.jointFlow (stateTime current)).1
          (lower.jointFlow (stateTime current)).2
          (lower.initialVariationAt I M p
            (stateTime current).1 (stateTime current).2 direction).1)) input :=
    (hmetricAlong.clm_apply horbitDifferentiable.snd).clm_apply hcovariantVariation
  simpa only [chartLocalFlowEnergyParameterDerivative,
    variationJacobiCoordinateState, lower, stateTime] using
      hterm.continuousAt.continuousWithinAt

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_uniformlyDominated
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ}
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ∃ (neighborhood : Set ℝ) (bound : ℝ),
      neighborhood ∈ 𝓝 (0 : ℝ) ∧
      (∀ᵐ time ∂volume, time ∈ uIoc first last →
        LipschitzOnWith (Real.nnabs bound)
          (fun parameter => chartLocalFlowEnergyDensity
            (I := I) (M := M) p package.toChartLocalFlowPackage initial direction
              parameter time) neighborhood) ∧
      IntervalIntegrable (fun _ => bound) volume first last := by
  let lower := package.toChartLocalFlowPackage
  let parameterDomain : Set ℝ :=
    { parameter | initial + parameter • direction ∈ lower.stateDomain }
  have hparameterOpen : IsOpen parameterDomain := by
    have hcontinuous : Continuous
        (fun parameter : ℝ => initial + parameter • direction) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact lower.stateDomain_open.preimage hcontinuous
  have hzero : (0 : ℝ) ∈ parameterDomain := by
    simpa only [parameterDomain, Set.mem_setOf_eq, zero_smul, add_zero] using hinitial
  have hparameterNhds : parameterDomain ∈ 𝓝 (0 : ℝ) :=
    hparameterOpen.mem_nhds hzero
  obtain ⟨left, right, _, hneighborhood, hparameterSubset⟩ :=
    exists_Icc_mem_subset_of_mem_nhds hparameterNhds
  let neighborhood : Set ℝ := Icc left right
  have hparameterState : ∀ parameter ∈ neighborhood,
      initial + parameter • direction ∈ lower.stateDomain := by
    intro parameter hparameter
    exact hparameterSubset hparameter
  have hderivativeContinuous :=
    chartLocalFlowEnergyParameterDerivative_continuousOn
      (I := I) (M := M) p package initial direction neighborhood (uIcc first last)
        hparameterState htimeWindow
  have hrectangleCompact : IsCompact (neighborhood ×ˢ uIcc first last) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨rawBound, hrawBound⟩ :=
    hrectangleCompact.exists_bound_of_continuousOn hderivativeContinuous
  let bound : ℝ := max rawBound 0
  have hboundNonnegative : 0 ≤ bound := le_max_right rawBound 0
  have hderivativeBound (parameter : ℝ) (hparameter : parameter ∈ neighborhood)
      (time : ℝ) (htime : time ∈ uIcc first last) :
      ‖chartLocalFlowEnergyParameterDerivative
        (I := I) (M := M) p lower initial direction parameter time‖ ≤ bound :=
    (hrawBound (parameter, time) ⟨hparameter, htime⟩).trans
      (le_max_left rawBound 0)
  refine ⟨neighborhood, bound, hneighborhood, ?_, intervalIntegrable_const⟩
  filter_upwards [] with time htime
  have htimeIcc : time ∈ uIcc first last := uIoc_subset_uIcc htime
  refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun parameter => chartLocalFlowEnergyParameterDerivative
      (I := I) (M := M) p lower initial direction parameter time)
    (convex_Icc left right) ?_ ?_
  · intro parameter hparameter
    exact (chartLocalFlowEnergyDensity_hasDerivAt
      (I := I) (M := M) p lower initial direction parameter time
        (hparameterState parameter hparameter) (htimeWindow htimeIcc)).hasDerivWithinAt
  · intro parameter hparameter
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs,
      abs_of_nonneg hboundNonnegative]
    exact hderivativeBound parameter hparameter time htimeIcc

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_hasDerivAt_zero
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :
    HasDerivAt
      (fun parameter => chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction parameter time)
      (Submission.GeodesicODE.coordMetric I M p
        (package.jointFlow (initial, time)).1
        (package.jointFlow (initial, time)).2
        (variationJacobiCoordinateState (I := I) (M := M) p
          (package.jointFlow (initial, time))
          (package.initialVariationAt I M p initial time direction)).2) 0 := by
  have haffine : HasDerivAt
      (fun parameter : ℝ => initial + parameter • direction) direction 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add initial
  have hflowAt : HasFDerivAt
      (fun nearby => package.jointFlow (nearby, time))
      (package.initialVariationAt I M p initial time)
      (initial + (0 : ℝ) • direction) := by
    simpa using package.jointFlow_initial_hasFDerivAt I M p initial hinitial time
  have hstatePath := hflowAt.comp_hasDerivAt 0 haffine
  have horbitMem : (package.jointFlow (initial, time)).1 ∈
      (extChartAt I p).target := by
    rw [package.jointFlow_eq_selected]
    exact (package.selected_mem_chart initial hinitial _).1
  have henergyAt : HasFDerivAt
      (Submission.NormalNeighborhood.coordinateEnergy I M p)
      (fderiv ℝ (Submission.NormalNeighborhood.coordinateEnergy I M p)
        (package.jointFlow (initial, time)))
      (((fun nearby => package.jointFlow (nearby, time)) ∘
        (fun parameter : ℝ => initial + parameter • direction)) 0) := by
    simpa using Submission.NormalNeighborhood.coordinateEnergy_hasFDerivAt p horbitMem
  have henergyPath := henergyAt.comp_hasDerivAt 0 hstatePath
  have hscaled := henergyPath.const_mul (2 : ℝ)⁻¹
  apply hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv
  rw [coordinateEnergy_fderiv_covariantVariation
    (I := I) (M := M) p (package.jointFlow (initial, time))
      (package.initialVariationAt I M p initial time direction) horbitMem]
  ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_contDiffAt_time
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter time : ℝ)
    (hstate : initial + parameter • direction ∈ package.stateDomain)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ContDiffAt ℝ 1
      (chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction parameter) time := by
  let varied := initial + parameter • direction
  have hjointAt : ContDiffAt ℝ 1 package.jointFlow (varied, time) :=
    ((package.jointFlow_contDiffOn (varied, time) ⟨hstate, htime⟩).contDiffAt
      ((package.stateDomain_open.prod isOpen_Ioo).mem_nhds ⟨hstate, htime⟩)).of_le
        (by norm_num)
  have horbit : ContDiffAt ℝ 1 (fun current => package.jointFlow (varied, current)) time := by
    have hcomp := hjointAt.comp time (contDiffAt_const.prodMk contDiffAt_id)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have horbitMem : (package.jointFlow (varied, time)).1 ∈
      (extChartAt I p).target := by
    rw [package.jointFlow_eq_selected]
    exact (package.selected_mem_chart varied hstate _).1
  have henergy :=
    (Submission.NormalNeighborhood.coordinateEnergy_contDiffAt p horbitMem).comp time horbit
  exact (contDiffAt_const.mul henergy).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_continuousOn_time
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter : ℝ) {first last : ℝ}
    (hstate : initial + parameter • direction ∈ package.stateDomain)
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ContinuousOn
      (chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction parameter)
      (uIcc first last) := by
  intro time htime
  exact (chartLocalFlowEnergyDensity_contDiffAt_time
    (I := I) (M := M) p package initial direction parameter time hstate
      (htimeWindow htime)).continuousAt.continuousWithinAt

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_intervalIntegrable
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter : ℝ) {first last : ℝ}
    (hstate : initial + parameter • direction ∈ package.stateDomain)
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    IntervalIntegrable
      (chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction parameter)
      volume first last :=
  (chartLocalFlowEnergyDensity_continuousOn_time
    (I := I) (M := M) p package initial direction parameter hstate
      htimeWindow).intervalIntegrable

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_aestronglyMeasurable
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (parameter : ℝ) {first last : ℝ}
    (hstate : initial + parameter • direction ∈ package.stateDomain)
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    AEStronglyMeasurable
      (chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction parameter)
      (volume.restrict (uIoc first last)) :=
  ((chartLocalFlowEnergyDensity_continuousOn_time
    (I := I) (M := M) p package initial direction parameter hstate htimeWindow).mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc

noncomputable def chartLocalFlowParameterDomain
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) : Set ℝ :=
  { parameter | initial + parameter • direction ∈ package.stateDomain }

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem isOpen_chartLocalFlowParameterDomain
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) :
    IsOpen (chartLocalFlowParameterDomain
      (I := I) (M := M) p package initial direction) := by
  have hcontinuous : Continuous
      (fun parameter : ℝ => initial + parameter • direction) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact package.stateDomain_open.preimage hcontinuous

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem zero_mem_chartLocalFlowParameterDomain
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) :
    (0 : ℝ) ∈ chartLocalFlowParameterDomain
      (I := I) (M := M) p package initial direction := by
  simpa [chartLocalFlowParameterDomain] using hinitial

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowParameterDomain_mem_nhds
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) :
    chartLocalFlowParameterDomain (I := I) (M := M) p package initial direction ∈
      𝓝 (0 : ℝ) :=
  (isOpen_chartLocalFlowParameterDomain
    (I := I) (M := M) p package initial direction).mem_nhds
      (zero_mem_chartLocalFlowParameterDomain
        (I := I) (M := M) p package initial hinitial direction)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_eventually_aestronglyMeasurable
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ}
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ∀ᶠ parameter in 𝓝 (0 : ℝ),
      AEStronglyMeasurable
        (chartLocalFlowEnergyDensity
          (I := I) (M := M) p package initial direction parameter)
        (volume.restrict (uIoc first last)) := by
  filter_upwards [chartLocalFlowParameterDomain_mem_nhds
    (I := I) (M := M) p package initial hinitial direction] with parameter hparameter
  exact chartLocalFlowEnergyDensity_aestronglyMeasurable
    (I := I) (M := M) p package initial direction parameter hparameter htimeWindow

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergyDensity_zero_intervalIntegrable
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ}
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    IntervalIntegrable
      (chartLocalFlowEnergyDensity
        (I := I) (M := M) p package initial direction 0)
      volume first last :=
  chartLocalFlowEnergyDensity_intervalIntegrable
    (I := I) (M := M) p package initial direction 0
      (zero_mem_chartLocalFlowParameterDomain
        (I := I) (M := M) p package initial hinitial direction)
      htimeWindow

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless] in
theorem inner_modelToTangent_eq_coordMetric_inChart
    (p x : M) (hx : x ∈ (extChartAt I p).source) (first second : E) :
    inner ℝ (Submission.GeodesicODE.modelToTangent I p x first)
        (Submission.GeodesicODE.modelToTangent I p x second) =
      Submission.GeodesicODE.coordMetric I M p (extChartAt I p x) first second := by
  rw [Submission.GeodesicODE.coordMetric_apply I M p ((extChartAt I p).map_source hx),
    (extChartAt I p).left_inv hx,
    ← Submission.GeodesicODE.inner_eq_metricCoefficients]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_curveVelocity_eq_modelToTangent
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve current ∈ (extChartAt I p).source)
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    curveVelocity (I := I) curve time =
      Submission.GeodesicODE.modelToTangent I p (curve time)
        (package.jointFlow (initial, time)).2 := by
  have htimes : Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) ∈ 𝓝 time := isOpen_Ioo.mem_nhds htime
  have hpositionGerm : curveCoordinate (I := I) p curve =ᶠ[𝓝 time]
      (fun current => (package.jointFlow (initial, current)).1) := by
    filter_upwards [htimes] with current hcurrent
    exact hcoordinate current hcurrent
  have horbitDerivative := package.jointFlow_time_hasDerivAt
    I M p initial hinitial
      (⟨time, htime⟩ : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε))
  have horbitPositionDerivative : HasDerivAt
      (fun current => (package.jointFlow (initial, current)).1)
      (package.jointFlow (initial, time)).2 time := by
    have hcomp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
      time horbitDerivative
    have hderivative : HasDerivAt
        (Prod.fst ∘ fun current => package.jointFlow (initial, current))
        (package.jointFlow (initial, time)).2 time := by
      simpa [Submission.GeodesicODE.coordinateField] using hcomp
    exact hderivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) p curve) time :=
    hpositionGerm.differentiableAt_iff.mpr horbitPositionDerivative.differentiableAt
  rw [curveVelocity_eq_modelToTangent
    (I := I) p curve time hcurve (hsource time htime) hposition,
    hpositionGerm.deriv_eq, horbitPositionDerivative.deriv]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_curveCoordinate_contDiffAt
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time := by
  let lower := package.toChartLocalFlowPackage
  have htimes : Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) ∈ 𝓝 time := isOpen_Ioo.mem_nhds htime
  have hpositionGerm : curveCoordinate (I := I) p curve =ᶠ[𝓝 time]
      (fun current => (lower.jointFlow (initial, current)).1) := by
    filter_upwards [htimes] with current hcurrent
    exact hcoordinate current hcurrent
  have hjointAt : ContDiffAt ℝ 2 package.jointFlow (initial, time) :=
    ((package.jointFlow_contDiffOn_two I M p) (initial, time) ⟨hinitial, htime⟩).contDiffAt
      ((lower.stateDomain_open.prod isOpen_Ioo).mem_nhds ⟨hinitial, htime⟩)
  have horbit : ContDiffAt ℝ 2
      (fun current => lower.jointFlow (initial, current)) time := by
    exact hjointAt.comp time (contDiffAt_const.prodMk contDiffAt_id)
  exact horbit.fst.congr_of_eventuallyEq hpositionGerm

omit [CompleteSpace E] in
lemma geodesic_curveCoordinate_contDiffAt_two
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    ContDiffAt ℝ 2
      (curveCoordinate (I := I)
        (geodesic (I := I) (M := M) p velocity time)
        (geodesic (I := I) (M := M) p velocity)) time := by
  let initialState : TangentBundle I M := ⟨p, velocity⟩
  let current := globalGeodesicOrbit (I := I) (M := M) initialState time
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current time
  let initial := extChartAt I.tangent current current
  have hcenter : time ∈ Ioo
      (time - package.coordinatePackage.variation.ε)
      (time + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    package.state₀_mem.2
  have hcoordinate : ∀ currentTime ∈ Ioo
      (time - package.coordinatePackage.variation.ε)
      (time + package.coordinatePackage.variation.ε),
      curveCoordinate (I := I) current.1
          (geodesic (I := I) (M := M) p velocity) currentTime =
        (package.coordinatePackage.jointFlow (initial, currentTime)).1 := by
    intro currentTime hcurrentTime
    have hstate := package.globalGeodesicOrbit_eq_anchored_flow
      (I := I) (M := M) package.state₀_mem hcurrentTime
    have hchart := package.extChartAt_flow package.state₀_mem (time := currentTime)
    rw [← hstate] at hchart
    exact congrArg Prod.fst hchart
  exact chartLocalFlow_curveCoordinate_contDiffAt
    (I := I) (M := M) current.1
      (geodesic (I := I) (M := M) p velocity)
      package.coordinatePackage initial hinitial time hcenter hcoordinate

omit [CompleteSpace E] in
lemma geodesicVelocityVariation_eq_local
    (p : M) (velocity initialDerivative : TangentSpace I p) (anchor : ℝ) :
    let initialState : TangentBundle I M := ⟨p, velocity⟩
    let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
    let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
    let anchorState : TangentSpace I p → TangentBundle I M := fun tangent =>
      globalGeodesicOrbit (I := I) (M := M) ⟨p, tangent⟩ anchor
    let anchorCoordinate := fun tangent =>
      extChartAt I.tangent current (anchorState tangent)
    let initial := anchorCoordinate velocity
    let direction := fderiv ℝ anchorCoordinate velocity initialDerivative
    EqOn (geodesicVelocityVariation
        (I := I) (M := M) p velocity initialDerivative)
      (chartLocalFlowVariationState
        (I := I) (M := M) current.1
          (geodesic (I := I) (M := M) p velocity)
          package.coordinatePackage initial direction).position
      (Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε)) := by
  dsimp only
  let initialState : TangentBundle I M := ⟨p, velocity⟩
  let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : TangentSpace I p → TangentBundle I M := fun tangent =>
    globalGeodesicOrbit (I := I) (M := M) ⟨p, tangent⟩ anchor
  let anchorCoordinate : TangentSpace I p → E × E := fun tangent =>
    extChartAt I.tangent current (anchorState tangent)
  let initial := anchorCoordinate velocity
  let direction := fderiv ℝ anchorCoordinate velocity initialDerivative
  have hanchorValue : anchorState velocity = current := rfl
  have hanchorSmooth : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I.tangent 2
      anchorState velocity := by
    exact (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M) anchor).comp velocity
        ((tangentFiberInclusion_contMDiff_two (I := I) (M := M) p) velocity)
  have hanchorCoordinate : DifferentiableAt ℝ anchorCoordinate velocity := by
    have hchart : MDifferentiableAt I.tangent 𝓘(ℝ, E × E)
        (extChartAt I.tangent current) (anchorState velocity) := by
      apply mdifferentiableAt_extChartAt
      rw [hanchorValue]
      exact mem_chart_source (ModelProd H E) current
    exact (hchart.comp velocity
      (hanchorSmooth.mdifferentiableAt (by norm_num))).differentiableAt
  have hnear : ∀ᶠ tangent in 𝓝 velocity, anchorState tangent ∈ package.stateDomain := by
    apply hanchorSmooth.continuousAt.preimage_mem_nhds
    rw [hanchorValue]
    exact package.stateDomain_open.mem_nhds package.state₀_mem
  have hinitialIntrinsic : anchorState velocity ∈ package.stateDomain := by
    rw [hanchorValue]
    exact package.state₀_mem
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    hinitialIntrinsic.2
  intro time htime
  have hstateEq (tangent : TangentSpace I p)
      (htangent : anchorState tangent ∈ package.stateDomain) :
      globalGeodesicOrbit (I := I) (M := M) ⟨p, tangent⟩ time =
        package.flow (anchorState tangent) time := by
    have hshift := package.globalGeodesicOrbit_shift_eq_flow htangent htime
    rw [← hshift]
    dsimp only [anchorState]
    rw [globalGeodesicOrbit_add]
    congr 1
    ring
  have hcoordinateGerm :
      (fun tangent : TangentSpace I p =>
        extChartAt I current.1
          (geodesic (I := I) (M := M) p tangent time)) =ᶠ[𝓝 velocity]
      (fun tangent =>
        (package.coordinatePackage.jointFlow (anchorCoordinate tangent, time)).1) := by
    filter_upwards [hnear] with tangent htangent
    have hstate := hstateEq tangent htangent
    have hchart := package.extChartAt_flow htangent (time := time)
    rw [← hstate] at hchart
    exact congrArg Prod.fst hchart
  have hstateAt := hstateEq velocity hinitialIntrinsic
  have hstateSource : globalGeodesicOrbit (I := I) (M := M)
      (⟨p, velocity⟩ : TangentBundle I M) time ∈
        (extChartAt I.tangent current).source := by
    rw [hstateAt]
    exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
      hinitialIntrinsic (Ioo_subset_Icc_self htime)
  have hstateChart : globalGeodesicOrbit (I := I) (M := M)
      (⟨p, velocity⟩ : TangentBundle I M) time ∈
        (chartAt (ModelProd H E) current).source := by
    simpa only [extChartAt_source] using hstateSource
  have hbaseChart := (TangentBundle.mem_chart_source_iff
    (globalGeodesicOrbit (I := I) (M := M)
      (⟨p, velocity⟩ : TangentBundle I M) time) current).mp hstateChart
  have hsource : geodesic (I := I) (M := M) p velocity time ∈
      (extChartAt I current.1).source := by
    simpa only [geodesic, extChartAt_source] using hbaseChart
  have hflowDerivative : HasFDerivAt
      (fun nearby => package.coordinatePackage.jointFlow (nearby, time))
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial time) initial := by
    exact package.coordinatePackage.toChartLocalFlowPackage.jointFlow_initial_hasFDerivAt
      I M current.1 initial hinitial
        (⟨time, htime⟩ : Ioo
          (anchor - package.coordinatePackage.variation.ε)
          (anchor + package.coordinatePackage.variation.ε))
  have hcomposed := hflowDerivative.comp velocity hanchorCoordinate.hasFDerivAt
  have hpositionDerivative :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp velocity hcomposed
  have hpositionDerivative' : HasFDerivAt
      (fun tangent =>
        (package.coordinatePackage.jointFlow (anchorCoordinate tangent, time)).1)
      ((ContinuousLinearMap.fst ℝ E E).comp
        ((package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
          I M current.1 initial time).comp
            (fderiv ℝ anchorCoordinate velocity))) velocity := by
    exact hpositionDerivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hcoordinateDerivative :
      fderiv ℝ (fun tangent : TangentSpace I p =>
        extChartAt I current.1
          (geodesic (I := I) (M := M) p tangent time)) velocity initialDerivative =
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial time direction).1 := by
    rw [hcoordinateGerm.fderiv_eq]
    rw [hpositionDerivative'.fderiv]
    rfl
  unfold geodesicVelocityVariation
  have htimeMap : geodesicTimeTangentMap
      (I := I) (M := M) p velocity time initialDerivative =
      Submission.GeodesicODE.modelToTangent I current.1
        (geodesic (I := I) (M := M) p velocity time)
        (fderiv ℝ (fun tangent => extChartAt I current.1
          (geodesic (I := I) (M := M) p tangent time)) velocity initialDerivative) := by
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) current.1
      (fun tangent => geodesic (I := I) (M := M) p tangent time)
      velocity initialDerivative
      ((geodesic_fixedTime_contMDiffAt_two
        (I := I) (M := M) p velocity time).mdifferentiableAt (by norm_num)) hsource
  rw [htimeMap]
  unfold chartLocalFlowVariationState
  dsimp only
  rw [hcoordinateDerivative]
  rfl

theorem geodesicVelocityVariation_isJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    IsJacobiField (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M) p velocity)
      (geodesicVelocityVariation
        (I := I) (M := M) p velocity initialDerivative) := by
  let curve := geodesic (I := I) (M := M) p velocity
  let field := geodesicVelocityVariation
    (I := I) (M := M) p velocity initialDerivative
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve :=
    ⟨p, velocity, rfl⟩
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  apply (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor curve field).mpr
  refine ⟨hgeodesic, fun anchor _ => ?_⟩
  let initialState : TangentBundle I M := ⟨p, velocity⟩
  let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : TangentSpace I p → TangentBundle I M := fun tangent =>
    globalGeodesicOrbit (I := I) (M := M) ⟨p, tangent⟩ anchor
  let anchorCoordinate : TangentSpace I p → E × E := fun tangent =>
    extChartAt I.tangent current (anchorState tangent)
  let initial := anchorCoordinate velocity
  let direction := fderiv ℝ anchorCoordinate velocity initialDerivative
  let localState := chartLocalFlowVariationState
    (I := I) (M := M) current.1 curve package.coordinatePackage initial direction
  let times := Ioo (anchor - package.coordinatePackage.variation.ε)
    (anchor + package.coordinatePackage.variation.ε)
  have hcenter : anchor ∈ times := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hinitial : initial ∈ package.coordinatePackage.stateDomain := by
    change extChartAt I.tangent current current ∈
      package.coordinatePackage.stateDomain
    exact package.state₀_mem.2
  have hstateEq (time : ℝ) (htime : time ∈ times) :
      globalGeodesicOrbit (I := I) (M := M) initialState time =
        package.flow current time := by
    exact package.globalGeodesicOrbit_eq_anchored_flow
      (I := I) (M := M) package.state₀_mem htime
  have hsource : ∀ time ∈ times, curve time ∈ (extChartAt I current.1).source := by
    intro time htime
    have hstateSource : globalGeodesicOrbit (I := I) (M := M) initialState time ∈
        (extChartAt I.tangent current).source := by
      rw [hstateEq time htime]
      exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
        package.state₀_mem (Ioo_subset_Icc_self htime)
    have hstateChart : globalGeodesicOrbit (I := I) (M := M) initialState time ∈
        (chartAt (ModelProd H E) current).source := by
      simpa only [extChartAt_source] using hstateSource
    have hbaseChart := (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit (I := I) (M := M) initialState time) current).mp hstateChart
    simpa only [curve, geodesic, initialState, extChartAt_source] using hbaseChart
  have hcoordinate : ∀ time ∈ times,
      curveCoordinate (I := I) current.1 curve time =
        (package.coordinatePackage.jointFlow (initial, time)).1 := by
    intro time htime
    have hchart := package.extChartAt_flow package.state₀_mem (time := time)
    rw [← hstateEq time htime] at hchart
    exact congrArg Prod.fst hchart
  have hlocal : IsJacobiFieldOn (I := I) (M := M) cov htor curve
      localState.position times := by
    exact chartLocalFlowVariation_isJacobiFieldOn
      (I := I) (M := M) cov htor hmet current.1 curve
      package.coordinatePackage initial hinitial direction hgeodesic hcurve
        hsource hcoordinate
  have heq : EqOn field localState.position times := by
    simpa only [curve, field, initialState, current, package, anchorState,
      anchorCoordinate, initial, direction, localState, times] using
      geodesicVelocityVariation_eq_local
        (I := I) (M := M) p velocity initialDerivative anchor
  have hlocalState := (isJacobiFieldOn_iff_isJacobiStateOn
    (I := I) (M := M) cov htor curve localState.position times).mp hlocal
  have hlocalData := hlocalState.2 anchor hcenter
  have hpositionGerm : localState.position =ᶠ[𝓝 anchor] field := by
    filter_upwards [isOpen_Ioo.mem_nhds hcenter] with time htime
    exact (heq htime).symm
  have hderivativeEqOn : EqOn
      (jacobiState curve localState.position).derivative
      (jacobiState curve field).derivative times := by
    intro time htime
    apply covariantDerivativeAlong_congr_of_eventuallyEq
      (I := I) (M := M) curve localState.position field time
    filter_upwards [isOpen_Ioo.mem_nhds htime] with nearby hnearby
    exact (heq hnearby).symm
  have hderivativeGerm :
      (jacobiState curve localState.position).derivative =ᶠ[𝓝 anchor]
        (jacobiState curve field).derivative := by
    filter_upwards [isOpen_Ioo.mem_nhds hcenter] with time htime
    exact hderivativeEqOn htime
  exact isJacobiStateDataAt_congr_of_eventuallyEq
    (I := I) (M := M) cov htor curve
      (jacobiState curve localState.position) (jacobiState curve field) anchor
      hpositionGerm hderivativeGerm hlocalData

set_option backward.isDefEq.respectTransparency false in
theorem geodesicVelocityVariation_covariantDerivative_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    covariantDerivativeAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity)
        (geodesicVelocityVariation
          (I := I) (M := M) p velocity initialDerivative) 0 =
      initialDerivative := by
  let curve := geodesic (I := I) (M := M) p velocity
  let field := geodesicVelocityVariation
    (I := I) (M := M) p velocity initialDerivative
  let initialState : TangentBundle I M := ⟨p, velocity⟩
  let current := globalGeodesicOrbit (I := I) (M := M) initialState 0
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current 0
  let anchorState : TangentSpace I p → TangentBundle I M := fun tangent =>
    globalGeodesicOrbit (I := I) (M := M) ⟨p, tangent⟩ 0
  let anchorCoordinate : TangentSpace I p → E × E := fun tangent =>
    extChartAt I.tangent current (anchorState tangent)
  let initial := anchorCoordinate velocity
  let direction := fderiv ℝ anchorCoordinate velocity initialDerivative
  let localState := chartLocalFlowVariationState
    (I := I) (M := M) current.1 curve package.coordinatePackage initial direction
  let times := Ioo (0 - package.coordinatePackage.variation.ε)
    (0 + package.coordinatePackage.variation.ε)
  have hcenter : (0 : ℝ) ∈ times := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hinitial : initial ∈ package.coordinatePackage.stateDomain := by
    change extChartAt I.tangent current current ∈
      package.coordinatePackage.stateDomain
    exact package.state₀_mem.2
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hstateEq (time : ℝ) (htime : time ∈ times) :
      globalGeodesicOrbit (I := I) (M := M) initialState time =
        package.flow current time := by
    exact package.globalGeodesicOrbit_eq_anchored_flow
      (I := I) (M := M) package.state₀_mem htime
  have hsource : ∀ time ∈ times, curve time ∈ (extChartAt I current.1).source := by
    intro time htime
    have hstateSource : globalGeodesicOrbit (I := I) (M := M) initialState time ∈
        (extChartAt I.tangent current).source := by
      rw [hstateEq time htime]
      exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
        package.state₀_mem (Ioo_subset_Icc_self htime)
    have hstateChart : globalGeodesicOrbit (I := I) (M := M) initialState time ∈
        (chartAt (ModelProd H E) current).source := by
      simpa only [extChartAt_source] using hstateSource
    have hbaseChart := (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit (I := I) (M := M) initialState time) current).mp hstateChart
    simpa only [curve, geodesic, initialState, extChartAt_source] using hbaseChart
  have hcoordinate : ∀ time ∈ times,
      curveCoordinate (I := I) current.1 curve time =
        (package.coordinatePackage.jointFlow (initial, time)).1 := by
    intro time htime
    have hchart := package.extChartAt_flow package.state₀_mem (time := time)
    rw [← hstateEq time htime] at hchart
    exact congrArg Prod.fst hchart
  have hdata : IsJacobiStateDataAt (I := I) (M := M) cov htor curve
      localState 0 := by
    exact chartLocalFlowVariationState_data_on
      (I := I) (M := M) cov htor hmet current.1 curve
      package.coordinatePackage initial hinitial direction hcurve hsource hcoordinate
        0 hcenter
  have heq : EqOn field localState.position times := by
    simpa only [curve, field, initialState, current, package, anchorState,
      anchorCoordinate, initial, direction, localState, times] using
      geodesicVelocityVariation_eq_local
        (I := I) (M := M) p velocity initialDerivative 0
  have hfieldGerm : field =ᶠ[𝓝 (0 : ℝ)] localState.position := by
    filter_upwards [isOpen_Ioo.mem_nhds hcenter] with time htime
    exact heq htime
  let fiberCoordinate : TangentSpace I p →L[ℝ] E :=
    mfderiv I 𝓘(ℝ, E) (extChartAt I p) p
  have hfiberCoordinate (tangent : TangentSpace I p) :
      fiberCoordinate tangent = tangentCoordChange I p p p tangent := by
    have hself := congrArg (fun linearMap => linearMap tangent)
      (mfderiv_extChartAt_self (I := I) (x := p))
    simpa only [fiberCoordinate,
      tangentCoordChange_self (mem_extChartAt_source p)] using! hself
  have hanchorCoordinateEq : anchorCoordinate =
      fun tangent : TangentSpace I p =>
        (extChartAt I p p, fiberCoordinate tangent) := by
    funext tangent
    dsimp only [anchorCoordinate, anchorState, current, initialState]
    rw [globalGeodesicOrbit_initial, globalGeodesicOrbit_initial,
      Submission.GeodesicODE.extChartAt_tangent_apply]
    rw [hfiberCoordinate]
  have hcoordinateHasFDeriv : HasFDerivAt
      (fun tangent : TangentSpace I p =>
        (extChartAt I p p, fiberCoordinate tangent))
      ((0 : TangentSpace I p →L[ℝ] E).prod
        fiberCoordinate) velocity := by
    exact (hasFDerivAt_const (𝕜 := ℝ) (extChartAt I p p) velocity).prodMk
      fiberCoordinate.hasFDerivAt
  have hdirection : direction =
      (0, fiberCoordinate initialDerivative) := by
    dsimp only [direction]
    rw [hanchorCoordinateEq, hcoordinateHasFDeriv.fderiv]
    rfl
  have hlocalValue : localState.derivative 0 = initialDerivative := by
    unfold localState chartLocalFlowVariationState
    dsimp only
    rw [package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt_anchor
      I M current.1 initial hinitial]
    rw [hdirection]
    simp only [one_apply_eq_self, variationJacobiCoordinateState, map_zero, add_zero]
    simp only [current, curve, initialState, geodesic, globalGeodesicOrbit_initial]
    rw [globalGeodesicOrbit_initial]
    change Submission.GeodesicODE.modelToTangent I p p
      (fiberCoordinate initialDerivative) = initialDerivative
    rw [hfiberCoordinate]
    exact modelToTangent_tangentCoordChange_self
      (I := I) p p (mem_extChartAt_source p) initialDerivative
  calc
    covariantDerivativeAlong (I := I) (M := M) curve field 0 =
        covariantDerivativeAlong (I := I) (M := M) curve localState.position 0 :=
      covariantDerivativeAlong_congr_of_eventuallyEq
        (I := I) (M := M) curve field localState.position 0 hfieldGerm
    _ = localState.derivative 0 := hdata.2.2.1
    _ = initialDerivative := hlocalValue

set_option backward.isDefEq.respectTransparency false in
theorem expMapTangentMap_eq_jacobiExponentialDifferential
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    expMapTangentMap (I := I) (M := M) p velocity initialDerivative =
      jacobiExponentialDifferential
        (I := I) (M := M) cov htor hmet
        (geodesic (I := I) (M := M) p velocity) 0 1
        (geodesic_continuous (I := I) (M := M) p velocity)
        (geodesic_curveCoordinate_contDiffAt_two
          (I := I) (M := M) p velocity) initialDerivative := by
  let curve := geodesic (I := I) (M := M) p velocity
  let hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  let hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity
  let field := geodesicVelocityVariation
    (I := I) (M := M) p velocity initialDerivative
  let transport := jacobiTransportState
    (I := I) (M := M) cov htor hmet curve 0 hcurve hposition
      (0, initialDerivative)
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve :=
    ⟨p, velocity, rfl⟩
  have hfieldJacobi : IsJacobiField (I := I) (M := M) cov htor curve field :=
    geodesicVelocityVariation_isJacobiField
      (I := I) (M := M) cov htor hmet p velocity initialDerivative
  have htransportJacobi : IsJacobiField (I := I) (M := M) cov htor curve
      transport.position :=
    jacobiTransportState_position_isJacobiField
      (I := I) (M := M) cov htor hmet curve 0 hgeodesic hcurve hposition
        (0, initialDerivative)
  have hsource := jacobiTransportState_source
    (I := I) (M := M) cov htor hmet curve 0 hcurve hposition
      (0, initialDerivative)
  have htransportData := (jacobiTransportState_locallyData
    (I := I) (M := M) cov htor hmet curve 0 hcurve hposition
      (0, initialDerivative) 0 (Set.mem_univ 0)).self_of_nhds
  have hpositionInitial : field 0 = transport.position 0 := by
    rw [show field 0 = 0 by
      exact geodesicVelocityVariation_zero
        (I := I) (M := M) p velocity initialDerivative]
    exact (congrArg Prod.fst hsource).symm
  have hderivativeInitial :
      covariantDerivativeAlong (I := I) (M := M) curve field 0 =
        covariantDerivativeAlong (I := I) (M := M) curve transport.position 0 := by
    rw [show covariantDerivativeAlong (I := I) (M := M) curve field 0 =
        initialDerivative by
      exact geodesicVelocityVariation_covariantDerivative_zero
        (I := I) (M := M) cov htor hmet p velocity initialDerivative]
    exact (htransportData.2.2.1.trans (congrArg Prod.snd hsource)).symm
  have hfields := jacobiField_unique
    (I := I) (M := M) cov htor hmet curve 0 hcurve hposition
      field transport.position hfieldJacobi htransportJacobi
      hpositionInitial hderivativeInitial
  calc
    expMapTangentMap (I := I) (M := M) p velocity initialDerivative = field 1 := by
      exact (geodesicVelocityVariation_one
        (I := I) (M := M) p velocity initialDerivative).symm
    _ = transport.position 1 := congrFun hfields 1
    _ = jacobiExponentialDifferential
        (I := I) (M := M) cov htor hmet curve 0 1 hcurve hposition
          initialDerivative := rfl

theorem expMapTangentMap_injective_iff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p) :
    Function.Injective (expMapTangentMap (I := I) (M := M) p velocity) ↔
      IsZeroInitialJacobiEndpointInjective
        (I := I) (M := M) cov htor hmet
        (geodesic (I := I) (M := M) p velocity) 0 1
        (geodesic_continuous (I := I) (M := M) p velocity)
        (geodesic_curveCoordinate_contDiffAt_two
          (I := I) (M := M) p velocity) := by
  let curve := geodesic (I := I) (M := M) p velocity
  let hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  let hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity
  have hmaps : (expMapTangentMap (I := I) (M := M) p velocity :
      TangentSpace I p → TangentSpace I
        (expMap (I := I) (M := M) p velocity)) =
      jacobiExponentialDifferential
        (I := I) (M := M) cov htor hmet curve 0 1 hcurve hposition := by
    funext initialDerivative
    exact expMapTangentMap_eq_jacobiExponentialDifferential
      (I := I) (M := M) cov htor hmet p velocity initialDerivative
  rw [hmaps]
  exact jacobiExponentialDifferential_injective_iff
    (I := I) (M := M) cov htor hmet curve 0 1 hcurve hposition

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_curveVelocity_coordinate_eq
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve current ∈ (extChartAt I p).source)
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    fieldAlongCoordinate (I := I) p curve
        (curveVelocity (I := I) curve) time =
      (package.jointFlow (initial, time)).2 := by
  change ((trivializationAt E (TangentSpace I) p)
    ⟨curve time, curveVelocity (I := I) curve time⟩).2 = _
  rw [chartLocalFlow_curveVelocity_eq_modelToTangent
    (I := I) (M := M) p curve package.toChartLocalFlowPackage initial hinitial
      time htime hcurve hsource hcoordinate]
  exact coordinate_modelToTangent (I := I) p (curve time)
    (by simpa [extChartAt_source] using hsource time htime)
    (package.jointFlow (initial, time)).2

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_curveVelocity_fieldAlongDifferentiableAt
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve current ∈ (extChartAt I p).source)
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    FieldAlongDifferentiableAt (I := I) curve
      (curveVelocity (I := I) curve) time := by
  let lower := package.toChartLocalFlowPackage
  have hposition := chartLocalFlow_curveCoordinate_contDiffAt
    (I := I) (M := M) p curve package initial hinitial time htime hcoordinate
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    (curveDifferentiableAt_iff_inChart
      (I := I) p curve time hcurve (hsource time htime)).mpr
        (hposition.differentiableAt (by norm_num))
  have htimes : Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) ∈ 𝓝 time := isOpen_Ioo.mem_nhds htime
  have hvelocityGerm : fieldAlongCoordinate (I := I) p curve
      (curveVelocity (I := I) curve) =ᶠ[𝓝 time]
        (fun current => (lower.jointFlow (initial, current)).2) := by
    filter_upwards [htimes] with current hcurrent
    exact chartLocalFlow_curveVelocity_coordinate_eq
      (I := I) (M := M) p curve package initial hinitial current hcurrent
        hcurve hsource hcoordinate
  have hjointAt : ContDiffAt ℝ 2 package.jointFlow (initial, time) :=
    ((package.jointFlow_contDiffOn_two I M p) (initial, time) ⟨hinitial, htime⟩).contDiffAt
      ((lower.stateDomain_open.prod isOpen_Ioo).mem_nhds ⟨hinitial, htime⟩)
  have horbit : ContDiffAt ℝ 2
      (fun current => lower.jointFlow (initial, current)) time :=
    hjointAt.comp time (contDiffAt_const.prodMk contDiffAt_id)
  apply (fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve (curveVelocity (I := I) curve) time hcurve
      (hsource time htime) hcurveDifferentiable).mpr
  exact hvelocityGerm.differentiableAt_iff.mpr
    (horbit.snd.differentiableAt (by norm_num))

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_curveAcceleration_eq_zero
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve current ∈ (extChartAt I p).source)
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    covariantDerivativeAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) time = 0 := by
  let lower := package.toChartLocalFlowPackage
  have hposition := chartLocalFlow_curveCoordinate_contDiffAt
    (I := I) (M := M) p curve package initial hinitial time htime hcoordinate
  have hvelocity := chartLocalFlow_curveVelocity_fieldAlongDifferentiableAt
    (I := I) (M := M) p curve package initial hinitial time htime
      hcurve hsource hcoordinate
  have hvelocityCoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve (curveVelocity (I := I) curve)) time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve (curveVelocity (I := I) curve) time hcurve
        (hsource time htime)
        ((curveDifferentiableAt_iff_inChart
          (I := I) p curve time hcurve (hsource time htime)).mpr
            (hposition.differentiableAt (by norm_num)))).mp hvelocity
  have htimes : Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) ∈ 𝓝 time := isOpen_Ioo.mem_nhds htime
  have hpositionGerm : curveCoordinate (I := I) p curve =ᶠ[𝓝 time]
      (fun current => (lower.jointFlow (initial, current)).1) := by
    filter_upwards [htimes] with current hcurrent
    exact hcoordinate current hcurrent
  have hvelocityGerm : fieldAlongCoordinate (I := I) p curve
      (curveVelocity (I := I) curve) =ᶠ[𝓝 time]
        (fun current => (lower.jointFlow (initial, current)).2) := by
    filter_upwards [htimes] with current hcurrent
    exact chartLocalFlow_curveVelocity_coordinate_eq
      (I := I) (M := M) p curve package initial hinitial current hcurrent
        hcurve hsource hcoordinate
  have horbitDerivative := lower.jointFlow_time_hasDerivAt
    I M p initial hinitial
      (⟨time, htime⟩ : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε))
  have horbitPositionDerivative : HasDerivAt
      (fun current => (lower.jointFlow (initial, current)).1)
      (lower.jointFlow (initial, time)).2 time := by
    have hcomp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
      time horbitDerivative
    have hderivative : HasDerivAt
        (Prod.fst ∘ fun current => lower.jointFlow (initial, current))
        (lower.jointFlow (initial, time)).2 time := by
      simpa [Submission.GeodesicODE.coordinateField] using hcomp
    exact hderivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have horbitVelocityDerivative : HasDerivAt
      (fun current => (lower.jointFlow (initial, current)).2)
      (-Submission.GeodesicODE.christoffel I M p
        (lower.jointFlow (initial, time)).1
        (lower.jointFlow (initial, time)).2
        (lower.jointFlow (initial, time)).2) time := by
    have hcomp := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt
      time horbitDerivative
    have hderivative : HasDerivAt
        (Prod.snd ∘ fun current => lower.jointFlow (initial, current))
        (-Submission.GeodesicODE.christoffel I M p
          (lower.jointFlow (initial, time)).1
          (lower.jointFlow (initial, time)).2
          (lower.jointFlow (initial, time)).2) time := by
      simpa [Submission.GeodesicODE.coordinateField] using hcomp
    exact hderivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hchart := covariantDerivativeAlongInChart_eq
    (I := I) (M := M) p (curve time) curve (curveVelocity (I := I) curve) time
      hcurve (hsource time htime) (mem_extChartAt_source (curve time))
      (hposition.differentiableAt (by norm_num)) hvelocityCoordinate
  unfold covariantDerivativeAlong
  rw [← hchart]
  unfold covariantDerivativeAlongInChart
  rw [hpositionGerm.self_of_nhds, hpositionGerm.deriv_eq,
    horbitPositionDerivative.deriv, hvelocityGerm.self_of_nhds,
    hvelocityGerm.deriv_eq, horbitVelocityDerivative.deriv]
  unfold covariantCoordinateDerivative
  rw [neg_add_cancel]
  exact modelToTangent_zero (I := I) p (curve time)
    (by simpa [extChartAt_source] using hsource time htime)

omit [CompleteSpace E] in
theorem geodesic_curveVelocity_isParallelAlong
    (p : M) (velocity : TangentSpace I p) :
    IsParallelAlong (I := I) (M := M)
      (geodesic (I := I) (M := M) p velocity)
      (curveVelocity (I := I) (geodesic (I := I) (M := M) p velocity)) := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  rw [isParallelAlong_iff]
  intro time
  let initialState : TangentBundle I M := ⟨p, velocity⟩
  let current := globalGeodesicOrbit (I := I) (M := M) initialState time
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current time
  let initial := extChartAt I.tangent current current
  have hcenter : time ∈ Ioo
      (time - package.coordinatePackage.variation.ε)
      (time + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    package.state₀_mem.2
  have hstateEq (currentTime : ℝ)
      (hcurrentTime : currentTime ∈ Ioo
        (time - package.coordinatePackage.variation.ε)
        (time + package.coordinatePackage.variation.ε)) :
      globalGeodesicOrbit (I := I) (M := M) initialState currentTime =
        package.flow current currentTime := by
    exact package.globalGeodesicOrbit_eq_anchored_flow
      (I := I) (M := M) package.state₀_mem hcurrentTime
  have hsource : ∀ currentTime ∈ Ioo
      (time - package.coordinatePackage.variation.ε)
      (time + package.coordinatePackage.variation.ε),
      curve currentTime ∈ (extChartAt I current.1).source := by
    intro currentTime hcurrentTime
    let coordinate := package.coordinatePackage.jointFlow (initial, currentTime)
    have hcoordinateBase : coordinate.1 ∈ (extChartAt I current.1).target := by
      dsimp only [coordinate]
      rw [package.coordinatePackage.jointFlow_eq_selected]
      exact (package.coordinatePackage.selected_mem_chart initial hinitial _).1
    have hcoordinateTangent : coordinate ∈
        (extChartAt I.tangent current).target := by
      rw [extChartAt_target]
      rw [extChartAt_target] at hcoordinateBase
      rcases hcoordinateBase with ⟨hchart, base, hbase⟩
      constructor
      · apply (TangentBundle.mem_chart_target_iff
          (I.tangent.symm coordinate) current).2
        change I.symm coordinate.1 ∈ (chartAt H current.1).target
        exact hchart
      · exact ⟨(base, coordinate.2), Prod.ext hbase rfl⟩
    have hflowSource : package.flow current currentTime ∈
        (extChartAt I.tangent current).source := by
      unfold IntrinsicLocalFlowC2Package.flow
      unfold Submission.GeodesicFlow.IntrinsicLocalFlowPackage.flow
      exact (extChartAt I.tangent current).map_target hcoordinateTangent
    rw [← hstateEq currentTime hcurrentTime] at hflowSource
    have hchart : globalGeodesicOrbit (I := I) (M := M) initialState currentTime ∈
        (chartAt (ModelProd H E) current).source := by
      simpa only [extChartAt_source] using hflowSource
    have hbase := (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit (I := I) (M := M) initialState currentTime) current).mp hchart
    simpa only [curve, geodesic, initialState, extChartAt_source] using hbase
  have hcoordinate : ∀ currentTime ∈ Ioo
      (time - package.coordinatePackage.variation.ε)
      (time + package.coordinatePackage.variation.ε),
      curveCoordinate (I := I) current.1 curve currentTime =
        (package.coordinatePackage.jointFlow (initial, currentTime)).1 := by
    intro currentTime hcurrentTime
    have hstate := hstateEq currentTime hcurrentTime
    have hchart := package.extChartAt_flow package.state₀_mem (time := currentTime)
    rw [← hstate] at hchart
    exact congrArg Prod.fst hchart
  have hposition := chartLocalFlow_curveCoordinate_contDiffAt
    (I := I) (M := M) current.1 curve package.coordinatePackage initial hinitial
      time hcenter hcoordinate
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    (curveDifferentiableAt_iff_inChart
      (I := I) current.1 curve time hcurve (hsource time hcenter)).mpr
        (hposition.differentiableAt (by norm_num))
  have hvelocityDifferentiable := chartLocalFlow_curveVelocity_fieldAlongDifferentiableAt
    (I := I) (M := M) current.1 curve package.coordinatePackage initial hinitial
      time hcenter hcurve hsource hcoordinate
  have hacceleration := chartLocalFlow_curveAcceleration_eq_zero
    (I := I) (M := M) current.1 curve package.coordinatePackage initial hinitial
      time hcenter hcurve hsource hcoordinate
  exact ⟨hcurveDifferentiable, hvelocityDifferentiable, hacceleration⟩

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_accelerationTerm_intervalIntegrable
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ}
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve current ∈ (extChartAt I p).source)
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    IntervalIntegrable
      (fun time => inner ℝ
        ((chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position time)
        (covariantDerivativeAlong (I := I) (M := M) curve
          (curveVelocity (I := I) curve) time)) volume first last := by
  rw [intervalIntegrable_iff]
  exact integrableOn_zero.congr_fun (fun time htime => by
    rw [chartLocalFlow_curveAcceleration_eq_zero
      (I := I) (M := M) p curve package initial hinitial time
        (htimeWindow (uIoc_subset_uIcc htime)) hcurve hsource hcoordinate]
    simp) measurableSet_uIoc

theorem chartLocalFlowEnergyDensity_hasDerivAt_zero_intrinsic
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve current ∈ (extChartAt I p).source)
    (hcoordinate : ∀ current ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve current =
          (package.jointFlow (initial, current)).1) :
    HasDerivAt
      (fun parameter => chartLocalFlowEnergyDensity
        (I := I) (M := M) p package.toChartLocalFlowPackage initial direction
          parameter time)
      (inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve
          (chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position time)
        (curveVelocity (I := I) curve time)) 0 := by
  let lower := package.toChartLocalFlowPackage
  let coordinateState := variationJacobiCoordinateState
    (I := I) (M := M) p (lower.jointFlow (initial, time))
      (lower.initialVariationAt I M p initial time direction)
  let state := chartLocalFlowVariationState
    (I := I) (M := M) p curve package initial direction
  have henergy := chartLocalFlowEnergyDensity_hasDerivAt_zero
    (I := I) (M := M) p lower initial hinitial direction
      (⟨time, htime⟩ : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε))
  have hdata := chartLocalFlowVariationState_data_on
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      hcurve hsource hcoordinate time htime
  have hcovariant :
      covariantDerivativeAlong (I := I) (M := M) curve state.position time =
        state.derivative time := hdata.2.2.1
  have hvelocity := chartLocalFlow_curveVelocity_eq_modelToTangent
    (I := I) (M := M) p curve lower initial hinitial time htime hcurve hsource hcoordinate
  have horbitMem : (lower.jointFlow (initial, time)).1 ∈
      (extChartAt I p).target := by
    rw [lower.jointFlow_eq_selected]
    exact (lower.selected_mem_chart initial hinitial _).1
  have hinner :
      inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve state.position time)
        (curveVelocity (I := I) curve time) =
      Submission.GeodesicODE.coordMetric I M p
        (lower.jointFlow (initial, time)).1
        (lower.jointFlow (initial, time)).2 coordinateState.2 := by
    rw [hcovariant, hvelocity]
    change inner ℝ
        (Submission.GeodesicODE.modelToTangent I p (curve time) coordinateState.2)
        (Submission.GeodesicODE.modelToTangent I p (curve time)
          (lower.jointFlow (initial, time)).2) = _
    rw [inner_modelToTangent_eq_coordMetric_inChart
      (I := I) (M := M) p (curve time) (hsource time htime)]
    rw [show extChartAt I p (curve time) =
        (lower.jointFlow (initial, time)).1 by
      exact hcoordinate time htime]
    exact Submission.GeodesicODE.coordMetric_symm I M p horbitMem
      coordinateState.2 (lower.jointFlow (initial, time)).2
  exact henergy.congr_deriv hinner.symm

set_option synthInstance.maxHeartbeats 500000 in
theorem chartLocalFlowVariationTerm_continuousOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ}
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1) :
    ContinuousOn
      (fun time => inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve
          (chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position time)
        (curveVelocity (I := I) curve time))
      (uIcc first last) := by
  let lower := package.toChartLocalFlowPackage
  let coordinateTerm : ℝ → ℝ := fun time =>
    Submission.GeodesicODE.coordMetric I M p
      (lower.jointFlow (initial, time)).1
      (lower.jointFlow (initial, time)).2
      (variationJacobiCoordinateState (I := I) (M := M) p
        (lower.jointFlow (initial, time))
        (lower.initialVariationAt I M p initial time direction)).2
  have hcoordinateContinuous : ContinuousOn coordinateTerm (uIcc first last) := by
    intro time htime
    have htimeOpen := htimeWindow htime
    have hjointAt : ContDiffAt ℝ 2 package.jointFlow (initial, time) :=
      ((package.jointFlow_contDiffOn_two I M p)
        (initial, time) ⟨hinitial, htimeOpen⟩).contDiffAt
          ((lower.stateDomain_open.prod isOpen_Ioo).mem_nhds ⟨hinitial, htimeOpen⟩)
    have horbit : ContDiffAt ℝ 1
        (fun current => lower.jointFlow (initial, current)) time := by
      exact (hjointAt.comp time (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (by norm_num)
    have hstate := chartLocalFlow_variationJacobiCoordinateState_hasDerivAt
      (I := I) (M := M) p lower initial hinitial direction htimeOpen
    have horbitMem : (lower.jointFlow (initial, time)).1 ∈
        (extChartAt I p).target := by
      rw [lower.jointFlow_eq_selected]
      exact (lower.selected_mem_chart initial hinitial _).1
    have hmetric : ContDiffAt ℝ 1
        (Submission.GeodesicODE.coordMetric I M p)
        (lower.jointFlow (initial, time)).1 :=
      (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
        (lower.jointFlow (initial, time)).1 horbitMem).contDiffAt
          ((isOpen_extChartAt_target p).mem_nhds horbitMem)).of_le (by norm_num)
    have horbitDifferentiable : DifferentiableAt ℝ
        (fun current => lower.jointFlow (initial, current)) time :=
      horbit.differentiableAt (by norm_num)
    have hmetricDifferentiable : DifferentiableAt ℝ
        (Submission.GeodesicODE.coordMetric I M p)
        (lower.jointFlow (initial, time)).1 :=
      hmetric.differentiableAt (by norm_num)
    have hmetricAlong : DifferentiableAt ℝ
        (fun current => Submission.GeodesicODE.coordMetric I M p
          (lower.jointFlow (initial, current)).1) time := by
      exact (HasFDerivAt.comp_hasDerivAt
        (f := fun current => (lower.jointFlow (initial, current)).1)
        (l := Submission.GeodesicODE.coordMetric I M p) time
          hmetricDifferentiable.hasFDerivAt
          horbitDifferentiable.fst.hasDerivAt).differentiableAt
    have hterm : DifferentiableAt ℝ coordinateTerm time := by
      simpa only [coordinateTerm] using
        (hmetricAlong.clm_apply horbitDifferentiable.snd).clm_apply
          hstate.differentiableAt.snd
    exact hterm.continuousAt.continuousWithinAt
  apply hcoordinateContinuous.congr
  intro time htime
  have htimeOpen := htimeWindow htime
  have hcoordinateDerivative := chartLocalFlowEnergyDensity_hasDerivAt_zero
    (I := I) (M := M) p lower initial hinitial direction
      (⟨time, htimeOpen⟩ : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε))
  have hintrinsicDerivative := chartLocalFlowEnergyDensity_hasDerivAt_zero_intrinsic
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction time
      htimeOpen hcurve hsource hcoordinate
  exact (hcoordinateDerivative.unique hintrinsicDerivative).symm

theorem chartLocalFlowVariationTerm_aestronglyMeasurable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ}
    (htimeWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1) :
    AEStronglyMeasurable
      (fun time => inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve
          (chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position time)
        (curveVelocity (I := I) curve time))
      (volume.restrict (uIoc first last)) := by
  exact ((chartLocalFlowVariationTerm_continuousOn
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      htimeWindow hcurve hsource hcoordinate).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem firstVariation_integrationByParts
    (curve : ℝ → M) (variation : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hvariation : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve variation time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hvariationTerm : IntervalIntegrable
      (fun time => inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve variation time)
        (curveVelocity (I := I) curve time)) volume first last)
    (haccelerationTerm : IntervalIntegrable
      (fun time => inner ℝ (variation time)
        (covariantDerivativeAlong (I := I) (M := M) curve
          (curveVelocity (I := I) curve) time)) volume first last) :
    (∫ time in first..last, inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) curve variation time)
      (curveVelocity (I := I) curve time)) =
      inner ℝ (variation last) (curveVelocity (I := I) curve last) -
        inner ℝ (variation first) (curveVelocity (I := I) curve first) -
          ∫ time in first..last, inner ℝ (variation time)
            (covariantDerivativeAlong (I := I) (M := M) curve
              (curveVelocity (I := I) curve) time) := by
  let pairing : ℝ → ℝ := fun time =>
    inner ℝ (variation time) (curveVelocity (I := I) curve time)
  let variationTerm : ℝ → ℝ := fun time => inner ℝ
    (covariantDerivativeAlong (I := I) (M := M) curve variation time)
    (curveVelocity (I := I) curve time)
  let accelerationTerm : ℝ → ℝ := fun time => inner ℝ (variation time)
    (covariantDerivativeAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) time)
  have hpairingDerivative (time : ℝ) (htime : time ∈ Icc first last) :
      HasDerivAt pairing (variationTerm time + accelerationTerm time) time := by
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        hposition time htime⟩
    have hvariationCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve time) curve variation) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve variation time hcurve
          (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
            (hvariation time htime)
    have hvelocityCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve time) curve
          (curveVelocity (I := I) curve)) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve (curveVelocity (I := I) curve) time hcurve
          (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
            (hvelocity time htime)
    have hpairingDifferentiable := fieldAlong_inner_differentiableAt
      (I := I) (M := M) curve variation (curveVelocity (I := I) curve) time
        hcurve.continuousAt (hposition time htime)
        hvariationCoordinate hvelocityCoordinate
    have hderivative := covariantDerivativeAlong_metric
      (I := I) (M := M) curve variation (curveVelocity (I := I) curve) time
        hcurve.continuousAt (hposition time htime)
        hvariationCoordinate hvelocityCoordinate
    exact hpairingDifferentiable.hasDerivAt.congr_deriv hderivative
  have hpairingContinuous : ContinuousOn pairing (Icc first last) :=
    fun time htime => (hpairingDerivative time htime).continuousAt.continuousWithinAt
  have hsumIntegrable : IntervalIntegrable
      (fun time => variationTerm time + accelerationTerm time) volume first last :=
    hvariationTerm.add haccelerationTerm
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hfirstLast hpairingContinuous
      (fun time htime => hpairingDerivative time ⟨htime.1.le, htime.2.le⟩)
      hsumIntegrable
  rw [intervalIntegral.integral_add hvariationTerm haccelerationTerm] at hfundamental
  change (∫ time in first..last, variationTerm time) =
      pairing last - pairing first - ∫ time in first..last, accelerationTerm time
  linarith

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem firstVariation_of_integral_derivative
    (curve : ℝ → M) (variation : FieldAlong (I := I) curve)
    {first last parameter : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hvariation : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve variation time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hvariationTerm : IntervalIntegrable
      (fun time => inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve variation time)
        (curveVelocity (I := I) curve time)) volume first last)
    (haccelerationTerm : IntervalIntegrable
      (fun time => inner ℝ (variation time)
        (covariantDerivativeAlong (I := I) (M := M) curve
          (curveVelocity (I := I) curve) time)) volume first last)
    (energy : ℝ → ℝ)
    (henergy : HasDerivAt energy
      (∫ time in first..last, inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve variation time)
        (curveVelocity (I := I) curve time)) parameter) :
    HasDerivAt energy
      (inner ℝ (variation last) (curveVelocity (I := I) curve last) -
        inner ℝ (variation first) (curveVelocity (I := I) curve first) -
          ∫ time in first..last, inner ℝ (variation time)
            (covariantDerivativeAlong (I := I) (M := M) curve
              (curveVelocity (I := I) curve) time)) parameter := by
  have hintegrationByParts := firstVariation_integrationByParts
    (I := I) (M := M) curve variation hfirstLast hcurve hposition
      hvariation hvelocity hvariationTerm haccelerationTerm
  exact henergy.congr_deriv hintegrationByParts

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem firstVariation_of_dominated_energyDensity
    (curve : ℝ → M) (variation : FieldAlong (I := I) curve)
    {first last parameter : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hvariation : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve variation time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (haccelerationTerm : IntervalIntegrable
      (fun time => inner ℝ (variation time)
        (covariantDerivativeAlong (I := I) (M := M) curve
          (curveVelocity (I := I) curve) time)) volume first last)
    (energyDensity : ℝ → ℝ → ℝ) (neighborhood : Set ℝ) (bound : ℝ → ℝ)
    (hneighborhood : neighborhood ∈ 𝓝 parameter)
    (henergyMeasurable : ∀ᶠ current in 𝓝 parameter,
      AEStronglyMeasurable (energyDensity current) (volume.restrict (uIoc first last)))
    (henergyIntegrable :
      IntervalIntegrable (energyDensity parameter) volume first last)
    (hvariationTermMeasurable : AEStronglyMeasurable
      (fun time => inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve variation time)
        (curveVelocity (I := I) curve time)) (volume.restrict (uIoc first last)))
    (hlipschitz : ∀ᵐ time ∂volume, time ∈ uIoc first last →
      LipschitzOnWith (Real.nnabs (bound time))
        (fun current => energyDensity current time) neighborhood)
    (hboundIntegrable : IntervalIntegrable bound volume first last)
    (henergyDensityDerivative : ∀ᵐ time ∂volume, time ∈ uIoc first last →
      HasDerivAt (fun current => energyDensity current time)
        (inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve variation time)
          (curveVelocity (I := I) curve time)) parameter) :
    HasDerivAt
      (fun current => ∫ time in first..last, energyDensity current time)
      (inner ℝ (variation last) (curveVelocity (I := I) curve last) -
        inner ℝ (variation first) (curveVelocity (I := I) curve first) -
          ∫ time in first..last, inner ℝ (variation time)
            (covariantDerivativeAlong (I := I) (M := M) curve
              (curveVelocity (I := I) curve) time)) parameter := by
  have henergyDerivative := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    hneighborhood henergyMeasurable henergyIntegrable hvariationTermMeasurable
      hlipschitz hboundIntegrable henergyDensityDerivative
  exact firstVariation_of_integral_derivative
    (I := I) (M := M) curve variation hfirstLast hcurve hposition hvariation hvelocity
      henergyDerivative.1 haccelerationTerm
      (fun current => ∫ time in first..last, energyDensity current time)
      henergyDerivative.2

theorem chartLocalFlow_firstVariation_of_dominated
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ} (hfirstLast : first ≤ last)
    (htimeWindow : Icc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1) :
    HasDerivAt
      (fun parameter => ∫ time in first..last,
        chartLocalFlowEnergyDensity
          (I := I) (M := M) p package.toChartLocalFlowPackage initial direction
            parameter time)
      (inner ℝ
          ((chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position last)
          (curveVelocity (I := I) curve last) -
        inner ℝ
          ((chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position first)
          (curveVelocity (I := I) curve first) -
        ∫ time in first..last, inner ℝ
          ((chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position time)
          (covariantDerivativeAlong (I := I) (M := M) curve
            (curveVelocity (I := I) curve) time)) 0 := by
  let variation := (chartLocalFlowVariationState
    (I := I) (M := M) p curve package initial direction).position
  have hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time := by
    intro time htime
    have htimeOpen := htimeWindow htime
    have hpositionP := chartLocalFlow_curveCoordinate_contDiffAt
      (I := I) (M := M) p curve package initial hinitial time htimeOpen hcoordinate
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      (curveDifferentiableAt_iff_inChart
        (I := I) p curve time hcurve (hsource time htimeOpen)).mpr
          (hpositionP.differentiableAt (by norm_num))
    exact (curveDifferentiableAt_iff_inChart
      (I := I) (curve time) curve time hcurve (mem_extChartAt_source (curve time))).mp
        hcurveDifferentiable
  have hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time := by
    intro time htime
    exact chartLocalFlow_curveVelocity_fieldAlongDifferentiableAt
      (I := I) (M := M) p curve package initial hinitial time
        (htimeWindow htime) hcurve hsource hcoordinate
  have hvariation : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve variation time := by
    intro time htime
    exact (chartLocalFlowVariationState_data_on
      (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
        hcurve hsource hcoordinate time (htimeWindow htime)).1
  have huIccWindow : uIcc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := by
    rw [uIcc_of_le hfirstLast]
    exact htimeWindow
  have haccelerationTerm := chartLocalFlow_accelerationTerm_intervalIntegrable
    (I := I) (M := M) p curve package initial hinitial direction
      huIccWindow hcurve hsource hcoordinate
  have hvariationTermMeasurable := chartLocalFlowVariationTerm_aestronglyMeasurable
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      huIccWindow hcurve hsource hcoordinate
  have henergyMeasurable := chartLocalFlowEnergyDensity_eventually_aestronglyMeasurable
    (I := I) (M := M) p package.toChartLocalFlowPackage initial hinitial direction
      huIccWindow
  have henergyIntegrable := chartLocalFlowEnergyDensity_zero_intervalIntegrable
    (I := I) (M := M) p package.toChartLocalFlowPackage initial hinitial direction
      huIccWindow
  obtain ⟨neighborhood, bound, hneighborhood, hlipschitz, hboundIntegrable⟩ :=
    chartLocalFlowEnergyDensity_uniformlyDominated
      (I := I) (M := M) p package initial hinitial direction huIccWindow
  have henergyDensityDerivative : ∀ᵐ time ∂volume, time ∈ uIoc first last →
      HasDerivAt
        (fun parameter => chartLocalFlowEnergyDensity
          (I := I) (M := M) p package.toChartLocalFlowPackage initial direction
            parameter time)
        (inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve variation time)
          (curveVelocity (I := I) curve time)) 0 := by
    filter_upwards [] with time htime
    have htimeIcc : time ∈ Icc first last := by
      rw [← uIcc_of_le hfirstLast]
      exact uIoc_subset_uIcc htime
    exact chartLocalFlowEnergyDensity_hasDerivAt_zero_intrinsic
      (I := I) (M := M) cov htor hmet p curve package initial hinitial direction time
        (htimeWindow htimeIcc) hcurve hsource hcoordinate
  exact firstVariation_of_dominated_energyDensity
    (I := I) (M := M) curve variation hfirstLast hcurve hposition hvariation hvelocity
      haccelerationTerm
      (chartLocalFlowEnergyDensity
        (I := I) (M := M) p package.toChartLocalFlowPackage initial direction)
      neighborhood (fun _ => bound) hneighborhood henergyMeasurable henergyIntegrable
      hvariationTermMeasurable hlipschitz hboundIntegrable henergyDensityDerivative

theorem chartLocalFlow_firstVariation_zero_of_fixedEndpoints
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ} (hfirstLast : first ≤ last)
    (htimeWindow : Icc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1)
    (hvariationFirst :
      (chartLocalFlowVariationState
        (I := I) (M := M) p curve package initial direction).position first = 0)
    (hvariationLast :
      (chartLocalFlowVariationState
        (I := I) (M := M) p curve package initial direction).position last = 0) :
    HasDerivAt
      (chartLocalFlowEnergy
        (I := I) (M := M) p package.toChartLocalFlowPackage
          initial direction first last) 0 0 := by
  have hfirstVariation := chartLocalFlow_firstVariation_of_dominated
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      hfirstLast htimeWindow hcurve hsource hcoordinate
  have haccelerationIntegral :
      (∫ time in first..last, inner ℝ
        ((chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position time)
        (covariantDerivativeAlong (I := I) (M := M) curve
          (curveVelocity (I := I) curve) time)) = 0 := by
    calc
      (∫ time in first..last, inner ℝ
        ((chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position time)
        (covariantDerivativeAlong (I := I) (M := M) curve
          (curveVelocity (I := I) curve) time)) =
          ∫ _time in first..last, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro time htime
        have htimeIcc : time ∈ Icc first last := by
          simpa only [uIcc_of_le hfirstLast] using htime
        change inner ℝ
          ((chartLocalFlowVariationState
            (I := I) (M := M) p curve package initial direction).position time)
          (covariantDerivativeAlong (I := I) (M := M) curve
            (curveVelocity (I := I) curve) time) = 0
        rw [chartLocalFlow_curveAcceleration_eq_zero
          (I := I) (M := M) p curve package initial hinitial time
            (htimeWindow htimeIcc) hcurve hsource hcoordinate]
        exact inner_zero_right _
      _ = 0 := intervalIntegral.integral_zero
  apply hfirstVariation.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv
  simp only [hvariationFirst, hvariationLast, inner_zero_left,
    haccelerationIntegral, sub_zero]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowVariationState_position_eq_zero_of_endpoint_fixed
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) (time : ℝ)
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hsource : curve time ∈ (extChartAt I p).source)
    (hfixed : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, time)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, time)).1)) :
    (chartLocalFlowVariationState
      (I := I) (M := M) p curve package initial direction).position time = 0 := by
  let lower := package.toChartLocalFlowPackage
  have haffine : HasDerivAt
      (fun parameter : ℝ => initial + parameter • direction) direction 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add initial
  have hflowAt : HasFDerivAt
      (fun nearby => lower.jointFlow (nearby, time))
      (lower.initialVariationAt I M p initial time)
      (initial + (0 : ℝ) • direction) := by
    simpa using lower.jointFlow_initial_hasFDerivAt I M p initial hinitial
      (⟨time, htime⟩ : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε))
  have hstatePath := hflowAt.comp_hasDerivAt 0 haffine
  have hpositionPath : HasDerivAt
      (fun parameter : ℝ => (lower.jointFlow (initial + parameter • direction, time)).1)
      (lower.initialVariationAt I M p initial time direction).1 0 := by
    have hcomp := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
      0 hstatePath
    have hderivative : HasDerivAt
        (fun parameter : ℝ =>
          (ContinuousLinearMap.fst ℝ E E)
            (lower.jointFlow (initial + parameter • direction, time)))
        ((ContinuousLinearMap.fst ℝ E E)
          (lower.initialVariationAt I M p initial time direction)) 0 := by
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hderivative
  have hpositionPathZero : HasDerivAt
      (fun parameter : ℝ => (lower.jointFlow (initial + parameter • direction, time)).1)
      0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (lower.jointFlow (initial, time)).1)
      |>.congr_of_eventuallyEq hfixed
  have hvariationZero :
      (lower.initialVariationAt I M p initial time direction).1 = 0 :=
    hpositionPath.unique hpositionPathZero
  change Submission.GeodesicODE.modelToTangent I p (curve time)
    (lower.initialVariationAt I M p initial time direction).1 = 0
  rw [hvariationZero]
  exact modelToTangent_zero (I := I) p (curve time)
    (by simpa [extChartAt_source] using hsource)

theorem chartLocalFlow_firstVariation_zero_of_endpoints_fixed_near
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ} (hfirstLast : first ≤ last)
    (htimeWindow : Icc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1)
    (hfixedFirst : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, first)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, first)).1))
    (hfixedLast : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, last)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, last)).1)) :
    HasDerivAt
      (chartLocalFlowEnergy
        (I := I) (M := M) p package.toChartLocalFlowPackage
          initial direction first last) 0 0 := by
  have hfirstTime := htimeWindow ⟨le_rfl, hfirstLast⟩
  have hlastTime := htimeWindow ⟨hfirstLast, le_rfl⟩
  apply chartLocalFlow_firstVariation_zero_of_fixedEndpoints
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      hfirstLast htimeWindow hcurve hsource hcoordinate
  · exact chartLocalFlowVariationState_position_eq_zero_of_endpoint_fixed
      (I := I) (M := M) p curve package initial hinitial direction first
        hfirstTime (hsource first hfirstTime) hfixedFirst
  · exact chartLocalFlowVariationState_position_eq_zero_of_endpoint_fixed
      (I := I) (M := M) p curve package initial hinitial direction last
        hlastTime (hsource last hlastTime) hfixedLast

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlow_endpoint_fixed_near_shift
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (time current : ℝ)
    (hfixed : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, time)).1) =ᶠ[𝓝 current]
        (fun _ => (package.jointFlow (initial, time)).1)) :
    (fun parameter =>
      (package.jointFlow
        (initial + current • direction + parameter • direction, time)).1) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => (package.jointFlow (initial + current • direction, time)).1) := by
  have hderivative : HasDerivAt (fun parameter : ℝ => current + parameter) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add current
  have htranslate : Filter.Tendsto (fun parameter : ℝ => current + parameter)
      (𝓝 (0 : ℝ)) (𝓝 (current + 0)) := hderivative.continuousAt
  rw [add_zero] at htranslate
  have hpull := hfixed.comp_tendsto htranslate
  have hcurrent := hfixed.eq_of_nhds
  filter_upwards [hpull] with parameter hparameter
  dsimp only [Function.comp_apply] at hparameter
  rw [show initial + current • direction + parameter • direction =
      initial + (current + parameter) • direction by
    rw [add_smul]
    abel]
  exact hparameter.trans hcurrent.symm

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowEnergy_shift_sub
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial direction : E × E) (first last current parameter : ℝ) :
    chartLocalFlowEnergy
        (I := I) (M := M) p package initial direction first last parameter =
      chartLocalFlowEnergy
        (I := I) (M := M) p package (initial + current • direction) direction
          first last (parameter - current) := by
  have hstate : initial + current • direction + (parameter - current) • direction =
      initial + parameter • direction := by
    module
  simp only [chartLocalFlowEnergy, chartLocalFlowEnergyDensity, hstate]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_norm_isBoundedUnder_nhdsGT_of_differentiableAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (source : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve source) curve) source)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source) (fun time => ‖field time‖) := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve source :=
    ⟨hcurve.continuousAt, curve source, mem_extChartAt_source (curve source), hposition⟩
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve source) curve field source hcurve
      (mem_extChartAt_source (curve source)) hcurveDifferentiable).mp hfield
  have hinnerDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve field field source hcurve.continuousAt hposition
      hfieldCoordinate hfieldCoordinate
  have hinnerTendsto : Filter.Tendsto
      (fun time => inner ℝ (field time) (field time))
      (𝓝 source) (𝓝 (inner ℝ (field source) (field source))) :=
    hinnerDifferentiable.continuousAt
  have hsqrt :=
    (Real.continuous_sqrt.tendsto (inner ℝ (field source) (field source))).comp
      hinnerTendsto
  rw [← norm_eq_sqrt_real_inner (field source)] at hsqrt
  have hnormAt : Filter.Tendsto (fun time => ‖field time‖)
      (𝓝 source) (𝓝 ‖field source‖) := by
    have hsqrt' : Filter.Tendsto
        (fun time => √(inner ℝ (field time) (field time)))
        (𝓝 source) (𝓝 ‖field source‖) :=
      hsqrt.congr' (Filter.Eventually.of_forall fun _ => rfl)
    simpa only [norm_eq_sqrt_real_inner] using hsqrt'
  exact (hnormAt.mono_left inf_le_left).isBoundedUnder_le

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_inner_tendsto_zero_nhdsGT_of_bounded
    (curve : ℝ → M) (field partner : FieldAlong (I := I) curve) (source : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve source) curve) source)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (hpartnerBounded : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => ‖partner time‖)) :
    Filter.Tendsto (fun time => inner ℝ (field time) (partner time))
      (𝓝[>] source) (𝓝 0) := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve source :=
    ⟨hcurve.continuousAt, curve source, mem_extChartAt_source (curve source), hposition⟩
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve source) curve field source hcurve
      (mem_extChartAt_source (curve source)) hcurveDifferentiable).mp hfield
  have hinnerDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve field field source hcurve.continuousAt hposition
      hfieldCoordinate hfieldCoordinate
  have hinnerTendsto : Filter.Tendsto
      (fun time => inner ℝ (field time) (field time))
      (𝓝 source) (𝓝 0) := by
    have hinnerContinuous := hinnerDifferentiable.continuousAt
    change Filter.Tendsto (fun time => inner ℝ (field time) (field time))
      (𝓝 source) (𝓝 (inner ℝ (field source) (field source))) at hinnerContinuous
    rw [hfieldSource, inner_zero_left] at hinnerContinuous
    exact hinnerContinuous
  have hfieldNormAt : Filter.Tendsto (fun time => ‖field time‖)
      (𝓝 source) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinnerTendsto
    rw [Real.sqrt_zero] at hsqrt
    have hsqrt' : Filter.Tendsto
        (fun time => √(inner ℝ (field time) (field time)))
        (𝓝 source) (𝓝 0) :=
      hsqrt.congr' (Filter.Eventually.of_forall fun _ => rfl)
    simpa only [norm_eq_sqrt_real_inner] using hsqrt'
  have hfieldNorm : Filter.Tendsto (fun time => ‖field time‖)
      (𝓝[>] source) (𝓝 0) := hfieldNormAt.mono_left inf_le_left
  have hpartnerNormBounded : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => ‖‖partner time‖‖) := by
    simpa only [Real.norm_eq_abs, abs_norm] using hpartnerBounded
  have hproduct : Filter.Tendsto
      (fun time => ‖field time‖ * ‖partner time‖)
      (𝓝[>] source) (𝓝 0) :=
    hfieldNorm.zero_mul_isBoundedUnder_le hpartnerNormBounded
  have habsolute : Filter.Tendsto
      (fun time => |inner ℝ (field time) (partner time)|)
      (𝓝[>] source) (𝓝 0) :=
    squeeze_zero (fun time => abs_nonneg _)
      (fun time => abs_real_inner_le_norm (field time) (partner time)) hproduct
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habsolute

noncomputable def indexFormIntegrand
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (firstField secondField : FieldAlong (I := I) curve) (time : ℝ) : ℝ :=
  inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) curve firstField time)
      (covariantDerivativeAlong (I := I) (M := M) curve secondField time) -
    inner ℝ
      (curvatureAt (I := I) cov htor (curve time) (firstField time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time))
      (secondField time)

noncomputable def indexForm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (firstField secondField : FieldAlong (I := I) curve) : ℝ :=
  ∫ time in first..last,
    indexFormIntegrand (I := I) (M := M) cov htor curve firstField secondField time

noncomputable def IndexFormIntegrable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (firstField secondField : FieldAlong (I := I) curve) : Prop :=
  IntervalIntegrable
    (indexFormIntegrand (I := I) (M := M) cov htor curve firstField secondField)
    volume first last

omit [I.Boundaryless] in
theorem indexForm_tendsto_left_nhdsGT
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) {source last : ℝ}
    (hsourceLast : source < last)
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last field field) :
    Filter.Tendsto
      (fun first => indexForm
        (I := I) (M := M) cov htor curve first last field field)
      (𝓝[>] source)
      (𝓝 (indexForm
        (I := I) (M := M) cov htor curve source last field field)) := by
  let density := indexFormIntegrand
    (I := I) (M := M) cov htor curve field field
  have hcontinuous : ContinuousOn
      (fun first => ∫ time in first..last, density time) [[source, last]] := by
    have hprimitive := intervalIntegral.continuousOn_primitive_interval'
      hintegrable right_mem_uIcc
    convert hprimitive.neg using 1
    funext first
    exact intervalIntegral.integral_symm last first
  rw [← nhdsWithin_Ioc_eq_nhdsGT hsourceLast]
  exact (hcontinuous source left_mem_uIcc).mono_left
    (nhdsWithin_mono source
      ((Ioc_subset_Icc_self : Ioc source last ⊆ Icc source last).trans
        Icc_subset_uIcc))

omit [I.Boundaryless] in
theorem indexForm_nonnegative_of_tendsto_left_boundary
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) {source last : ℝ}
    (hsourceLast : source < last)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last field field)
    (boundary square : ℝ → ℝ)
    (hboundary : Filter.Tendsto boundary (𝓝[>] source) (𝓝 0))
    (hsquareNonnegative : ∀ first ∈ Ioc source last, 0 ≤ square first)
    (hidentity : ∀ first ∈ Ioc source last,
      indexForm (I := I) (M := M) cov htor curve first last field field =
        square first - boundary first) :
    0 ≤ indexForm
      (I := I) (M := M) cov htor curve source last field field := by
  have hindex := indexForm_tendsto_left_nhdsGT
    (I := I) (M := M) cov htor curve field hsourceLast hindexIntegrable
  have hsum := hindex.add hboundary
  have hnonnegative : ∀ᶠ first in 𝓝[>] source,
      0 ≤ indexForm
          (I := I) (M := M) cov htor curve first last field field +
        boundary first := by
    filter_upwards [Ioc_mem_nhdsGT hsourceLast] with first hfirst
    rw [hidentity first hfirst, sub_add_cancel]
    exact hsquareNonnegative first hfirst
  simpa only [add_zero] using ge_of_tendsto hsum hnonnegative

theorem indexForm_nonnegative_of_bounded_left_boundary
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field partner : FieldAlong (I := I) curve) {source last : ℝ}
    (hsourceLast : source < last)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve source) curve) source)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (hpartnerBounded : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => ‖partner time‖))
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last field field)
    (square : ℝ → ℝ)
    (hsquareNonnegative : ∀ first ∈ Ioc source last, 0 ≤ square first)
    (hidentity : ∀ first ∈ Ioc source last,
      indexForm (I := I) (M := M) cov htor curve first last field field =
        square first - inner ℝ (field first) (partner first)) :
    0 ≤ indexForm
      (I := I) (M := M) cov htor curve source last field field := by
  apply indexForm_nonnegative_of_tendsto_left_boundary
    (I := I) (M := M) cov htor curve field hsourceLast hindexIntegrable
      (fun first => inner ℝ (field first) (partner first)) square
  · exact fieldAlong_inner_tendsto_zero_nhdsGT_of_bounded
      (I := I) (M := M) curve field partner source hcurve hposition hfield
        hfieldSource hpartnerBounded
  · exact hsquareNonnegative
  · exact hidentity

theorem curvatureAt_velocity_pairing_symm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (x : M) (velocity first second : TangentSpace I x) :
    inner ℝ (curvatureAt (I := I) cov htor x first velocity velocity) second =
      inner ℝ (curvatureAt (I := I) cov htor x second velocity velocity) first := by
  calc
    inner ℝ (curvatureAt (I := I) cov htor x first velocity velocity) second =
        inner ℝ (curvatureAt (I := I) cov htor x velocity second first) velocity :=
      curvatureAt_pair_symm (I := I) cov htor hmet x first velocity velocity second
    _ = -inner ℝ (curvatureAt (I := I) cov htor x second velocity first) velocity := by
      rw [curvatureAt_swap (I := I) cov htor]
      simp only [inner_neg_left]
    _ = inner ℝ first
        (curvatureAt (I := I) cov htor x second velocity velocity) := by
      rw [curvatureAt_inner_skew (I := I) cov htor hmet]
      simp only [neg_neg]
    _ = inner ℝ
        (curvatureAt (I := I) cov htor x second velocity velocity) first :=
      real_inner_comm _ _

noncomputable def jacobiWronskian
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ) : ℝ :=
  inner ℝ (first time)
      (covariantDerivativeAlong (I := I) (M := M) curve second time) -
    inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) curve first time) (second time)

theorem jacobiWronskian_hasDerivAt_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve)
    (times : Set ℝ) (time : ℝ) (htime : time ∈ times)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve first times)
    (hsecond : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve second times) :
    HasDerivAt (jacobiWronskian (I := I) (M := M) curve first second) 0 time := by
  let firstDerivative : FieldAlong (I := I) curve := fun current =>
    covariantDerivativeAlong (I := I) (M := M) curve first current
  let secondDerivative : FieldAlong (I := I) curve := fun current =>
    covariantDerivativeAlong (I := I) (M := M) curve second current
  let firstPairing : ℝ → ℝ := fun current =>
    inner ℝ (first current) (secondDerivative current)
  let secondPairing : ℝ → ℝ := fun current =>
    inner ℝ (firstDerivative current) (second current)
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time), hposition⟩
  have hfirstAt := hfirst.2 time htime
  have hsecondAt := hsecond.2 time htime
  have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve first time hcurve
      (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hfirstAt.1.1
  have hfirstDerivativeCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve firstDerivative time hcurve
      (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hfirstAt.1.2
  have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve second time hcurve
      (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hsecondAt.1.1
  have hsecondDerivativeCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve secondDerivative time hcurve
      (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hsecondAt.1.2
  have hfirstPairingDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve first secondDerivative time hcurve.continuousAt
      hposition hfirstCoordinate hsecondDerivativeCoordinate
  have hfirstPairingDerivative := covariantDerivativeAlong_metric
    (I := I) (M := M) curve first secondDerivative time hcurve.continuousAt
      hposition hfirstCoordinate hsecondDerivativeCoordinate
  have hfirstPairing : HasDerivAt firstPairing
      (inner ℝ (firstDerivative time) (secondDerivative time) +
        inner ℝ (first time)
          (covariantDerivativeAlong (I := I) (M := M) curve secondDerivative time)) time :=
    hfirstPairingDifferentiable.hasDerivAt.congr_deriv hfirstPairingDerivative
  have hsecondPairingDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve firstDerivative second time hcurve.continuousAt
      hposition hfirstDerivativeCoordinate hsecondCoordinate
  have hsecondPairingDerivative := covariantDerivativeAlong_metric
    (I := I) (M := M) curve firstDerivative second time hcurve.continuousAt
      hposition hfirstDerivativeCoordinate hsecondCoordinate
  have hsecondPairing : HasDerivAt secondPairing
      (inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve firstDerivative time)
          (second time) +
        inner ℝ (firstDerivative time) (secondDerivative time)) time :=
    hsecondPairingDifferentiable.hasDerivAt.congr_deriv hsecondPairingDerivative
  have hfirstSecond :
      covariantDerivativeAlong (I := I) (M := M) curve firstDerivative time =
        -curvatureAt (I := I) cov htor (curve time) (first time)
          (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) :=
    eq_neg_of_add_eq_zero_left hfirstAt.2
  have hsecondSecond :
      covariantDerivativeAlong (I := I) (M := M) curve secondDerivative time =
        -curvatureAt (I := I) cov htor (curve time) (second time)
          (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) :=
    eq_neg_of_add_eq_zero_left hsecondAt.2
  have hcurvature := curvatureAt_velocity_pairing_symm
    (I := I) cov htor hmet (curve time) (curveVelocity (I := I) curve time)
      (first time) (second time)
  unfold jacobiWronskian
  change HasDerivAt (fun current => firstPairing current - secondPairing current) 0 time
  apply (hfirstPairing.sub hsecondPairing).congr_deriv
  rw [hfirstSecond, hsecondSecond, inner_neg_left, inner_neg_right]
  rw [← real_inner_comm (first time)
    (curvatureAt (I := I) cov htor (curve time) (second time)
      (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time))]
  rw [← hcurvature]
  ring

theorem jacobiWronskian_last_eq_first
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve firstField (Icc first last))
    (hsecond : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve secondField (Icc first last)) :
    jacobiWronskian (I := I) (M := M) curve firstField secondField last =
      jacobiWronskian (I := I) (M := M) curve firstField secondField first := by
  have hderivative (time : ℝ) (htime : time ∈ Icc first last) :=
    jacobiWronskian_hasDerivAt_zero
      (I := I) (M := M) cov htor hmet curve firstField secondField
        (Icc first last) time htime hcurve (hposition time htime) hfirst hsecond
  have hcontinuous : ContinuousOn
      (jacobiWronskian (I := I) (M := M) curve firstField secondField)
      (Icc first last) :=
    fun time htime => (hderivative time htime).continuousAt.continuousWithinAt
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hfirstLast hcontinuous
      (fun time htime => hderivative time ⟨htime.1.le, htime.2.le⟩)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => (0 : ℝ)) volume first last)
  apply sub_eq_zero.mp
  simpa only [intervalIntegral.integral_zero] using hfundamental.symm

theorem jacobiWronskian_eq_zero_of_first_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve firstField (Icc first last))
    (hsecond : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve secondField (Icc first last))
    (hfirstZero : firstField first = 0) (hsecondZero : secondField first = 0) :
    jacobiWronskian (I := I) (M := M) curve firstField secondField last = 0 := by
  rw [jacobiWronskian_last_eq_first
    (I := I) (M := M) cov htor hmet curve firstField secondField hfirstLast
      hcurve hposition hfirst hsecond]
  simp only [jacobiWronskian, hfirstZero, hsecondZero, inner_zero_left,
    inner_zero_right, sub_self]

theorem jacobiWronskian_eq_zero_on_of_first_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ}
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve firstField (Icc first last))
    (hsecond : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve secondField (Icc first last))
    (hfirstZero : firstField first = 0) (hsecondZero : secondField first = 0)
    (time : ℝ) (htime : time ∈ Icc first last) :
    jacobiWronskian (I := I) (M := M) curve firstField secondField time = 0 := by
  have hsub : Icc first time ⊆ Icc first last := by
    intro current hcurrent
    exact ⟨hcurrent.1, hcurrent.2.trans htime.2⟩
  apply jacobiWronskian_eq_zero_of_first_eq_zero
    (I := I) (M := M) cov htor hmet curve firstField secondField htime.1
      hcurve (fun current hcurrent => hposition current (hsub hcurrent))
      ⟨hfirst.1, fun current hcurrent => hfirst.2 current (hsub hcurrent)⟩
      ⟨hsecond.1, fun current hcurrent => hsecond.2 current (hsub hcurrent)⟩
      hfirstZero hsecondZero

noncomputable def jacobiCombination
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ) :
    FieldAlong (I := I) curve :=
  fun time => ∑ index ∈ indices, coefficients index time • fields index time

noncomputable def jacobiCombinationCoefficientDerivative
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ) :
    FieldAlong (I := I) curve :=
  fun time => ∑ index ∈ indices, deriv (coefficients index) time • fields index time

noncomputable def jacobiCombinationDerivativePart
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ) :
    FieldAlong (I := I) curve :=
  fun time => ∑ index ∈ indices, coefficients index time •
    covariantDerivativeAlong (I := I) (M := M) curve (fields index) time

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem jacobiCombinationDerivativePart_norm_isBoundedUnder
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (filter : Filter ℝ) [filter.NeBot]
    (hcoefficients : ∀ index ∈ indices,
      Filter.IsBoundedUnder (· ≤ ·) filter
        (fun time => |coefficients index time|))
    (hderivatives : ∀ index ∈ indices,
      Filter.IsBoundedUnder (· ≤ ·) filter
        (fun time => ‖covariantDerivativeAlong
          (I := I) (M := M) curve (fields index) time‖)) :
    Filter.IsBoundedUnder (· ≤ ·) filter
      (fun time => ‖jacobiCombinationDerivativePart
        (I := I) (M := M) indices curve fields coefficients time‖) := by
  let boundTerm : ι → ℝ → ℝ := fun index time =>
    |coefficients index time| *
      ‖covariantDerivativeAlong (I := I) (M := M) curve (fields index) time‖
  have hterm : ∀ index ∈ indices,
      Filter.IsBoundedUnder (· ≤ ·) filter (boundTerm index) := by
    intro index hindex
    apply Filter.isBoundedUnder_le_mul_of_nonneg
    · exact (Filter.Eventually.of_forall fun time =>
        abs_nonneg (coefficients index time)).frequently
    · exact hcoefficients index hindex
    · exact Filter.Eventually.of_forall fun time =>
        norm_nonneg (covariantDerivativeAlong
          (I := I) (M := M) curve (fields index) time)
    · exact hderivatives index hindex
  have hsum : Filter.IsBoundedUnder (· ≤ ·) filter
      (∑ index ∈ indices, boundTerm index) :=
    Filter.isBoundedUnder_le_sum indices hterm
  apply hsum.mono_le
  exact Filter.Eventually.of_forall fun time => by
    simp only [Finset.sum_apply]
    change ‖jacobiCombinationDerivativePart
      (I := I) (M := M) indices curve fields coefficients time‖ ≤
        ∑ index ∈ indices, boundTerm index time
    simpa only [jacobiCombinationDerivativePart, boundTerm, norm_smul,
      Real.norm_eq_abs] using
        (norm_sum_le indices (fun index => coefficients index time •
          covariantDerivativeAlong (I := I) (M := M) curve (fields index) time))

theorem zeroInitialJacobiBasisField_covariantDerivative_norm_isBoundedUnder
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (index : Fin (Module.finrank ℝ E)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => ‖covariantDerivativeAlong (I := I) (M := M) curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition index)
        time‖) := by
  have hfield := zeroInitialJacobiBasisField_isJacobiField
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition index
  exact fieldAlong_norm_isBoundedUnder_nhdsGT_of_differentiableAt
    (I := I) (M := M) curve
      (fun time => covariantDerivativeAlong (I := I) (M := M) curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition index)
        time)
      source hcurve ((hposition source).differentiableAt (by norm_num))
        ((hfield.2 source (Set.mem_univ source)).1.2)

theorem zeroInitialJacobiDerivativePart_norm_isBoundedUnder_of_coordinates
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (times : Set ℝ)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hcoordinates : ∀ index : Fin (Module.finrank ℝ E),
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
        (fun time => |zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field index time|)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => ‖jacobiCombinationDerivativePart
        (I := I) (M := M) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time‖) := by
  apply jacobiCombinationDerivativePart_norm_isBoundedUnder
    (I := I) (M := M) Finset.univ curve
      (zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition)
      (zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field)
      (𝓝[>] source)
  · intro index _
    exact hcoordinates index
  · intro index _
    exact zeroInitialJacobiBasisField_covariantDerivative_norm_isBoundedUnder
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition index

theorem zeroInitialJacobiDerivativePart_norm_isBoundedUnder
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (times : Set ℝ)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (htimes : times ∈ 𝓝[>] source) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun time => ‖jacobiCombinationDerivativePart
        (I := I) (M := M) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time‖) := by
  apply zeroInitialJacobiDerivativePart_norm_isBoundedUnder_of_coordinates
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      times hinjective field
  intro index
  exact zeroInitialJacobiCoordinatesOn_abs_isBoundedUnder_nhdsGT
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      times hinjective field hfield hfieldSource htimes index

noncomputable def jacobiCombinationCross
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ) :
    FieldAlong (I := I) curve :=
  fun time => ∑ index ∈ indices, deriv (coefficients index) time •
    covariantDerivativeAlong (I := I) (M := M) curve (fields index) time

theorem jacobiCombination_zeroInitialJacobiCoordinatesOn_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ) (times : Set ℝ) (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve) (time : ℝ) (htime : time ∈ times) :
    jacobiCombination (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field) time =
      field time := by
  change (∑ index,
    zeroInitialJacobiCoordinatesOn
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index time •
      zeroInitialJacobiBasisField
        (I := I) (M := M) cov htor hmet curve source hcurve hposition index time) =
    field time
  exact sum_zeroInitialJacobiCoordinatesOn
    (I := I) (M := M) cov htor hmet curve source times hcurve hposition
      hinjective field time htime

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem jacobiCombination_eq_zero_of_fields_eq_zero
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hfields : ∀ index ∈ indices, fields index time = 0) :
    jacobiCombination (I := I) indices curve fields coefficients time = 0 := by
  classical
  unfold jacobiCombination
  apply Finset.sum_eq_zero
  intro index hindex
  rw [hfields index hindex, smul_zero]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem jacobiCombination_fieldAlongDifferentiableAt
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongDifferentiableAt (I := I) curve (fields index) time)
    (hcoefficients : ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time) :
    FieldAlongDifferentiableAt (I := I) curve
      (jacobiCombination (I := I) indices curve fields coefficients) time := by
  apply fieldAlongDifferentiableAt_finset_sum
    (I := I) indices curve
      (fun index time => coefficients index time • fields index time)
      time hcurve hcurveDifferentiable
  intro index hindex
  exact fieldAlongDifferentiableAt_smul
    (I := I) curve (fields index) (coefficients index) time hcurve
      hcurveDifferentiable (hfields index hindex) (hcoefficients index hindex)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem jacobiCombinationDerivativePart_fieldAlongDifferentiableAt
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve (fields index) time)
    (hcoefficients : ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time) :
    FieldAlongDifferentiableAt (I := I) curve
      (jacobiCombinationDerivativePart
        (I := I) (M := M) indices curve fields coefficients) time := by
  change FieldAlongDifferentiableAt (I := I) curve
    (jacobiCombination (I := I) indices curve
      (fun index current => covariantDerivativeAlong
        (I := I) (M := M) curve (fields index) current) coefficients) time
  exact jacobiCombination_fieldAlongDifferentiableAt
    (I := I) indices curve
      (fun index current => covariantDerivativeAlong
        (I := I) (M := M) curve (fields index) current)
      coefficients time hcurve hcurveDifferentiable
      (fun index hindex => (hfields index hindex).2) hcoefficients

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem jacobiCombination_covariantDerivative
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongDifferentiableAt (I := I) curve (fields index) time)
    (hcoefficients : ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (jacobiCombination (I := I) indices curve fields coefficients) time =
      jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time +
        jacobiCombinationDerivativePart
          (I := I) (M := M) indices curve fields coefficients time := by
  let scaled : ι → FieldAlong (I := I) curve := fun index current =>
    coefficients index current • fields index current
  have hscaled : ∀ index ∈ indices,
      FieldAlongDifferentiableAt (I := I) curve (scaled index) time := by
    intro index hindex
    exact fieldAlongDifferentiableAt_smul
      (I := I) curve (fields index) (coefficients index) time hcurve
        hcurveDifferentiable (hfields index hindex) (hcoefficients index hindex)
  calc
    covariantDerivativeAlong (I := I) (M := M) curve
        (jacobiCombination (I := I) indices curve fields coefficients) time =
        ∑ index ∈ indices,
          covariantDerivativeAlong (I := I) (M := M) curve (scaled index) time := by
      exact covariantDerivativeAlong_finset_sum
        (I := I) (M := M) indices curve scaled time hcurve hcurveDifferentiable hscaled
    _ = ∑ index ∈ indices,
        (deriv (coefficients index) time • fields index time +
          coefficients index time •
            covariantDerivativeAlong (I := I) (M := M) curve (fields index) time) := by
      apply Finset.sum_congr rfl
      intro index hindex
      exact covariantDerivativeAlong_smul
        (I := I) (M := M) curve (fields index) (coefficients index) time
          hcurve.continuousAt
          ((fieldAlongDifferentiableAt_iff_inChart
            (I := I) (curve time) curve (fields index) time hcurve
              (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
                (hfields index hindex))
          (hcoefficients index hindex)
    _ = _ := by
      simp only [Finset.sum_add_distrib, jacobiCombinationCoefficientDerivative,
        jacobiCombinationDerivativePart]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem jacobiCombinationDerivativePart_covariantDerivative
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongDifferentiableAt (I := I) curve
        (fun current => covariantDerivativeAlong
          (I := I) (M := M) curve (fields index) current) time)
    (hcoefficients : ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (jacobiCombinationDerivativePart
          (I := I) (M := M) indices curve fields coefficients) time =
      jacobiCombinationCross
          (I := I) (M := M) indices curve fields coefficients time +
        ∑ index ∈ indices, coefficients index time •
          covariantDerivativeAlong (I := I) (M := M) curve
            (fun current => covariantDerivativeAlong
              (I := I) (M := M) curve (fields index) current) time := by
  change covariantDerivativeAlong (I := I) (M := M) curve
      (jacobiCombination (I := I) indices curve
        (fun index current => covariantDerivativeAlong
          (I := I) (M := M) curve (fields index) current) coefficients) time =
    jacobiCombinationCoefficientDerivative (I := I) indices curve
        (fun index current => covariantDerivativeAlong
          (I := I) (M := M) curve (fields index) current) coefficients time +
      jacobiCombinationDerivativePart (I := I) (M := M) indices curve
        (fun index current => covariantDerivativeAlong
          (I := I) (M := M) curve (fields index) current) coefficients time
  exact jacobiCombination_covariantDerivative
    (I := I) (M := M) indices curve
      (fun index current => covariantDerivativeAlong
        (I := I) (M := M) curve (fields index) current)
      coefficients time hcurve hcurveDifferentiable hfields hcoefficients

theorem jacobiCombinationDerivativePart_covariantDerivative_of_jacobi
    {ι : Type*} (indices : Finset ι)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfields : ∀ index ∈ indices,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve (fields index) time ∧
        covariantDerivativeAlong (I := I) (M := M) curve
            (fun current => covariantDerivativeAlong
              (I := I) (M := M) curve (fields index) current) time +
          curvatureAt (I := I) cov htor (curve time) (fields index time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) = 0)
    (hcoefficients : ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (jacobiCombinationDerivativePart
          (I := I) (M := M) indices curve fields coefficients) time =
      jacobiCombinationCross
          (I := I) (M := M) indices curve fields coefficients time -
        curvatureAt (I := I) cov htor (curve time)
          (jacobiCombination (I := I) indices curve fields coefficients time)
          (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) := by
  have hraw := jacobiCombinationDerivativePart_covariantDerivative
    (I := I) (M := M) indices curve fields coefficients time hcurve
      hcurveDifferentiable (fun index hindex => (hfields index hindex).1.2)
      hcoefficients
  have hsecond :
      (∑ index ∈ indices, coefficients index time •
        covariantDerivativeAlong (I := I) (M := M) curve
          (fun current => covariantDerivativeAlong
            (I := I) (M := M) curve (fields index) current) time) =
      -curvatureAt (I := I) cov htor (curve time)
        (jacobiCombination (I := I) indices curve fields coefficients time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) := by
    calc
      (∑ index ∈ indices, coefficients index time •
          covariantDerivativeAlong (I := I) (M := M) curve
            (fun current => covariantDerivativeAlong
              (I := I) (M := M) curve (fields index) current) time) =
          ∑ index ∈ indices, coefficients index time •
            (-curvatureAt (I := I) cov htor (curve time) (fields index time)
              (curveVelocity (I := I) curve time)
              (curveVelocity (I := I) curve time)) := by
        apply Finset.sum_congr rfl
        intro index hindex
        rw [eq_neg_of_add_eq_zero_left (hfields index hindex).2]
      _ = _ := by
        simp only [jacobiCombination, map_sum, map_smul, smul_neg,
          Finset.sum_neg_distrib, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hraw, hsecond, sub_eq_add_neg]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem jacobiCombination_inner_cross_eq
    {ι : Type*} (indices : Finset ι) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ)
    (hwronskian : ∀ first ∈ indices, ∀ second ∈ indices,
      jacobiWronskian (I := I) (M := M) curve
        (fields first) (fields second) time = 0) :
    inner ℝ (jacobiCombination (I := I) indices curve fields coefficients time)
        (jacobiCombinationCross
          (I := I) (M := M) indices curve fields coefficients time) =
      inner ℝ
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time)
        (jacobiCombinationDerivativePart
          (I := I) (M := M) indices curve fields coefficients time) := by
  classical
  unfold jacobiCombination jacobiCombinationCross
    jacobiCombinationCoefficientDerivative jacobiCombinationDerivativePart
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  calc
    (∑ first ∈ indices, ∑ second ∈ indices,
        deriv (coefficients first) time *
          (coefficients second time *
            inner ℝ (fields second time)
              (covariantDerivativeAlong
                (I := I) (M := M) curve (fields first) time))) =
      ∑ first ∈ indices, ∑ second ∈ indices,
        deriv (coefficients first) time *
          (coefficients second time *
            inner ℝ (fields first time)
              (covariantDerivativeAlong
                (I := I) (M := M) curve (fields second) time)) := by
      apply Finset.sum_congr rfl
      intro first hfirst
      apply Finset.sum_congr rfl
      intro second hsecond
      have hw := hwronskian first hfirst second hsecond
      have hinner : inner ℝ (fields first time)
            (covariantDerivativeAlong (I := I) (M := M) curve (fields second) time) =
          inner ℝ (fields second time)
            (covariantDerivativeAlong (I := I) (M := M) curve (fields first) time) := by
        apply (sub_eq_zero.mp hw).trans
        exact real_inner_comm _ _
      rw [hinner]
    _ = ∑ first ∈ indices, ∑ second ∈ indices,
        coefficients first time *
          (deriv (coefficients second) time *
            inner ℝ (fields second time)
              (covariantDerivativeAlong
                (I := I) (M := M) curve (fields first) time)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      ring

noncomputable def IsIndexSquareDataAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (remainder coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    (time : ℝ) : Prop :=
  covariantDerivativeAlong (I := I) (M := M) curve remainder time =
      coefficientDerivative time + jacobiPart time ∧
    covariantDerivativeAlong (I := I) (M := M) curve jacobiPart time =
      cross time - curvatureAt (I := I) cov htor (curve time) (remainder time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) ∧
    inner ℝ (remainder time) (cross time) =
      inner ℝ (coefficientDerivative time) (jacobiPart time)

omit [I.Boundaryless] in
theorem IsIndexSquareDataAt.congr_remainder
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (first second coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    (time : ℝ)
    (hdata : IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve first coefficientDerivative
        jacobiPart cross time)
    (hfields : first =ᶠ[𝓝 time] second) :
    IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve second coefficientDerivative
        jacobiPart cross time := by
  have hvalue : first time = second time := hfields.self_of_nhds
  have hderivative := covariantDerivativeAlong_congr_of_eventuallyEq
    (I := I) (M := M) curve first second time hfields
  refine ⟨?_, ?_, ?_⟩
  · rw [← hderivative]
    exact hdata.1
  · rw [← hvalue]
    exact hdata.2.1
  · rw [← hvalue]
    exact hdata.2.2

theorem jacobiCombination_isIndexSquareDataAt
    {ι : Type*} (indices : Finset ι)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    (time : ℝ) (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfields : ∀ index ∈ indices,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve (fields index) time ∧
        covariantDerivativeAlong (I := I) (M := M) curve
            (fun current => covariantDerivativeAlong
              (I := I) (M := M) curve (fields index) current) time +
          curvatureAt (I := I) cov htor (curve time) (fields index time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) = 0)
    (hcoefficients : ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time)
    (hwronskian : ∀ first ∈ indices, ∀ second ∈ indices,
      jacobiWronskian (I := I) (M := M) curve
        (fields first) (fields second) time = 0) :
    IsIndexSquareDataAt (I := I) (M := M) cov htor curve
      (jacobiCombination (I := I) indices curve fields coefficients)
      (jacobiCombinationCoefficientDerivative
        (I := I) indices curve fields coefficients)
      (jacobiCombinationDerivativePart
        (I := I) (M := M) indices curve fields coefficients)
      (jacobiCombinationCross
        (I := I) (M := M) indices curve fields coefficients) time := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time), hposition⟩
  refine ⟨?_, ?_, ?_⟩
  · exact jacobiCombination_covariantDerivative
      (I := I) (M := M) indices curve fields coefficients time hcurve
        hcurveDifferentiable (fun index hindex => (hfields index hindex).1.1)
        hcoefficients
  · exact jacobiCombinationDerivativePart_covariantDerivative_of_jacobi
      (I := I) (M := M) indices cov htor curve fields coefficients time hcurve
        hcurveDifferentiable hfields hcoefficients
  · exact jacobiCombination_inner_cross_eq
      (I := I) (M := M) indices curve fields coefficients time hwronskian

theorem jacobiCombination_isIndexSquareDataAt_of_first_eq_zero
    {ι : Type*} (indices : Finset ι)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (fields : ι → FieldAlong (I := I) curve)
    (coefficients : ι → ℝ → ℝ) {first last : ℝ}
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfields : ∀ index ∈ indices,
      IsJacobiFieldOn (I := I) (M := M) cov htor curve
        (fields index) (Icc first last))
    (hfieldsFirst : ∀ index ∈ indices, fields index first = 0)
    (hcoefficients : ∀ time ∈ Icc first last, ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time)
    (time : ℝ) (htime : time ∈ Icc first last) :
    IsIndexSquareDataAt (I := I) (M := M) cov htor curve
      (jacobiCombination (I := I) indices curve fields coefficients)
      (jacobiCombinationCoefficientDerivative
        (I := I) indices curve fields coefficients)
      (jacobiCombinationDerivativePart
        (I := I) (M := M) indices curve fields coefficients)
      (jacobiCombinationCross
        (I := I) (M := M) indices curve fields coefficients) time := by
  apply jacobiCombination_isIndexSquareDataAt
    (I := I) (M := M) indices cov htor curve fields coefficients time hcurve
      (hposition time htime) (fun index hindex => (hfields index hindex).2 time htime)
      (hcoefficients time htime)
  intro firstIndex hfirstIndex secondIndex hsecondIndex
  exact jacobiWronskian_eq_zero_on_of_first_eq_zero
    (I := I) (M := M) cov htor hmet curve (fields firstIndex)
      (fields secondIndex) hcurve hposition (hfields firstIndex hfirstIndex)
      (hfields secondIndex hsecondIndex) (hfieldsFirst firstIndex hfirstIndex)
      (hfieldsFirst secondIndex hsecondIndex) time htime

theorem zeroInitialJacobiCoordinatesOn_isIndexSquareDataAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source last : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve) (time : ℝ)
    (htime : time ∈ times) (hinterval : time ∈ Icc source last)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    IsIndexSquareDataAt (I := I) (M := M) cov htor curve field
      (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field))
      (jacobiCombinationDerivativePart (I := I) (M := M) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field))
      (jacobiCombinationCross (I := I) (M := M) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field)) time := by
  let fields := zeroInitialJacobiBasisField
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
  let coefficients := zeroInitialJacobiCoordinatesOn
    (I := I) (M := M) cov htor hmet curve source times hcurve hposition
      hinjective field
  have hcombinationData : IsIndexSquareDataAt (I := I) (M := M) cov htor curve
      (jacobiCombination (I := I) Finset.univ curve fields coefficients)
      (jacobiCombinationCoefficientDerivative
        (I := I) Finset.univ curve fields coefficients)
      (jacobiCombinationDerivativePart
        (I := I) (M := M) Finset.univ curve fields coefficients)
      (jacobiCombinationCross
        (I := I) (M := M) Finset.univ curve fields coefficients) time := by
    apply jacobiCombination_isIndexSquareDataAt
      (I := I) (M := M) Finset.univ cov htor curve fields coefficients time hcurve
        ((hposition time).differentiableAt (by norm_num))
    · intro index _
      exact (zeroInitialJacobiBasisField_isJacobiField
        (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
          index).2 time (Set.mem_univ time)
    · intro index _
      exact zeroInitialJacobiCoordinatesOn_differentiableAt
        (I := I) (M := M) cov htor hmet curve source times hcurve hposition
          hinjective field index time (htimesOpen.mem_nhds htime) hgeodesic hfield
    · intro firstIndex _ secondIndex _
      exact jacobiWronskian_eq_zero_on_of_first_eq_zero
        (I := I) (M := M) cov htor hmet curve (fields firstIndex)
          (fields secondIndex) hcurve
          (fun current _ => (hposition current).differentiableAt (by norm_num))
          (zeroInitialJacobiBasisField_isJacobiFieldOn
            (I := I) (M := M) cov htor hmet curve source (Icc source last)
              hgeodesic hcurve hposition firstIndex)
          (zeroInitialJacobiBasisField_isJacobiFieldOn
            (I := I) (M := M) cov htor hmet curve source (Icc source last)
              hgeodesic hcurve hposition secondIndex)
          (zeroInitialJacobiBasisField_source
            (I := I) (M := M) cov htor hmet curve source hcurve hposition firstIndex)
          (zeroInitialJacobiBasisField_source
            (I := I) (M := M) cov htor hmet curve source hcurve hposition secondIndex)
          time hinterval
  have heq : jacobiCombination (I := I) Finset.univ curve fields coefficients =ᶠ[𝓝 time]
      field := by
    filter_upwards [htimesOpen.mem_nhds htime] with current hcurrent
    exact jacobiCombination_zeroInitialJacobiCoordinatesOn_eq
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition
        hinjective field current hcurrent
  exact hcombinationData.congr_remainder
    (I := I) (M := M) cov htor curve
      (jacobiCombination (I := I) Finset.univ curve fields coefficients) field
      (jacobiCombinationCoefficientDerivative
        (I := I) Finset.univ curve fields coefficients)
      (jacobiCombinationDerivativePart
        (I := I) (M := M) Finset.univ curve fields coefficients)
      (jacobiCombinationCross
        (I := I) (M := M) Finset.univ curve fields coefficients) time heq

theorem indexSquarePairing_hasDerivAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (remainder coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    (time : ℝ) (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hremainder : FieldAlongDifferentiableAt (I := I) curve remainder time)
    (hjacobiPart : FieldAlongDifferentiableAt (I := I) curve jacobiPart time)
    (hdata : IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time) :
    HasDerivAt (fun current => inner ℝ (remainder current) (jacobiPart current))
      (indexFormIntegrand (I := I) (M := M) cov htor curve remainder remainder time -
        inner ℝ (coefficientDerivative time) (coefficientDerivative time)) time := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time), hposition⟩
  have hremainderCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve remainder time hcurve
      (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hremainder
  have hjacobiPartCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve jacobiPart time hcurve
      (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hjacobiPart
  have hpairingDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve remainder jacobiPart time hcurve.continuousAt
      hposition hremainderCoordinate hjacobiPartCoordinate
  have hpairingDerivative := covariantDerivativeAlong_metric
    (I := I) (M := M) curve remainder jacobiPart time hcurve.continuousAt
      hposition hremainderCoordinate hjacobiPartCoordinate
  apply hpairingDifferentiable.hasDerivAt.congr_deriv
  rw [hpairingDerivative, hdata.1, hdata.2.1]
  unfold indexFormIntegrand
  rw [hdata.1, inner_sub_right, hdata.2.2]
  simp only [inner_add_left, inner_add_right]
  rw [real_inner_comm (jacobiPart time) (coefficientDerivative time)]
  rw [real_inner_comm (remainder time)
    (curvatureAt (I := I) cov htor (curve time) (remainder time)
      (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time))]
  ring

theorem indexForm_eq_integral_inner_add_boundary_of_squareData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (remainder coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ (curveCoordinate (I := I) (curve time) curve) time)
    (hremainder : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve remainder time)
    (hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobiPart time)
    (hdata : ∀ time ∈ Icc first last, IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last remainder remainder)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last remainder remainder =
      (∫ time in first..last,
        inner ℝ (coefficientDerivative time) (coefficientDerivative time)) +
        inner ℝ (remainder last) (jacobiPart last) -
          inner ℝ (remainder first) (jacobiPart first) := by
  let pairing : ℝ → ℝ := fun time =>
    inner ℝ (remainder time) (jacobiPart time)
  have hpairingDerivative (time : ℝ) (htime : time ∈ Icc first last) :
      HasDerivAt pairing
        (indexFormIntegrand (I := I) (M := M) cov htor curve remainder remainder time -
          inner ℝ (coefficientDerivative time) (coefficientDerivative time)) time := by
    exact indexSquarePairing_hasDerivAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time hcurve (hposition time htime) (hremainder time htime)
        (hjacobiPart time htime) (hdata time htime)
  have hpairingContinuous : ContinuousOn pairing (Icc first last) :=
    fun time htime => (hpairingDerivative time htime).continuousAt.continuousWithinAt
  have hintegrable : IntervalIntegrable
      (fun time =>
        indexFormIntegrand (I := I) (M := M) cov htor curve remainder remainder time -
          inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last := hindexIntegrable.sub hsquareIntegrable
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hfirstLast hpairingContinuous
      (fun time htime => hpairingDerivative time ⟨htime.1.le, htime.2.le⟩)
      hintegrable
  unfold indexForm
  rw [intervalIntegral.integral_sub hindexIntegrable hsquareIntegrable] at hfundamental
  dsimp only [pairing] at hfundamental
  linarith

theorem indexForm_eq_integral_inner_sub_boundary_of_squareData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (remainder coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ (curveCoordinate (I := I) (curve time) curve) time)
    (hremainder : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve remainder time)
    (hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobiPart time)
    (hdata : ∀ time ∈ Icc first last, IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time)
    (hremainderLast : remainder last = 0)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last remainder remainder)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last remainder remainder =
      (∫ time in first..last,
        inner ℝ (coefficientDerivative time) (coefficientDerivative time)) -
          inner ℝ (remainder first) (jacobiPart first) := by
  rw [indexForm_eq_integral_inner_add_boundary_of_squareData
    (I := I) (M := M) cov htor curve remainder coefficientDerivative
      jacobiPart cross hfirstLast hcurve hposition hremainder hjacobiPart hdata
      hindexIntegrable hsquareIntegrable]
  simp only [hremainderLast, inner_zero_left, add_zero]

theorem indexForm_eq_integral_inner_sub_boundary_of_zeroInitialJacobiCoordinatesOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {source first last : ℝ}
    (hsourceFirst : source ≤ first) (hfirstLast : first ≤ last)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (hintervalTimes : Icc first last ⊆ times)
    (field : FieldAlong (I := I) curve)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hfieldLast : field last = 0)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last field field)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)) volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last field field =
      (∫ time in first..last, inner ℝ
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)) -
        inner ℝ (field first)
          (jacobiCombinationDerivativePart (I := I) (M := M) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective field) first) := by
  let fields := zeroInitialJacobiBasisField
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
  let coefficients := zeroInitialJacobiCoordinatesOn
    (I := I) (M := M) cov htor hmet curve source times hcurve hposition
      hinjective field
  let coefficientDerivative := jacobiCombinationCoefficientDerivative
    (I := I) Finset.univ curve fields coefficients
  let jacobiPart := jacobiCombinationDerivativePart
    (I := I) (M := M) Finset.univ curve fields coefficients
  let cross := jacobiCombinationCross
    (I := I) (M := M) Finset.univ curve fields coefficients
  have hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobiPart time := by
    intro time htime
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        (hposition time).differentiableAt (by norm_num)⟩
    exact jacobiCombinationDerivativePart_fieldAlongDifferentiableAt
      (I := I) (M := M) Finset.univ curve fields coefficients time hcurve
        hcurveDifferentiable
        (fun index _ => ((zeroInitialJacobiBasisField_isJacobiField
          (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
            index).2 time (Set.mem_univ time)).1)
        (fun index _ => zeroInitialJacobiCoordinatesOn_differentiableAt
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field index time
              (htimesOpen.mem_nhds (hintervalTimes htime)) hgeodesic
              (hfield time htime))
  have hdata : ∀ time ∈ Icc first last,
      IsIndexSquareDataAt (I := I) (M := M) cov htor curve field
        coefficientDerivative jacobiPart cross time := by
    intro time htime
    exact zeroInitialJacobiCoordinatesOn_isIndexSquareDataAt
      (I := I) (M := M) cov htor hmet curve source last hgeodesic hcurve hposition
        times htimesOpen hinjective field time (hintervalTimes htime)
        ⟨hsourceFirst.trans htime.1, htime.2⟩ (hfield time htime)
  exact indexForm_eq_integral_inner_sub_boundary_of_squareData
    (I := I) (M := M) cov htor curve field coefficientDerivative jacobiPart cross
      hfirstLast hcurve
      (fun time _ => (hposition time).differentiableAt (by norm_num))
      hfield hjacobiPart hdata hfieldLast hindexIntegrable hsquareIntegrable

theorem zeroInitialJacobiBoundaryPairing_tendsto_zero_of_bounded
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (hboundaryBounded : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] source)
      (fun first => ‖jacobiCombinationDerivativePart
        (I := I) (M := M) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) first‖)) :
    Filter.Tendsto
      (fun first => inner ℝ (field first)
        (jacobiCombinationDerivativePart (I := I) (M := M) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) first))
      (𝓝[>] source) (𝓝 0) := by
  exact fieldAlong_inner_tendsto_zero_nhdsGT_of_bounded
    (I := I) (M := M) curve field
      (jacobiCombinationDerivativePart (I := I) (M := M) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field))
      source hcurve ((hposition source).differentiableAt (by norm_num)) hfield
        hfieldSource hboundaryBounded

theorem zeroInitialJacobiBoundaryPairing_tendsto_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (htimes : times ∈ 𝓝[>] source) :
    Filter.Tendsto
      (fun first => inner ℝ (field first)
        (jacobiCombinationDerivativePart (I := I) (M := M) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) first))
      (𝓝[>] source) (𝓝 0) := by
  apply zeroInitialJacobiBoundaryPairing_tendsto_zero_of_bounded
    (I := I) (M := M) cov htor hmet curve source hcurve hposition times
      hinjective field hfield hfieldSource
  exact zeroInitialJacobiDerivativePart_norm_isBoundedUnder
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      times hinjective field hfield hfieldSource htimes

set_option maxHeartbeats 1000000 in
theorem indexForm_nonnegative_of_zeroInitialJacobiCoordinatesOn_tendsto_boundary
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {source last : ℝ}
    (hsourceLast : source < last)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (hintervalTimes : Ioc source last ⊆ times)
    (field : FieldAlong (I := I) curve)
    (hfield : ∀ time ∈ Ioc source last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hfieldLast : field last = 0)
    (hindexIntegrableFull : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last field field)
    (hindexIntegrable : ∀ first ∈ Ioc source last, IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last field field)
    (hsquareIntegrable : ∀ first ∈ Ioc source last, IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)) volume first last)
    (hboundary : Filter.Tendsto
      (fun first => inner ℝ (field first)
        (jacobiCombinationDerivativePart (I := I) (M := M) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) first))
      (𝓝[>] source) (𝓝 0)) :
    0 ≤ indexForm
      (I := I) (M := M) cov htor curve source last field field := by
  let fields := zeroInitialJacobiBasisField
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
  let coefficients := zeroInitialJacobiCoordinatesOn
    (I := I) (M := M) cov htor hmet curve source times hcurve hposition
      hinjective field
  let coefficientDerivative := jacobiCombinationCoefficientDerivative
    (I := I) Finset.univ curve fields coefficients
  let jacobiPart := jacobiCombinationDerivativePart
    (I := I) (M := M) Finset.univ curve fields coefficients
  let square : ℝ → ℝ := fun first => ∫ time in first..last,
    inner ℝ (coefficientDerivative time) (coefficientDerivative time)
  let boundary : ℝ → ℝ := fun first => inner ℝ (field first) (jacobiPart first)
  refine indexForm_nonnegative_of_tendsto_left_boundary
    (I := I) (M := M) cov htor curve field hsourceLast hindexIntegrableFull
      boundary square hboundary ?_ ?_
  · intro first hfirst
    apply intervalIntegral.integral_nonneg hfirst.2
    intro time _
    exact real_inner_self_nonneg
  · intro first hfirst
    exact indexForm_eq_integral_inner_sub_boundary_of_zeroInitialJacobiCoordinatesOn
      (I := I) (M := M) cov htor hmet curve hfirst.1.le hfirst.2
        hgeodesic hcurve hposition times htimesOpen hinjective
        (fun time htime => hintervalTimes
          ⟨hfirst.1.trans_le htime.1, htime.2⟩)
        field
        (fun time htime => hfield time
          ⟨hfirst.1.trans_le htime.1, htime.2⟩)
        hfieldLast (hindexIntegrable first hfirst) (hsquareIntegrable first hfirst)

set_option maxHeartbeats 1000000 in
theorem indexForm_nonnegative_of_zeroInitialJacobiCoordinatesOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) {source last : ℝ}
    (hsourceLast : source < last)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (hintervalTimes : Ioc source last ⊆ times)
    (field : FieldAlong (I := I) curve)
    (hfieldSourceDifferentiable :
      FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0)
    (hfield : ∀ time ∈ Ioc source last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hfieldLast : field last = 0)
    (hindexIntegrableFull : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last field field)
    (hindexIntegrable : ∀ first ∈ Ioc source last, IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last field field)
    (hsquareIntegrable : ∀ first ∈ Ioc source last, IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time)) volume first last) :
    0 ≤ indexForm
      (I := I) (M := M) cov htor curve source last field field := by
  apply indexForm_nonnegative_of_zeroInitialJacobiCoordinatesOn_tendsto_boundary
    (I := I) (M := M) cov htor hmet curve hsourceLast hgeodesic hcurve hposition
      times htimesOpen hinjective hintervalTimes field hfield hfieldLast
      hindexIntegrableFull hindexIntegrable hsquareIntegrable
  apply zeroInitialJacobiBoundaryPairing_tendsto_zero
    (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
      times hinjective field hfieldSourceDifferentiable hfieldSource
  exact Filter.mem_of_superset (Ioc_mem_nhdsGT hsourceLast) hintervalTimes

theorem indexForm_eq_integral_inner_of_squareData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (remainder coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ (curveCoordinate (I := I) (curve time) curve) time)
    (hremainder : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve remainder time)
    (hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobiPart time)
    (hdata : ∀ time ∈ Icc first last, IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time)
    (hremainderFirst : remainder first = 0)
    (hremainderLast : remainder last = 0)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last remainder remainder)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last remainder remainder =
      ∫ time in first..last,
        inner ℝ (coefficientDerivative time) (coefficientDerivative time) := by
  let pairing : ℝ → ℝ := fun time =>
    inner ℝ (remainder time) (jacobiPart time)
  have hpairingDerivative (time : ℝ) (htime : time ∈ Icc first last) :
      HasDerivAt pairing
        (indexFormIntegrand (I := I) (M := M) cov htor curve remainder remainder time -
          inner ℝ (coefficientDerivative time) (coefficientDerivative time)) time := by
    exact indexSquarePairing_hasDerivAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time hcurve (hposition time htime) (hremainder time htime)
        (hjacobiPart time htime) (hdata time htime)
  have hpairingContinuous : ContinuousOn pairing (Icc first last) :=
    fun time htime => (hpairingDerivative time htime).continuousAt.continuousWithinAt
  have hintegrable : IntervalIntegrable
      (fun time =>
        indexFormIntegrand (I := I) (M := M) cov htor curve remainder remainder time -
          inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last := hindexIntegrable.sub hsquareIntegrable
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hfirstLast hpairingContinuous
      (fun time htime => hpairingDerivative time ⟨htime.1.le, htime.2.le⟩)
      hintegrable
  have hboundary : pairing last - pairing first = 0 := by
    simp only [pairing, hremainderFirst, hremainderLast, inner_zero_left, sub_self]
  have hintegralSub :
      (∫ time in first..last,
        (indexFormIntegrand (I := I) (M := M) cov htor curve remainder remainder time -
          inner ℝ (coefficientDerivative time) (coefficientDerivative time))) = 0 :=
    hfundamental.trans hboundary
  unfold indexForm
  rw [intervalIntegral.integral_sub hindexIntegrable hsquareIntegrable] at hintegralSub
  exact sub_eq_zero.mp hintegralSub

theorem indexForm_eq_integral_inner_of_jacobiCombination
    {ι : Type*} (indices : Finset ι)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (fields : ι → FieldAlong (I := I) curve)
    (coefficients : ι → ℝ → ℝ) {first last : ℝ}
    (hfirstLast : first ≤ last) (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfields : ∀ index ∈ indices,
      IsJacobiFieldOn (I := I) (M := M) cov htor curve
        (fields index) (Icc first last))
    (hfieldsFirst : ∀ index ∈ indices, fields index first = 0)
    (hcoefficients : ∀ time ∈ Icc first last, ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time)
    (hremainderLast :
      jacobiCombination (I := I) indices curve fields coefficients last = 0)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (jacobiCombination (I := I) indices curve fields coefficients)
        (jacobiCombination (I := I) indices curve fields coefficients))
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time)
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time))
      volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last
        (jacobiCombination (I := I) indices curve fields coefficients)
        (jacobiCombination (I := I) indices curve fields coefficients) =
      ∫ time in first..last, inner ℝ
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time)
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time) := by
  have hremainderFirst :
      jacobiCombination (I := I) indices curve fields coefficients first = 0 :=
    jacobiCombination_eq_zero_of_fields_eq_zero
      (I := I) indices curve fields coefficients first hfieldsFirst
  apply indexForm_eq_integral_inner_of_squareData
    (I := I) (M := M) cov htor curve
      (jacobiCombination (I := I) indices curve fields coefficients)
      (jacobiCombinationCoefficientDerivative
        (I := I) indices curve fields coefficients)
      (jacobiCombinationDerivativePart
        (I := I) (M := M) indices curve fields coefficients)
      (jacobiCombinationCross
        (I := I) (M := M) indices curve fields coefficients)
      hfirstLast hcurve hposition
  · intro time htime
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        hposition time htime⟩
    exact jacobiCombination_fieldAlongDifferentiableAt
      (I := I) indices curve fields coefficients time hcurve hcurveDifferentiable
        (fun index hindex => ((hfields index hindex).2 time htime).1.1)
        (hcoefficients time htime)
  · intro time htime
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        hposition time htime⟩
    exact jacobiCombinationDerivativePart_fieldAlongDifferentiableAt
      (I := I) (M := M) indices curve fields coefficients time hcurve
        hcurveDifferentiable
        (fun index hindex => ((hfields index hindex).2 time htime).1)
        (hcoefficients time htime)
  · exact jacobiCombination_isIndexSquareDataAt_of_first_eq_zero
      (I := I) (M := M) indices cov htor hmet curve fields coefficients hcurve
        hposition hfields hfieldsFirst hcoefficients
  · exact hremainderFirst
  · exact hremainderLast
  · exact hindexIntegrable
  · exact hsquareIntegrable

theorem indexForm_nonnegative_of_squareData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (remainder coefficientDerivative jacobiPart cross : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ (curveCoordinate (I := I) (curve time) curve) time)
    (hremainder : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve remainder time)
    (hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobiPart time)
    (hdata : ∀ time ∈ Icc first last, IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve remainder coefficientDerivative
        jacobiPart cross time)
    (hremainderFirst : remainder first = 0)
    (hremainderLast : remainder last = 0)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last remainder remainder)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last) :
    0 ≤ indexForm (I := I) (M := M) cov htor curve first last remainder remainder := by
  rw [indexForm_eq_integral_inner_of_squareData
    (I := I) (M := M) cov htor curve remainder coefficientDerivative
      jacobiPart cross hfirstLast hcurve hposition hremainder hjacobiPart hdata
      hremainderFirst hremainderLast hindexIntegrable hsquareIntegrable]
  apply intervalIntegral.integral_nonneg hfirstLast
  intro time _
  exact real_inner_self_nonneg

theorem indexForm_nonnegative_of_jacobiCombination
    {ι : Type*} (indices : Finset ι)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (fields : ι → FieldAlong (I := I) curve)
    (coefficients : ι → ℝ → ℝ) {first last : ℝ}
    (hfirstLast : first ≤ last) (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfields : ∀ index ∈ indices,
      IsJacobiFieldOn (I := I) (M := M) cov htor curve
        (fields index) (Icc first last))
    (hfieldsFirst : ∀ index ∈ indices, fields index first = 0)
    (hcoefficients : ∀ time ∈ Icc first last, ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time)
    (hremainderLast :
      jacobiCombination (I := I) indices curve fields coefficients last = 0)
    (hindexIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (jacobiCombination (I := I) indices curve fields coefficients)
        (jacobiCombination (I := I) indices curve fields coefficients))
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time)
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time))
      volume first last) :
    0 ≤ indexForm (I := I) (M := M) cov htor curve first last
      (jacobiCombination (I := I) indices curve fields coefficients)
      (jacobiCombination (I := I) indices curve fields coefficients) := by
  rw [indexForm_eq_integral_inner_of_jacobiCombination
    (I := I) (M := M) indices cov htor hmet curve fields coefficients
      hfirstLast hcurve hposition hfields hfieldsFirst hcoefficients
      hremainderLast hindexIntegrable hsquareIntegrable]
  apply intervalIntegral.integral_nonneg hfirstLast
  intro time _
  exact real_inner_self_nonneg

theorem indexFormIntegrand_add_left
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (firstField secondField fixedField : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfirst : FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : FieldAlongDifferentiableAt (I := I) curve secondField time) :
    indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => firstField current + secondField current) fixedField time =
      indexFormIntegrand (I := I) (M := M) cov htor curve firstField fixedField time +
        indexFormIntegrand (I := I) (M := M) cov htor curve secondField fixedField time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve firstField time hcurve hsource hcurveDifferentiable).mp hfirst
  have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve secondField time hcurve hsource hcurveDifferentiable).mp hsecond
  unfold indexFormIntegrand
  rw [covariantDerivativeAlong_add
    (I := I) (M := M) curve firstField secondField time hcurve.continuousAt
      hfirstCoordinate hsecondCoordinate]
  simp only [map_add, LinearMap.add_apply, inner_add_left]
  abel

theorem indexFormIntegrand_smul_left
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field fixedField : FieldAlong (I := I) curve) (scalar time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => scalar • field current) fixedField time =
      scalar • indexFormIntegrand
        (I := I) (M := M) cov htor curve field fixedField time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve field time hcurve hsource hcurveDifferentiable).mp hfield
  unfold indexFormIntegrand
  rw [covariantDerivativeAlong_smul
    (I := I) (M := M) curve field (fun _ => scalar) time hcurve.continuousAt
      hfieldCoordinate (differentiableAt_const scalar)]
  simp only [deriv_const, zero_smul, zero_add, map_smul, LinearMap.smul_apply,
    real_inner_smul_left, smul_eq_mul]
  rw [mul_sub]

theorem indexFormIntegrand_add_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (fixedField firstField secondField : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfirst : FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : FieldAlongDifferentiableAt (I := I) curve secondField time) :
    indexFormIntegrand (I := I) (M := M) cov htor curve fixedField
        (fun current => firstField current + secondField current) time =
      indexFormIntegrand (I := I) (M := M) cov htor curve fixedField firstField time +
        indexFormIntegrand (I := I) (M := M) cov htor curve fixedField secondField time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve firstField time hcurve hsource hcurveDifferentiable).mp hfirst
  have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve secondField time hcurve hsource hcurveDifferentiable).mp hsecond
  unfold indexFormIntegrand
  rw [covariantDerivativeAlong_add
    (I := I) (M := M) curve firstField secondField time hcurve.continuousAt
      hfirstCoordinate hsecondCoordinate]
  simp only [inner_add_right]
  abel

theorem indexFormIntegrand_smul_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (fixedField field : FieldAlong (I := I) curve) (scalar time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    indexFormIntegrand (I := I) (M := M) cov htor curve fixedField
        (fun current => scalar • field current) time =
      scalar • indexFormIntegrand
        (I := I) (M := M) cov htor curve fixedField field time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve field time hcurve hsource hcurveDifferentiable).mp hfield
  unfold indexFormIntegrand
  rw [covariantDerivativeAlong_smul
    (I := I) (M := M) curve field (fun _ => scalar) time hcurve.continuousAt
      hfieldCoordinate (differentiableAt_const scalar)]
  simp only [deriv_const, zero_smul, zero_add, real_inner_smul_right, smul_eq_mul]
  rw [mul_sub]

theorem indexFormIntegrand_smul_self_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (scalar : ℝ → ℝ) (time : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time)
    (hscalar : DifferentiableAt ℝ scalar time) :
    indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => scalar current • field current)
        (fun current => scalar current • field current) time =
      deriv scalar time ^ 2 * inner ℝ (field time) (field time) +
        indexFormIntegrand (I := I) (M := M) cov htor curve field
          (fun current => scalar current ^ 2 • field current) time := by
  have hsource : curve time ∈ (extChartAt I (curve time)).source :=
    mem_extChartAt_source (curve time)
  have hfieldCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve field time hcurve hsource hcurveDifferentiable).mp hfield
  have hscalarSquare : DifferentiableAt ℝ (fun current => scalar current ^ 2) time :=
    hscalar.pow 2
  have hderivSquare : deriv (fun current => scalar current ^ 2) time =
      2 * scalar time * deriv scalar time := by
    have hproduct := hscalar.hasDerivAt.mul hscalar.hasDerivAt
    change HasDerivAt (fun current => scalar current * scalar current)
      (deriv scalar time * scalar time + scalar time * deriv scalar time) time at hproduct
    rw [show (fun current => scalar current ^ 2) =
        (fun current => scalar current * scalar current) by
      funext current
      ring]
    rw [hproduct.deriv]
    ring
  unfold indexFormIntegrand
  rw [covariantDerivativeAlong_smul
      (I := I) (M := M) curve field scalar time hcurve.continuousAt
        hfieldCoordinate hscalar,
    covariantDerivativeAlong_smul
      (I := I) (M := M) curve field (fun current => scalar current ^ 2) time
        hcurve.continuousAt hfieldCoordinate hscalarSquare,
    hderivSquare]
  simp only [map_smul, LinearMap.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (field time)
    (covariantDerivativeAlong (I := I) (M := M) curve field time)]
  ring

theorem indexForm_add_left
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (firstField secondField fixedField : FieldAlong (I := I) curve)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfirst : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time)
    (hfirstIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last firstField fixedField)
    (hsecondIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last secondField fixedField) :
    indexForm (I := I) (M := M) cov htor curve first last
        (fun time => firstField time + secondField time) fixedField =
      indexForm (I := I) (M := M) cov htor curve first last firstField fixedField +
        indexForm (I := I) (M := M) cov htor curve first last secondField fixedField := by
  unfold indexForm
  calc
    (∫ time in first..last, indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => firstField current + secondField current) fixedField time) =
        ∫ time in first..last,
          indexFormIntegrand (I := I) (M := M) cov htor curve firstField fixedField time +
            indexFormIntegrand
              (I := I) (M := M) cov htor curve secondField fixedField time := by
      apply intervalIntegral.integral_congr
      intro time htime
      exact indexFormIntegrand_add_left
        (I := I) (M := M) cov htor curve firstField secondField fixedField time hcurve
          (hcurveDifferentiable time htime) (hfirst time htime) (hsecond time htime)
    _ = _ := intervalIntegral.integral_add hfirstIntegrable hsecondIntegrable

theorem indexForm_smul_left
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (field fixedField : FieldAlong (I := I) curve) (scalar : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfield : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve field time) :
    indexForm (I := I) (M := M) cov htor curve first last
        (fun time => scalar • field time) fixedField =
      scalar • indexForm (I := I) (M := M) cov htor curve first last field fixedField := by
  unfold indexForm
  calc
    (∫ time in first..last, indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => scalar • field current) fixedField time) =
        ∫ time in first..last,
          scalar * indexFormIntegrand
            (I := I) (M := M) cov htor curve field fixedField time := by
      apply intervalIntegral.integral_congr
      intro time htime
      simpa only [smul_eq_mul] using indexFormIntegrand_smul_left
        (I := I) (M := M) cov htor curve field fixedField scalar time hcurve
          (hcurveDifferentiable time htime) (hfield time htime)
    _ = _ := by
      simpa only [smul_eq_mul] using
        intervalIntegral.integral_const_mul scalar
          (indexFormIntegrand (I := I) (M := M) cov htor curve field fixedField)

theorem indexForm_add_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (fixedField firstField secondField : FieldAlong (I := I) curve)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfirst : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time)
    (hfirstIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last fixedField firstField)
    (hsecondIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last fixedField secondField) :
    indexForm (I := I) (M := M) cov htor curve first last fixedField
        (fun time => firstField time + secondField time) =
      indexForm (I := I) (M := M) cov htor curve first last fixedField firstField +
        indexForm (I := I) (M := M) cov htor curve first last fixedField secondField := by
  unfold indexForm
  calc
    (∫ time in first..last, indexFormIntegrand (I := I) (M := M) cov htor curve fixedField
        (fun current => firstField current + secondField current) time) =
        ∫ time in first..last,
          indexFormIntegrand (I := I) (M := M) cov htor curve fixedField firstField time +
            indexFormIntegrand
              (I := I) (M := M) cov htor curve fixedField secondField time := by
      apply intervalIntegral.integral_congr
      intro time htime
      exact indexFormIntegrand_add_right
        (I := I) (M := M) cov htor curve fixedField firstField secondField time hcurve
          (hcurveDifferentiable time htime) (hfirst time htime) (hsecond time htime)
    _ = _ := intervalIntegral.integral_add hfirstIntegrable hsecondIntegrable

theorem indexForm_smul_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (fixedField field : FieldAlong (I := I) curve) (scalar : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfield : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve field time) :
    indexForm (I := I) (M := M) cov htor curve first last fixedField
        (fun time => scalar • field time) =
      scalar • indexForm (I := I) (M := M) cov htor curve first last fixedField field := by
  unfold indexForm
  calc
    (∫ time in first..last, indexFormIntegrand (I := I) (M := M) cov htor curve fixedField
        (fun current => scalar • field current) time) =
        ∫ time in first..last,
          scalar * indexFormIntegrand
            (I := I) (M := M) cov htor curve fixedField field time := by
      apply intervalIntegral.integral_congr
      intro time htime
      simpa only [smul_eq_mul] using indexFormIntegrand_smul_right
        (I := I) (M := M) cov htor curve fixedField field scalar time hcurve
          (hcurveDifferentiable time htime) (hfield time htime)
    _ = _ := by
      simpa only [smul_eq_mul] using
        intervalIntegral.integral_const_mul scalar
          (indexFormIntegrand (I := I) (M := M) cov htor curve fixedField field)

theorem indexForm_symm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first last : ℝ)
    (firstField secondField : FieldAlong (I := I) curve) :
    indexForm (I := I) (M := M) cov htor curve first last firstField secondField =
      indexForm (I := I) (M := M) cov htor curve first last secondField firstField := by
  unfold indexForm indexFormIntegrand
  apply intervalIntegral.integral_congr
  intro time _
  dsimp only
  rw [real_inner_comm
    (covariantDerivativeAlong (I := I) (M := M) curve firstField time)
    (covariantDerivativeAlong (I := I) (M := M) curve secondField time)]
  rw [curvatureAt_velocity_pairing_symm
    (I := I) cov htor hmet (curve time) (curveVelocity (I := I) curve time)]

theorem indexForm_jacobi_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hvariation : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve variation time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last variation jacobi) :
    indexForm (I := I) (M := M) cov htor curve first last variation jacobi =
      inner ℝ (variation last)
          (covariantDerivativeAlong (I := I) (M := M) curve jacobi last) -
        inner ℝ (variation first)
          (covariantDerivativeAlong (I := I) (M := M) curve jacobi first) := by
  let jacobiDerivative : FieldAlong (I := I) curve := fun time =>
    covariantDerivativeAlong (I := I) (M := M) curve jacobi time
  let pairing : ℝ → ℝ := fun time => inner ℝ (variation time) (jacobiDerivative time)
  have hpairingDerivative (time : ℝ) (htime : time ∈ Icc first last) :
      HasDerivAt pairing
        (indexFormIntegrand
          (I := I) (M := M) cov htor curve variation jacobi time) time := by
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        hposition time htime⟩
    have hvariationCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve time) curve variation) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve variation time hcurve
          (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
            (hvariation time htime)
    have hjacobiAt := hjacobi.2 time htime
    have hjacobiDerivativeCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve time) curve jacobiDerivative) time :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve time) curve jacobiDerivative time hcurve
          (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hjacobiAt.1.2
    have hpairingDifferentiable := fieldAlong_inner_differentiableAt
      (I := I) (M := M) curve variation jacobiDerivative time hcurve.continuousAt
        (hposition time htime) hvariationCoordinate hjacobiDerivativeCoordinate
    have hderivative := covariantDerivativeAlong_metric
      (I := I) (M := M) curve variation jacobiDerivative time hcurve.continuousAt
        (hposition time htime) hvariationCoordinate hjacobiDerivativeCoordinate
    have hsecondDerivative :
        covariantDerivativeAlong (I := I) (M := M) curve jacobiDerivative time =
          -curvatureAt (I := I) cov htor (curve time) (jacobi time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) :=
      eq_neg_of_add_eq_zero_left hjacobiAt.2
    have hcurvatureSymmetry := curvatureAt_velocity_pairing_symm
      (I := I) cov htor hmet (curve time) (curveVelocity (I := I) curve time)
        (variation time) (jacobi time)
    have hderivativeEq :
        inner ℝ
            (covariantDerivativeAlong (I := I) (M := M) curve variation time)
            (jacobiDerivative time) +
          inner ℝ (variation time)
            (covariantDerivativeAlong
              (I := I) (M := M) curve jacobiDerivative time) =
        indexFormIntegrand
          (I := I) (M := M) cov htor curve variation jacobi time := by
      unfold indexFormIntegrand
      rw [hsecondDerivative, inner_neg_right,
        ← real_inner_comm (variation time)
          (curvatureAt (I := I) cov htor (curve time) (jacobi time)
            (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)),
        ← hcurvatureSymmetry]
      simp only [jacobiDerivative, sub_eq_add_neg]
    exact hpairingDifferentiable.hasDerivAt.congr_deriv (hderivative.trans hderivativeEq)
  have hpairingContinuous : ContinuousOn pairing (Icc first last) :=
    fun time htime => (hpairingDerivative time htime).continuousAt.continuousWithinAt
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hfirstLast hpairingContinuous
      (fun time htime => hpairingDerivative time ⟨htime.1.le, htime.2.le⟩)
      hintegrable
  exact hfundamental

noncomputable def HasSecondDerivAt (energy : ℝ → ℝ) (secondDerivative parameter : ℝ) : Prop :=
  HasDerivAt (deriv energy) secondDerivative parameter

theorem intervalIntegral_hasSecondDerivAt_of_dominated_loc_of_lip
    {density firstDerivative : ℝ → ℝ → ℝ}
    {secondDerivative firstBound secondBound : ℝ → ℝ}
    {first last : ℝ} {neighborhood : Set ℝ}
    (hneighborhoodOpen : IsOpen neighborhood) (hzero : (0 : ℝ) ∈ neighborhood)
    (hdensityMeasurable : ∀ parameter ∈ neighborhood,
      AEStronglyMeasurable (density parameter) (volume.restrict (uIoc first last)))
    (hdensityIntegrable : ∀ parameter ∈ neighborhood,
      IntervalIntegrable (density parameter) volume first last)
    (hfirstMeasurable : ∀ parameter ∈ neighborhood,
      AEStronglyMeasurable (firstDerivative parameter)
        (volume.restrict (uIoc first last)))
    (hsecondMeasurable : AEStronglyMeasurable secondDerivative
      (volume.restrict (uIoc first last)))
    (hdensityLipschitz : ∀ᵐ time ∂volume, time ∈ uIoc first last →
      LipschitzOnWith (Real.nnabs (firstBound time))
        (fun parameter => density parameter time) neighborhood)
    (hfirstLipschitz : ∀ᵐ time ∂volume, time ∈ uIoc first last →
      LipschitzOnWith (Real.nnabs (secondBound time))
        (fun parameter => firstDerivative parameter time) neighborhood)
    (hfirstBound : IntervalIntegrable firstBound volume first last)
    (hsecondBound : IntervalIntegrable secondBound volume first last)
    (hdensityDerivative : ∀ parameter ∈ neighborhood,
      ∀ᵐ time ∂volume, time ∈ uIoc first last →
        HasDerivAt (fun current => density current time)
          (firstDerivative parameter time) parameter)
    (hfirstDerivative : ∀ᵐ time ∂volume, time ∈ uIoc first last →
      HasDerivAt (fun parameter => firstDerivative parameter time)
        (secondDerivative time) 0) :
    HasSecondDerivAt
      (fun parameter => ∫ time in first..last, density parameter time)
      (∫ time in first..last, secondDerivative time) 0 := by
  let energy : ℝ → ℝ := fun parameter =>
    ∫ time in first..last, density parameter time
  have henergyDerivative (parameter : ℝ) (hparameter : parameter ∈ neighborhood) :
      IntervalIntegrable (firstDerivative parameter) volume first last ∧
        HasDerivAt energy
          (∫ time in first..last, firstDerivative parameter time) parameter := by
    apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (hneighborhoodOpen.mem_nhds hparameter)
    · filter_upwards [hneighborhoodOpen.mem_nhds hparameter] with current hcurrent
      exact hdensityMeasurable current hcurrent
    · exact hdensityIntegrable parameter hparameter
    · exact hfirstMeasurable parameter hparameter
    · exact hdensityLipschitz
    · exact hfirstBound
    · exact hdensityDerivative parameter hparameter
  have hderivEq : deriv energy =ᶠ[𝓝 (0 : ℝ)]
      (fun parameter => ∫ time in first..last, firstDerivative parameter time) := by
    filter_upwards [hneighborhoodOpen.mem_nhds hzero] with parameter hparameter
    exact (henergyDerivative parameter hparameter).2.deriv
  have hsecond := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (hneighborhoodOpen.mem_nhds hzero)
    (by
      filter_upwards [hneighborhoodOpen.mem_nhds hzero] with parameter hparameter
      exact hfirstMeasurable parameter hparameter)
    (henergyDerivative 0 hzero).1 hsecondMeasurable hfirstLipschitz hsecondBound
    hfirstDerivative
  exact hsecond.2.congr_of_eventuallyEq hderivEq

theorem HasSecondDerivAt.nonnegative_of_localMin
    {energy : ℝ → ℝ} {secondDerivative : ℝ}
    (hsecond : HasSecondDerivAt energy secondDerivative 0)
    (hmin : IsLocalMin energy 0)
    (hdifferentiable : ∀ᶠ parameter in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ energy parameter) :
    0 ≤ secondDerivative := by
  by_contra hnonnegative
  have hsecondNegative : secondDerivative < 0 := lt_of_not_ge hnonnegative
  have hfirstZero : deriv energy 0 = 0 := hmin.deriv_eq_zero
  have hpunctured : (Set.univ : Set ℝ) \ {0} = {0}ᶜ := by
    ext parameter
    simp only [mem_sdiff, mem_univ, true_and, mem_singleton_iff, mem_compl_iff]
  have hslope : ∀ᶠ parameter in 𝓝[≠] (0 : ℝ),
      slope (deriv energy) 0 parameter < 0 := by
    rw [← hpunctured]
    exact hsecond.hasDerivWithinAt (s := Set.univ) |>.limsup_slope_le
      hsecondNegative
  have hpositive : ∀ᶠ parameter in 𝓝[>] (0 : ℝ),
      deriv energy parameter < 0 := by
    rw [eventually_nhdsWithin_iff]
    rw [eventually_nhdsWithin_iff] at hslope
    filter_upwards [hslope] with parameter hparameter hparameterPositive
    have hparameterSlope := hparameter (ne_of_gt hparameterPositive)
    rw [slope_def_field, hfirstZero, sub_zero, sub_zero] at hparameterSlope
    rcases (div_neg_iff.mp hparameterSlope) with hwrong | hnegative
    · exact (not_lt_of_ge hparameterPositive.le hwrong.2).elim
    · exact hnegative.1
  have hpositiveNear : ∀ᶠ parameter in 𝓝 (0 : ℝ),
      0 < parameter → deriv energy parameter < 0 :=
    eventually_nhdsWithin_iff.mp hpositive
  have hall : ∀ᶠ parameter in 𝓝 (0 : ℝ),
      0 < parameter →
        energy 0 ≤ energy parameter ∧ DifferentiableAt ℝ energy parameter ∧
          deriv energy parameter < 0 := by
    filter_upwards [hmin, hdifferentiable, hpositiveNear] with parameter
        hparameterMin hparameterDifferentiable hparameterDerivative hparameterPositive
    exact ⟨hparameterMin, hparameterDifferentiable,
      hparameterDerivative hparameterPositive⟩
  obtain ⟨radius, hradiusPositive, hradius⟩ :=
    Metric.eventually_nhds_iff.mp hall
  let last := radius / 2
  have hlastPositive : 0 < last := div_pos hradiusPositive (by norm_num)
  have hlastDistance : dist last 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlastPositive]
    dsimp only [last]
    linarith
  have hlastData := hradius hlastDistance hlastPositive
  have hintervalData (parameter : ℝ) (hparameter : parameter ∈ Ioo 0 last) :
      energy 0 ≤ energy parameter ∧ DifferentiableAt ℝ energy parameter ∧
        deriv energy parameter < 0 := by
    apply hradius
    · rw [Real.dist_eq, sub_zero, abs_of_pos hparameter.1]
      exact hparameter.2.trans (by dsimp only [last]; linarith)
    · exact hparameter.1
  have hzeroDifferentiable : DifferentiableAt ℝ energy 0 :=
    hdifferentiable.self_of_nhds
  have hcontinuous : ContinuousOn energy (Icc (0 : ℝ) last) := by
    intro parameter hparameter
    rcases hparameter.1.eq_or_lt with rfl | hparameterPositive
    · exact hzeroDifferentiable.continuousAt.continuousWithinAt
    rcases hparameter.2.eq_or_lt with rfl | hparameterLast
    · exact hlastData.2.1.continuousAt.continuousWithinAt
    · exact (hintervalData parameter ⟨hparameterPositive, hparameterLast⟩).2.1
        |>.continuousAt.continuousWithinAt
  have hinterior : ∀ parameter ∈ Ioo (0 : ℝ) last,
      HasDerivAt energy (deriv energy parameter) parameter := by
    intro parameter hparameter
    exact (hintervalData parameter hparameter).2.1.hasDerivAt
  obtain ⟨middle, hmiddle, hmean⟩ :=
    exists_hasDerivAt_eq_slope energy (deriv energy) hlastPositive
      hcontinuous hinterior
  have hmiddleNegative : deriv energy middle < 0 :=
    (hintervalData middle hmiddle).2.2
  have hslopeNonnegative : 0 ≤ (energy last - energy 0) / (last - 0) :=
    div_nonneg (sub_nonneg.mpr hlastData.1) (sub_nonneg.mpr hlastPositive.le)
  rw [hmean] at hmiddleNegative
  exact (not_lt_of_ge hslopeNonnegative) hmiddleNegative

theorem hasSecondDerivAt_half_inner_jacobi
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    (times : Set ℝ) (time : ℝ)
    (hcurve : Continuous curve)
    (hposition : ∀ current, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve current) curve) current)
    (htimes : times ∈ 𝓝 time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi times) :
    HasSecondDerivAt
      (fun current => (2 : ℝ)⁻¹ * inner ℝ (jacobi current) (jacobi current))
      (inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve jacobi time)
          (covariantDerivativeAlong (I := I) (M := M) curve jacobi time) -
        inner ℝ
          (curvatureAt (I := I) cov htor (curve time)
            (curveVelocity (I := I) curve time) (jacobi time) (jacobi time))
          (curveVelocity (I := I) curve time)) time := by
  let derivative : FieldAlong (I := I) curve := fun current =>
    covariantDerivativeAlong (I := I) (M := M) curve jacobi current
  let energy : ℝ → ℝ := fun current =>
    (2 : ℝ)⁻¹ * inner ℝ (jacobi current) (jacobi current)
  have hfirstDerivative : ∀ᶠ current in 𝓝 time,
      HasDerivAt energy (inner ℝ (derivative current) (jacobi current)) current := by
    filter_upwards [htimes] with current hcurrent
    have hjacobiAt := hjacobi.2 current hcurrent
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve current :=
      ⟨hcurve.continuousAt, curve current, mem_extChartAt_source (curve current),
        hposition current⟩
    have hjacobiCoordinate : DifferentiableAt ℝ
        (fieldAlongCoordinate (I := I) (curve current) curve jacobi) current :=
      (fieldAlongDifferentiableAt_iff_inChart
        (I := I) (curve current) curve jacobi current hcurve
          (mem_extChartAt_source (curve current)) hcurveDifferentiable).mp
        hjacobiAt.1.1
    have hinnerDifferentiable := fieldAlong_inner_differentiableAt
      (I := I) (M := M) curve jacobi jacobi current hcurve.continuousAt
        (hposition current) hjacobiCoordinate hjacobiCoordinate
    have hinnerDerivative := covariantDerivativeAlong_metric
      (I := I) (M := M) curve jacobi jacobi current hcurve.continuousAt
        (hposition current) hjacobiCoordinate hjacobiCoordinate
    have henergyDifferentiable : DifferentiableAt ℝ energy current := by
      exact (differentiableAt_const (c := (2 : ℝ)⁻¹)).mul hinnerDifferentiable
    apply henergyDifferentiable.hasDerivAt.congr_deriv
    dsimp only [energy]
    rw [deriv_const_mul, hinnerDerivative]
    · dsimp only [derivative]
      rw [real_inner_comm (jacobi current)
        (covariantDerivativeAlong (I := I) (M := M) curve jacobi current)]
      ring
    · exact hinnerDifferentiable
  have hderivEq : deriv energy =ᶠ[𝓝 time]
      (fun current => inner ℝ (derivative current) (jacobi current)) :=
    hfirstDerivative.mono fun _ hcurrent => hcurrent.deriv
  have hjacobiAt := hjacobi.2 time (mem_of_mem_nhds htimes)
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      hposition time⟩
  have hjacobiCoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve jacobi) time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve jacobi time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
      hjacobiAt.1.1
  have hderivativeCoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve derivative) time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve derivative time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
      hjacobiAt.1.2
  have hpairingDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve derivative jacobi time hcurve.continuousAt
      (hposition time) hderivativeCoordinate hjacobiCoordinate
  have hpairingDerivative := covariantDerivativeAlong_metric
    (I := I) (M := M) curve derivative jacobi time hcurve.continuousAt
      (hposition time) hderivativeCoordinate hjacobiCoordinate
  have hsecondDerivative :
      covariantDerivativeAlong (I := I) (M := M) curve derivative time =
        -curvatureAt (I := I) cov htor (curve time) (jacobi time)
          (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time) :=
    eq_neg_of_add_eq_zero_left hjacobiAt.2
  have hcurvature :
      inner ℝ (jacobi time)
          (curvatureAt (I := I) cov htor (curve time) (jacobi time)
            (curveVelocity (I := I) curve time)
            (curveVelocity (I := I) curve time)) =
        inner ℝ
          (curvatureAt (I := I) cov htor (curve time)
            (curveVelocity (I := I) curve time) (jacobi time) (jacobi time))
          (curveVelocity (I := I) curve time) := by
    rw [real_inner_comm]
    exact curvatureAt_pair_symm (I := I) cov htor hmet (curve time)
      (jacobi time) (curveVelocity (I := I) curve time)
      (curveVelocity (I := I) curve time) (jacobi time)
  unfold HasSecondDerivAt
  apply (hpairingDifferentiable.hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq
    (by simpa only [energy] using hderivEq)
  rw [hpairingDerivative, hsecondDerivative, inner_neg_left]
  dsimp only [derivative]
  rw [show inner ℝ
      (curvatureAt (I := I) cov htor (curve time) (jacobi time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time))
      (jacobi time) =
      inner ℝ (jacobi time)
        (curvatureAt (I := I) cov htor (curve time) (jacobi time)
          (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)) by
    exact (real_inner_comm _ _).symm]
  rw [hcurvature]
  ring

omit [CompleteSpace E] in
@[simp] theorem geodesic_initial
    (p : M) (velocity : TangentSpace I p) :
    geodesic (I := I) (M := M) p velocity 0 = p := by
  change (globalGeodesicOrbit
    (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M) 0).1 = p
  rw [globalGeodesicOrbit_initial]

omit [CompleteSpace E] in
theorem geodesic_curveVelocity_zero
    (p : M) (velocity : TangentSpace I p) :
    curveVelocity (I := I) (geodesic (I := I) (M := M) p velocity) 0 = velocity := by
  have hstate := globalGeodesicOrbit_snd_eq_curveVelocity
    (I := I) (M := M) (⟨p, velocity⟩ : TangentBundle I M) 0
  rw [globalGeodesicOrbit_initial] at hstate
  change velocity = curveVelocity
    (I := I) (geodesic (I := I) (M := M) p velocity) 0 at hstate
  exact hstate.symm

noncomputable def fieldGeodesicVariation
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (parameter time : ℝ) : M :=
  geodesic (I := I) (M := M) (curve time) (field time) parameter

omit [CompleteSpace E] in
@[simp] theorem fieldGeodesicVariation_zero
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    fieldGeodesicVariation (I := I) (M := M) curve field 0 time = curve time := by
  exact geodesic_initial (I := I) (M := M) (curve time) (field time)

omit [CompleteSpace E] in
theorem fieldGeodesicVariation_fixed_of_field_eq_zero
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (time : ℝ) (hfield : field time = 0) (parameter : ℝ) :
    fieldGeodesicVariation (I := I) (M := M) curve field parameter time =
      curve time := by
  rw [fieldGeodesicVariation, hfield, geodesic_zero]

omit [CompleteSpace E] in
theorem fieldGeodesicVariation_contMDiffOn_two
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ}
    (hstate : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun time => (⟨curve time, field time⟩ : TangentBundle I M))
      (Icc first last)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
      (fun point => fieldGeodesicVariation
        (I := I) (M := M) curve field point.1 point.2)
      ((Set.univ : Set ℝ) ×ˢ Icc first last) := by
  let state : ℝ → TangentBundle I M := fun time => ⟨curve time, field time⟩
  let input : ℝ × ℝ → TangentBundle I M × ℝ := fun point =>
    (state point.2, point.1)
  have hstateInput : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun point : ℝ × ℝ => state point.2)
      ((Set.univ : Set ℝ) ×ˢ Icc first last) := by
    simpa only [state, Function.comp_def] using
      hstate.comp contMDiffOn_snd (fun point (hpoint : point ∈ (Set.univ : Set ℝ) ×ˢ Icc first last) => hpoint.2)
  have hinput : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I.tangent.prod 𝓘(ℝ, ℝ)) 2 input
      ((Set.univ : Set ℝ) ×ˢ Icc first last) := by
    exact hstateInput.prodMk contMDiffOn_fst
  have hflow : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent 2
      (globalGeodesicFlow (I := I) (M := M) ∘ input)
      ((Set.univ : Set ℝ) ×ˢ Icc first last) :=
    globalGeodesicFlow_contMDiff_two.comp_contMDiffOn hinput
  have hbase := (Bundle.contMDiff_proj
    (n := 2) (TangentSpace I)).comp_contMDiffOn hflow
  simpa only [fieldGeodesicVariation, geodesic, globalGeodesicFlow,
    Function.comp_def, input, state] using hbase

noncomputable def fieldGeodesicVariationVelocity
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    FieldAlong (I := I)
      (geodesic (I := I) (M := M) (curve time) (field time)) :=
  fun parameter => curveVelocity (I := I)
    (fun current => fieldGeodesicVariation
      (I := I) (M := M) curve field parameter current) time

noncomputable def fieldGeodesicVariationEnergyDensity
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (parameter time : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * inner ℝ
    (fieldGeodesicVariationVelocity
      (I := I) (M := M) curve field time parameter)
    (fieldGeodesicVariationVelocity
      (I := I) (M := M) curve field time parameter)

noncomputable def fieldGeodesicVariationEnergy
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (first last parameter : ℝ) : ℝ :=
  ∫ time in first..last,
    fieldGeodesicVariationEnergyDensity
      (I := I) (M := M) curve field parameter time

noncomputable def fieldGeodesicVariationEnergyFirstDerivative
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (parameter time : ℝ) : ℝ :=
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  inner ℝ
    (covariantDerivativeAlong (I := I) (M := M) radial variation parameter)
    (variation parameter)

noncomputable def fieldGeodesicVariationEnergySecondDerivative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (parameter time : ℝ) : ℝ :=
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) radial variation parameter)
      (covariantDerivativeAlong (I := I) (M := M) radial variation parameter) -
    inner ℝ
      (curvatureAt (I := I) cov htor (radial parameter)
        (curveVelocity (I := I) radial parameter)
      (variation parameter) (variation parameter))
      (curveVelocity (I := I) radial parameter)

noncomputable def chartLocalFlowPathVariationOrbit
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor : ℝ → E × E) (input : ℝ × ℝ) : E × E :=
  package.toChartLocalFlowPackage.jointFlow (anchor input.2, input.1)

noncomputable def chartLocalFlowPathVariationCoordinateState
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : ℝ → E × E) (input : ℝ × ℝ) : E × E :=
  let lower := package.toChartLocalFlowPackage
  let orbit := chartLocalFlowPathVariationOrbit
    (I := I) (M := M) p package anchor input
  variationJacobiCoordinateState (I := I) (M := M) p orbit
    (lower.initialVariationAt I M p (anchor input.2) input.1 (direction input.2))

noncomputable def chartLocalFlowPathVariationEnergyDensity
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : ℝ → E × E) (input : ℝ × ℝ) : ℝ :=
  let orbit := chartLocalFlowPathVariationOrbit
    (I := I) (M := M) p package anchor input
  let state := chartLocalFlowPathVariationCoordinateState
    (I := I) (M := M) p package anchor direction input
  (2 : ℝ)⁻¹ * Submission.GeodesicODE.coordMetric I M p orbit.1 state.1 state.1

noncomputable def chartLocalFlowPathVariationEnergyFirstDerivative
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : ℝ → E × E) (input : ℝ × ℝ) : ℝ :=
  let orbit := chartLocalFlowPathVariationOrbit
    (I := I) (M := M) p package anchor input
  let state := chartLocalFlowPathVariationCoordinateState
    (I := I) (M := M) p package anchor direction input
  Submission.GeodesicODE.coordMetric I M p orbit.1 state.2 state.1

noncomputable def chartLocalFlowPathVariationEnergySecondDerivative
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : ℝ → E × E) (input : ℝ × ℝ) : ℝ :=
  let orbit := chartLocalFlowPathVariationOrbit
    (I := I) (M := M) p package anchor input
  let state := chartLocalFlowPathVariationCoordinateState
    (I := I) (M := M) p package anchor direction input
  Submission.GeodesicODE.coordMetric I M p orbit.1 state.2 state.2 -
    Submission.GeodesicODE.coordMetric I M p orbit.1
      (coordinateCurvature (I := I) (M := M) p orbit.1
        orbit.2 state.1 state.1) orbit.2

omit [CompleteSpace E] in
@[simp] theorem fieldGeodesicVariationVelocity_zero
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    fieldGeodesicVariationVelocity
      (I := I) (M := M) curve field time 0 =
        curveVelocity (I := I) curve time := by
  unfold fieldGeodesicVariationVelocity
  congr 1
  funext current
  exact fieldGeodesicVariation_zero
    (I := I) (M := M) curve field current

omit [CompleteSpace E] in
lemma fieldGeodesicVariationVelocity_eq_local
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (time anchor : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    let initialState : TangentBundle I M := ⟨curve time, field time⟩
    let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
    let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
    let statePath : ℝ → TangentBundle I M := fun current => ⟨curve current, field current⟩
    let anchorState : ℝ → TangentBundle I M := fun current =>
      globalGeodesicOrbit (I := I) (M := M) (statePath current) anchor
    let anchorCoordinate := fun nearby =>
      extChartAt I.tangent current (anchorState nearby)
    let initial := anchorCoordinate time
    let direction := deriv anchorCoordinate time
    EqOn (fieldGeodesicVariationVelocity
        (I := I) (M := M) curve field time)
      (chartLocalFlowVariationState
        (I := I) (M := M) current.1
          (geodesic (I := I) (M := M) (curve time) (field time))
          package.coordinatePackage initial direction).position
      (Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε)) := by
  dsimp only
  let statePath : ℝ → TangentBundle I M := fun current => ⟨curve current, field current⟩
  let initialState : TangentBundle I M := statePath time
  let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let initial := anchorCoordinate time
  let direction := deriv anchorCoordinate time
  have hanchorValue : anchorState time = current := rfl
  have hanchorSmooth : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2 anchorState time := by
    exact (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) initialState anchor).comp time hstate
  have hanchorCoordinate : DifferentiableAt ℝ anchorCoordinate time := by
    have hchart : MDifferentiableAt I.tangent 𝓘(ℝ, E × E)
        (extChartAt I.tangent current) (anchorState time) := by
      apply mdifferentiableAt_extChartAt
      rw [hanchorValue]
      exact mem_chart_source (ModelProd H E) current
    exact (hchart.comp time
      (hanchorSmooth.mdifferentiableAt (by norm_num))).differentiableAt
  have hnear : ∀ᶠ nearby in 𝓝 time, anchorState nearby ∈ package.stateDomain := by
    apply hanchorSmooth.continuousAt.preimage_mem_nhds
    rw [hanchorValue]
    exact package.stateDomain_open.mem_nhds package.state₀_mem
  have hinitialIntrinsic : anchorState time ∈ package.stateDomain := by
    rw [hanchorValue]
    exact package.state₀_mem
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    hinitialIntrinsic.2
  intro parameter hparameter
  have hstateEq (nearby : ℝ) (hnearby : anchorState nearby ∈ package.stateDomain) :
      globalGeodesicOrbit (I := I) (M := M) (statePath nearby) parameter =
        package.flow (anchorState nearby) parameter := by
    have hshift := package.globalGeodesicOrbit_shift_eq_flow hnearby hparameter
    rw [← hshift]
    dsimp only [anchorState]
    rw [globalGeodesicOrbit_add]
    congr 1
    ring
  have hcoordinateGerm :
      (fun nearby => extChartAt I current.1
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) =ᶠ[𝓝 time]
      (fun nearby =>
        (package.coordinatePackage.jointFlow
          (anchorCoordinate nearby, parameter)).1) := by
    filter_upwards [hnear] with nearby hnearby
    have hstateEqNearby := hstateEq nearby hnearby
    have hchart := package.extChartAt_flow hnearby (time := parameter)
    rw [← hstateEqNearby] at hchart
    exact congrArg Prod.fst hchart
  have hstateAt := hstateEq time hinitialIntrinsic
  have hstateSource : globalGeodesicOrbit (I := I) (M := M)
      initialState parameter ∈ (extChartAt I.tangent current).source := by
    rw [hstateAt]
    exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
      hinitialIntrinsic (Ioo_subset_Icc_self hparameter)
  have hstateChart : globalGeodesicOrbit (I := I) (M := M)
      initialState parameter ∈ (chartAt (ModelProd H E) current).source := by
    simpa only [extChartAt_source] using hstateSource
  have hbaseChart := (TangentBundle.mem_chart_source_iff
    (globalGeodesicOrbit (I := I) (M := M) initialState parameter) current).mp
      hstateChart
  have hsource : fieldGeodesicVariation
      (I := I) (M := M) curve field parameter time ∈
        (extChartAt I current.1).source := by
    simpa only [fieldGeodesicVariation, geodesic, initialState, statePath,
      extChartAt_source] using hbaseChart
  have hflowDerivative : HasFDerivAt
      (fun nearby => package.coordinatePackage.jointFlow (nearby, parameter))
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial parameter) initial := by
    exact package.coordinatePackage.toChartLocalFlowPackage.jointFlow_initial_hasFDerivAt
      I M current.1 initial hinitial
        (⟨parameter, hparameter⟩ : Ioo
          (anchor - package.coordinatePackage.variation.ε)
          (anchor + package.coordinatePackage.variation.ε))
  have hcomposed := hflowDerivative.comp_hasDerivAt time
    hanchorCoordinate.hasDerivAt
  have hpositionDerivative :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt time hcomposed
  have hpositionDerivative' : HasDerivAt
      (fun nearby =>
        (package.coordinatePackage.jointFlow
          (anchorCoordinate nearby, parameter)).1)
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial parameter direction).1 time := by
    exact hpositionDerivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv rfl
  have hcoordinateDerivative :
      deriv (fun nearby => extChartAt I current.1
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) time =
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial parameter direction).1 := by
    rw [hcoordinateGerm.deriv_eq, hpositionDerivative'.deriv]
  have hpositionDifferentiable : DifferentiableAt ℝ
      (curveCoordinate (I := I) current.1
        (fun nearby => fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) time :=
    hcoordinateGerm.differentiableAt_iff.mpr hpositionDerivative'.differentiableAt
  have hvariationSmooth : ContMDiffAt 𝓘(ℝ, ℝ) I 2
      (fun nearby => fieldGeodesicVariation
        (I := I) (M := M) curve field parameter nearby) time := by
    have hinput : ContMDiffAt 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) 2
        (fun nearby => (statePath nearby, parameter)) time :=
      hstate.prodMk contMDiffAt_const
    have hflow := (globalGeodesicFlow_contMDiffAt_two
      (I := I) (M := M) initialState parameter).comp time hinput
    have hbase := (Bundle.contMDiffAt_proj
      (n := 2) (TangentSpace I)).comp time hflow
    simpa only [fieldGeodesicVariation, geodesic, globalGeodesicFlow,
      statePath, Function.comp_def] using hbase
  unfold fieldGeodesicVariationVelocity
  rw [curveVelocity_eq_modelToTangent_of_continuousAt
    (I := I) current.1
      (fun nearby => fieldGeodesicVariation
        (I := I) (M := M) curve field parameter nearby)
      time hvariationSmooth.continuousAt hsource hpositionDifferentiable]
  change Submission.GeodesicODE.modelToTangent I current.1
      (geodesic (I := I) (M := M) (curve time) (field time) parameter)
      (deriv (fun nearby => extChartAt I current.1
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) time) = _
  rw [hcoordinateDerivative]
  unfold chartLocalFlowVariationState
  rfl

theorem fieldGeodesicVariationVelocity_isJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    IsJacobiField (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M) (curve time) (field time))
      (fieldGeodesicVariationVelocity
        (I := I) (M := M) curve field time) := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) radial :=
    ⟨curve time, field time, rfl⟩
  have hradial : Continuous radial :=
    geodesic_continuous (I := I) (M := M) (curve time) (field time)
  apply (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor radial variation).mpr
  refine ⟨hgeodesic, fun anchor _ => ?_⟩
  let statePath : ℝ → TangentBundle I M := fun current => ⟨curve current, field current⟩
  let initialState : TangentBundle I M := statePath time
  let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let initial := anchorCoordinate time
  let direction := deriv anchorCoordinate time
  let localState := chartLocalFlowVariationState
    (I := I) (M := M) current.1 radial package.coordinatePackage initial direction
  let times := Ioo (anchor - package.coordinatePackage.variation.ε)
    (anchor + package.coordinatePackage.variation.ε)
  have hcenter : anchor ∈ times := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hinitial : initial ∈ package.coordinatePackage.stateDomain := by
    change extChartAt I.tangent current current ∈ package.coordinatePackage.stateDomain
    exact package.state₀_mem.2
  have hstateEq (parameter : ℝ) (hparameter : parameter ∈ times) :
      globalGeodesicOrbit (I := I) (M := M) initialState parameter =
        package.flow current parameter := by
    exact package.globalGeodesicOrbit_eq_anchored_flow
      (I := I) (M := M) package.state₀_mem hparameter
  have hsource : ∀ parameter ∈ times,
      radial parameter ∈ (extChartAt I current.1).source := by
    intro parameter hparameter
    have hstateSource : globalGeodesicOrbit (I := I) (M := M)
        initialState parameter ∈ (extChartAt I.tangent current).source := by
      rw [hstateEq parameter hparameter]
      exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
        package.state₀_mem (Ioo_subset_Icc_self hparameter)
    have hstateChart : globalGeodesicOrbit (I := I) (M := M)
        initialState parameter ∈ (chartAt (ModelProd H E) current).source := by
      simpa only [extChartAt_source] using hstateSource
    have hbaseChart := (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit (I := I) (M := M) initialState parameter) current).mp
        hstateChart
    simpa only [radial, geodesic, initialState, statePath,
      extChartAt_source] using hbaseChart
  have hcoordinate : ∀ parameter ∈ times,
      curveCoordinate (I := I) current.1 radial parameter =
        (package.coordinatePackage.jointFlow (initial, parameter)).1 := by
    intro parameter hparameter
    have hchart := package.extChartAt_flow package.state₀_mem (time := parameter)
    rw [← hstateEq parameter hparameter] at hchart
    exact congrArg Prod.fst hchart
  have hlocal : IsJacobiFieldOn (I := I) (M := M) cov htor radial
      localState.position times := by
    exact chartLocalFlowVariation_isJacobiFieldOn
      (I := I) (M := M) cov htor hmet current.1 radial
      package.coordinatePackage initial hinitial direction hgeodesic hradial
        hsource hcoordinate
  have heq : EqOn variation localState.position times := by
    simpa only [radial, variation, statePath, initialState, current, package,
      anchorState, anchorCoordinate, initial, direction, localState, times] using
      fieldGeodesicVariationVelocity_eq_local
        (I := I) (M := M) curve field time anchor hstate
  have hlocalState := (isJacobiFieldOn_iff_isJacobiStateOn
    (I := I) (M := M) cov htor radial localState.position times).mp hlocal
  have hlocalData := hlocalState.2 anchor hcenter
  have hpositionGerm : localState.position =ᶠ[𝓝 anchor] variation := by
    filter_upwards [isOpen_Ioo.mem_nhds hcenter] with parameter hparameter
    exact (heq hparameter).symm
  have hderivativeEqOn : EqOn
      (jacobiState radial localState.position).derivative
      (jacobiState radial variation).derivative times := by
    intro parameter hparameter
    apply covariantDerivativeAlong_congr_of_eventuallyEq
      (I := I) (M := M) radial localState.position variation parameter
    filter_upwards [isOpen_Ioo.mem_nhds hparameter] with nearby hnearby
    exact (heq hnearby).symm
  have hderivativeGerm :
      (jacobiState radial localState.position).derivative =ᶠ[𝓝 anchor]
        (jacobiState radial variation).derivative := by
    filter_upwards [isOpen_Ioo.mem_nhds hcenter] with parameter hparameter
    exact hderivativeEqOn hparameter
  exact isJacobiStateDataAt_congr_of_eventuallyEq
    (I := I) (M := M) cov htor radial
      (jacobiState radial localState.position) (jacobiState radial variation) anchor
      hpositionGerm hderivativeGerm hlocalData

set_option backward.isDefEq.respectTransparency false in
theorem fieldGeodesicVariationVelocity_covariantDerivative_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    covariantDerivativeAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) (curve time) (field time))
        (fieldGeodesicVariationVelocity
          (I := I) (M := M) curve field time) 0 =
      covariantDerivativeAlong (I := I) (M := M) curve field time := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  let statePath : ℝ → TangentBundle I M := fun current => ⟨curve current, field current⟩
  let initialState : TangentBundle I M := statePath time
  let current := globalGeodesicOrbit (I := I) (M := M) initialState 0
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current 0
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) 0
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let initial := anchorCoordinate time
  let direction := deriv anchorCoordinate time
  let localState := chartLocalFlowVariationState
    (I := I) (M := M) current.1 radial package.coordinatePackage initial direction
  let times := Ioo (0 - package.coordinatePackage.variation.ε)
    (0 + package.coordinatePackage.variation.ε)
  have hcenter : (0 : ℝ) ∈ times := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hinitial : initial ∈ package.coordinatePackage.stateDomain := by
    change extChartAt I.tangent current current ∈ package.coordinatePackage.stateDomain
    exact package.state₀_mem.2
  have hradial : Continuous radial :=
    geodesic_continuous (I := I) (M := M) (curve time) (field time)
  have hstateEq (parameter : ℝ) (hparameter : parameter ∈ times) :
      globalGeodesicOrbit (I := I) (M := M) initialState parameter =
        package.flow current parameter := by
    exact package.globalGeodesicOrbit_eq_anchored_flow
      (I := I) (M := M) package.state₀_mem hparameter
  have hsource : ∀ parameter ∈ times,
      radial parameter ∈ (extChartAt I current.1).source := by
    intro parameter hparameter
    have hstateSource : globalGeodesicOrbit (I := I) (M := M)
        initialState parameter ∈ (extChartAt I.tangent current).source := by
      rw [hstateEq parameter hparameter]
      exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
        package.state₀_mem (Ioo_subset_Icc_self hparameter)
    have hstateChart : globalGeodesicOrbit (I := I) (M := M)
        initialState parameter ∈ (chartAt (ModelProd H E) current).source := by
      simpa only [extChartAt_source] using hstateSource
    have hbaseChart := (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit (I := I) (M := M) initialState parameter) current).mp
        hstateChart
    simpa only [radial, geodesic, initialState, statePath,
      extChartAt_source] using hbaseChart
  have hcoordinate : ∀ parameter ∈ times,
      curveCoordinate (I := I) current.1 radial parameter =
        (package.coordinatePackage.jointFlow (initial, parameter)).1 := by
    intro parameter hparameter
    have hchart := package.extChartAt_flow package.state₀_mem (time := parameter)
    rw [← hstateEq parameter hparameter] at hchart
    exact congrArg Prod.fst hchart
  have hdata : IsJacobiStateDataAt (I := I) (M := M) cov htor radial
      localState 0 := by
    exact chartLocalFlowVariationState_data_on
      (I := I) (M := M) cov htor hmet current.1 radial
      package.coordinatePackage initial hinitial direction hradial hsource hcoordinate
        0 hcenter
  have heq : EqOn variation localState.position times := by
    simpa only [radial, variation, statePath, initialState, current, package,
      anchorState, anchorCoordinate, initial, direction, localState, times] using
      fieldGeodesicVariationVelocity_eq_local
        (I := I) (M := M) curve field time 0 hstate
  have hfieldGerm : variation =ᶠ[𝓝 (0 : ℝ)] localState.position := by
    filter_upwards [isOpen_Ioo.mem_nhds hcenter] with parameter hparameter
    exact heq hparameter
  have hcurrentEq : current = initialState :=
    globalGeodesicOrbit_initial (I := I) (M := M) initialState
  have hanchorSmooth : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2 anchorState time := by
    exact (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) initialState 0).comp time hstate
  have hanchorCoordinate : DifferentiableAt ℝ anchorCoordinate time := by
    have hchart : MDifferentiableAt I.tangent 𝓘(ℝ, E × E)
        (extChartAt I.tangent current) (anchorState time) := by
      apply mdifferentiableAt_extChartAt
      change current ∈ (chartAt (ModelProd H E) current).source
      exact mem_chart_source (ModelProd H E) current
    exact (hchart.comp time
      (hanchorSmooth.mdifferentiableAt (by norm_num))).differentiableAt
  have hanchorCoordinateEq : anchorCoordinate = fun nearby =>
      (curveCoordinate (I := I) (curve time) curve nearby,
        fieldAlongCoordinate (I := I) (curve time) curve field nearby) := by
    funext nearby
    dsimp only [anchorCoordinate, anchorState]
    rw [globalGeodesicOrbit_initial, hcurrentEq,
      Submission.GeodesicODE.extChartAt_tangent_apply]
    rfl
  have hpairDifferentiable : DifferentiableAt ℝ (fun nearby =>
      (curveCoordinate (I := I) (curve time) curve nearby,
        fieldAlongCoordinate (I := I) (curve time) curve field nearby)) time := by
    rw [← hanchorCoordinateEq]
    exact hanchorCoordinate
  have hbaseDifferentiable : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time :=
    (ContinuousLinearMap.fst ℝ E E).differentiableAt.comp time hpairDifferentiable
  have hfiberDifferentiable : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve field) time :=
    (ContinuousLinearMap.snd ℝ E E).differentiableAt.comp time hpairDifferentiable
  have hpairDerivative := hbaseDifferentiable.hasDerivAt.prodMk
    hfiberDifferentiable.hasDerivAt
  have hdirection : direction =
      (deriv (curveCoordinate (I := I) (curve time) curve) time,
        deriv (fieldAlongCoordinate (I := I) (curve time) curve field) time) := by
    dsimp only [direction]
    rw [hanchorCoordinateEq, hpairDerivative.deriv]
  have hinitialEq : initial =
      (curveCoordinate (I := I) (curve time) curve time,
        fieldAlongCoordinate (I := I) (curve time) curve field time) := by
    dsimp only [initial]
    rw [hanchorCoordinateEq]
  have hjointInitial : package.coordinatePackage.jointFlow (initial, 0) = initial := by
    calc
      package.coordinatePackage.jointFlow (initial, 0) =
          package.coordinatePackage.variation.flow (initial, 0) :=
        package.coordinatePackage.jointFlow_eq_flow (initial, 0)
          ⟨hinitial, Ioo_subset_Icc_self hcenter⟩
      _ = initial := package.coordinatePackage.flow_initial initial hinitial
  have hlocalValue : localState.derivative 0 =
      covariantDerivativeAlong (I := I) (M := M) curve field time := by
    unfold localState chartLocalFlowVariationState
    dsimp only
    rw [package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt_anchor
      I M current.1 initial hinitial]
    rw [hjointInitial, hdirection, hinitialEq]
    simp only [one_apply_eq_self, variationJacobiCoordinateState]
    rw [hcurrentEq]
    simp only [initialState, statePath, radial]
    rw [geodesic_initial]
    unfold covariantDerivativeAlong covariantDerivativeAlongInChart
    unfold covariantCoordinateDerivative
    congr 1
    rw [Submission.NormalNeighborhood.christoffel_symm
      I M (curve time) (curveCoordinate (I := I) (curve time) curve time)
      (mem_extChartAt_target (curve time))
      (fieldAlongCoordinate (I := I) (curve time) curve field time)
      (deriv (curveCoordinate (I := I) (curve time) curve) time)]
  calc
    covariantDerivativeAlong (I := I) (M := M) radial variation 0 =
        covariantDerivativeAlong (I := I) (M := M) radial localState.position 0 :=
      covariantDerivativeAlong_congr_of_eventuallyEq
        (I := I) (M := M) radial variation localState.position 0 hfieldGerm
    _ = localState.derivative 0 := hdata.2.2.1
    _ = covariantDerivativeAlong (I := I) (M := M) curve field time := hlocalValue

noncomputable def geodesicVariationJacobi
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    FieldAlong (I := I)
      (geodesic (I := I) (M := M) (curve time) (field time)) :=
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  (jacobiTransportState
    (I := I) (M := M) cov htor hmet radial 0
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time))
      (curveVelocity (I := I) curve time,
        covariantDerivativeAlong (I := I) (M := M) curve field time)).position

theorem geodesicVariationJacobi_isJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    IsJacobiField (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M) (curve time) (field time))
      (geodesicVariationJacobi
        (I := I) (M := M) cov htor hmet curve field time) := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) radial :=
    ⟨curve time, field time, rfl⟩
  simpa only [geodesicVariationJacobi, radial] using
    jacobiTransportState_position_isJacobiField
      (I := I) (M := M) cov htor hmet radial 0 hgeodesic
        (geodesic_continuous (I := I) (M := M) (curve time) (field time))
        (geodesic_curveCoordinate_contDiffAt_two
          (I := I) (M := M) (curve time) (field time))
        (curveVelocity (I := I) curve time,
          covariantDerivativeAlong (I := I) (M := M) curve field time)

@[simp] theorem geodesicVariationJacobi_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    geodesicVariationJacobi
      (I := I) (M := M) cov htor hmet curve field time 0 =
        curveVelocity (I := I) curve time := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  have hsource := congrArg Prod.fst (jacobiTransportState_source
    (I := I) (M := M) cov htor hmet radial 0
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time))
      (curveVelocity (I := I) curve time,
        covariantDerivativeAlong (I := I) (M := M) curve field time))
  simpa only [geodesicVariationJacobi, radial] using hsource

@[simp] theorem geodesicVariationJacobi_covariantDerivative_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    covariantDerivativeAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) (curve time) (field time))
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time) 0 =
      covariantDerivativeAlong (I := I) (M := M) curve field time := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let state := jacobiTransportState
    (I := I) (M := M) cov htor hmet radial 0
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time))
      (curveVelocity (I := I) curve time,
        covariantDerivativeAlong (I := I) (M := M) curve field time)
  have hdata := (jacobiTransportState_locallyData
    (I := I) (M := M) cov htor hmet radial 0
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time))
      (curveVelocity (I := I) curve time,
        covariantDerivativeAlong (I := I) (M := M) curve field time)
      0 (Set.mem_univ 0)).self_of_nhds
  have hsource := congrArg Prod.snd (jacobiTransportState_source
    (I := I) (M := M) cov htor hmet radial 0
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time))
      (curveVelocity (I := I) curve time,
        covariantDerivativeAlong (I := I) (M := M) curve field time))
  change covariantDerivativeAlong (I := I) (M := M) radial state.position 0 = _
  exact hdata.2.2.1.trans hsource

theorem fieldGeodesicVariationVelocity_eq_geodesicVariationJacobi
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    fieldGeodesicVariationVelocity
        (I := I) (M := M) curve field time =
      geodesicVariationJacobi
        (I := I) (M := M) cov htor hmet curve field time := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let actual := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  let prescribed := geodesicVariationJacobi
    (I := I) (M := M) cov htor hmet curve field time
  have hradial : Continuous radial :=
    geodesic_continuous (I := I) (M := M) (curve time) (field time)
  have hposition : ∀ parameter, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (radial parameter) radial) parameter :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) (curve time) (field time)
  have hactual : IsJacobiField (I := I) (M := M) cov htor radial actual :=
    fieldGeodesicVariationVelocity_isJacobiField
      (I := I) (M := M) cov htor hmet curve field time hstate
  have hprescribed : IsJacobiField
      (I := I) (M := M) cov htor radial prescribed :=
    geodesicVariationJacobi_isJacobiField
      (I := I) (M := M) cov htor hmet curve field time
  have hactualState := (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor radial actual).mp hactual
  have hprescribedState := (isJacobiField_iff_isJacobiState
    (I := I) (M := M) cov htor radial prescribed).mp hprescribed
  have hactualLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor radial (jacobiState radial actual) Set.univ := by
    intro parameter _
    exact Filter.Eventually.of_forall fun nearby =>
      hactualState.2 nearby (Set.mem_univ nearby)
  have hprescribedLocal : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor radial (jacobiState radial prescribed) Set.univ := by
    intro parameter _
    exact Filter.Eventually.of_forall fun nearby =>
      hprescribedState.2 nearby (Set.mem_univ nearby)
  funext parameter
  let first := min 0 parameter
  let last := max 0 parameter
  have hfirstLast : first ≤ last := min_le_max
  have hzero : (0 : ℝ) ∈ Icc first last :=
    ⟨min_le_left 0 parameter, le_max_left 0 parameter⟩
  have hparameter : parameter ∈ Icc first last :=
    ⟨min_le_right 0 parameter, le_max_right 0 parameter⟩
  have hactualLocalIcc : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor radial (jacobiState radial actual)
        (Icc first last) := by
    intro current _
    exact hactualLocal current (Set.mem_univ current)
  have hprescribedLocalIcc : IsLocallyJacobiStateOn
      (I := I) (M := M) cov htor radial (jacobiState radial prescribed)
        (Icc first last) := by
    intro current _
    exact hprescribedLocal current (Set.mem_univ current)
  have hinitialPosition : (jacobiState radial actual).position 0 =
      (jacobiState radial prescribed).position 0 := by
    simp only [jacobiState, actual, prescribed,
      fieldGeodesicVariationVelocity_zero, geodesicVariationJacobi_zero]
    rfl
  have hinitialDerivative : (jacobiState radial actual).derivative 0 =
      (jacobiState radial prescribed).derivative 0 := by
    change covariantDerivativeAlong (I := I) (M := M) radial actual 0 =
      covariantDerivativeAlong (I := I) (M := M) radial prescribed 0
    rw [show covariantDerivativeAlong (I := I) (M := M) radial actual 0 =
        covariantDerivativeAlong (I := I) (M := M) curve field time by
      exact fieldGeodesicVariationVelocity_covariantDerivative_zero
        (I := I) (M := M) cov htor hmet curve field time hstate]
    exact geodesicVariationJacobi_covariantDerivative_zero
      (I := I) (M := M) cov htor hmet curve field time |>.symm
  have heq := locallyJacobiStateOn_Icc_unique
    (I := I) (M := M) cov htor hmet radial hfirstLast hradial hposition
      (jacobiState radial actual) (jacobiState radial prescribed)
      hactualLocalIcc hprescribedLocalIcc 0 hzero
      hinitialPosition hinitialDerivative parameter hparameter
  exact heq.1

theorem geodesicVariationJacobiHalfNorm_hasSecondDerivAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ) :
    HasSecondDerivAt
      (fun parameter => (2 : ℝ)⁻¹ * inner ℝ
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time parameter)
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time parameter))
      (indexFormIntegrand (I := I) (M := M) cov htor curve field field time) 0 := by
  have hjacobi : IsJacobiField (I := I) (M := M) cov htor
      (geodesic (I := I) (M := M) (curve time) (field time))
      (geodesicVariationJacobi
        (I := I) (M := M) cov htor hmet curve field time) :=
    geodesicVariationJacobi_isJacobiField
      (I := I) (M := M) cov htor hmet curve field time
  have hsecond := hasSecondDerivAt_half_inner_jacobi
    (I := I) (M := M) cov htor hmet
      (geodesic (I := I) (M := M) (curve time) (field time))
      (geodesicVariationJacobi
        (I := I) (M := M) cov htor hmet curve field time) Set.univ 0
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (fun parameter => (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time) parameter).differentiableAt
          (by norm_num)) Filter.univ_mem hjacobi
  rw [geodesic_initial] at hsecond
  simpa only [geodesicVariationJacobi_zero,
    geodesicVariationJacobi_covariantDerivative_zero,
    geodesic_curveVelocity_zero, indexFormIntegrand] using hsecond

theorem fieldGeodesicVariationEnergyDensity_eq_jacobiHalfNorm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (parameter time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter time =
      (2 : ℝ)⁻¹ * inner ℝ
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time parameter)
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time parameter) := by
  unfold fieldGeodesicVariationEnergyDensity
  rw [fieldGeodesicVariationVelocity_eq_geodesicVariationJacobi
    (I := I) (M := M) cov htor hmet curve field time hstate]

theorem fieldGeodesicVariationEnergyDensity_hasSecondDerivAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    HasSecondDerivAt
      (fun parameter => fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter time)
      (indexFormIntegrand (I := I) (M := M) cov htor curve field field time) 0 := by
  have hdensity :
      (fun parameter => fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter time) =
      (fun parameter => (2 : ℝ)⁻¹ * inner ℝ
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time parameter)
        (geodesicVariationJacobi
          (I := I) (M := M) cov htor hmet curve field time parameter)) := by
    funext parameter
    exact fieldGeodesicVariationEnergyDensity_eq_jacobiHalfNorm
      (I := I) (M := M) cov htor hmet curve field parameter time hstate
  rw [hdensity]
  exact geodesicVariationJacobiHalfNorm_hasSecondDerivAt
    (I := I) (M := M) cov htor hmet curve field time

theorem fieldGeodesicVariationEnergyDensity_hasDerivAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time parameter : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    HasDerivAt
      (fun current => fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field current time)
      (fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field parameter time) parameter := by
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  let energy : ℝ → ℝ := fun current =>
    (2 : ℝ)⁻¹ * inner ℝ (variation current) (variation current)
  have hradial : Continuous radial :=
    geodesic_continuous (I := I) (M := M) (curve time) (field time)
  have hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (radial parameter) radial) parameter :=
    (geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) (curve time) (field time) parameter).differentiableAt
        (by norm_num)
  have hvariationJacobi : IsJacobiField
      (I := I) (M := M) cov htor radial variation :=
    fieldGeodesicVariationVelocity_isJacobiField
      (I := I) (M := M) cov htor hmet curve field time hstate
  have hvariationAt := hvariationJacobi.2 parameter (Set.mem_univ parameter)
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) radial parameter :=
    ⟨hradial.continuousAt, radial parameter, mem_extChartAt_source (radial parameter),
      hposition⟩
  have hvariationCoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (radial parameter) radial variation) parameter :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (radial parameter) radial variation parameter hradial
        (mem_extChartAt_source (radial parameter)) hcurveDifferentiable).mp
      hvariationAt.1.1
  have hinnerDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) radial variation variation parameter hradial.continuousAt
      hposition hvariationCoordinate hvariationCoordinate
  have hinnerDerivative := covariantDerivativeAlong_metric
    (I := I) (M := M) radial variation variation parameter hradial.continuousAt
      hposition hvariationCoordinate hvariationCoordinate
  have henergyDifferentiable : DifferentiableAt ℝ energy parameter :=
    (differentiableAt_const (c := (2 : ℝ)⁻¹)).mul hinnerDifferentiable
  apply henergyDifferentiable.hasDerivAt.congr_deriv
  dsimp only [energy]
  rw [deriv_const_mul, hinnerDerivative]
  · rw [real_inner_comm (variation parameter)
      (covariantDerivativeAlong (I := I) (M := M) radial variation parameter)]
    change (2 : ℝ)⁻¹ * _ = fieldGeodesicVariationEnergyFirstDerivative
      (I := I) (M := M) curve field parameter time
    unfold fieldGeodesicVariationEnergyFirstDerivative
    dsimp only [radial, variation]
    ring_nf
    exact real_inner_comm _ _
  · exact hinnerDifferentiable

theorem fieldGeodesicVariationEnergyFirstDerivative_hasDerivAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time parameter : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    HasDerivAt
      (fun current => fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field current time)
      (fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve field parameter time) parameter := by
  let density : ℝ → ℝ := fun current =>
    fieldGeodesicVariationEnergyDensity
      (I := I) (M := M) curve field current time
  have hderivEq : deriv density =
      fun current => fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field current time := by
    funext current
    exact (fieldGeodesicVariationEnergyDensity_hasDerivAt
      (I := I) (M := M) cov htor hmet curve field time current hstate).deriv
  have hradialSecond := hasSecondDerivAt_half_inner_jacobi
    (I := I) (M := M) cov htor hmet
      (geodesic (I := I) (M := M) (curve time) (field time))
      (fieldGeodesicVariationVelocity (I := I) (M := M) curve field time)
      Set.univ parameter
      (geodesic_continuous (I := I) (M := M) (curve time) (field time))
      (fun current => (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) (curve time) (field time) current).differentiableAt
          (by norm_num)) Filter.univ_mem
      (fieldGeodesicVariationVelocity_isJacobiField
        (I := I) (M := M) cov htor hmet curve field time hstate)
  unfold HasSecondDerivAt at hradialSecond
  have hradialSecond' : HasDerivAt (deriv density)
      (fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve field parameter time) parameter := by
    simpa only [density, fieldGeodesicVariationEnergyDensity,
      fieldGeodesicVariationEnergySecondDerivative] using hradialSecond
  exact hradialSecond'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun current => (congrFun hderivEq current).symm)

theorem fieldGeodesicVariationEnergySecondDerivative_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve field 0 time =
      indexFormIntegrand (I := I) (M := M) cov htor curve field field time := by
  have hfirst := fieldGeodesicVariationEnergyFirstDerivative_hasDerivAt
    (I := I) (M := M) cov htor hmet curve field time 0 hstate
  let density : ℝ → ℝ := fun current =>
    fieldGeodesicVariationEnergyDensity
      (I := I) (M := M) curve field current time
  have hderivEq : deriv density =
      fun current => fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field current time := by
    funext current
    exact (fieldGeodesicVariationEnergyDensity_hasDerivAt
      (I := I) (M := M) cov htor hmet curve field time current hstate).deriv
  have hsecondRaw := fieldGeodesicVariationEnergyDensity_hasSecondDerivAt
    (I := I) (M := M) cov htor hmet curve field time hstate
  have hsecond : HasDerivAt
      (fun current => fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field current time)
      (indexFormIntegrand (I := I) (M := M) cov htor curve field field time) 0 :=
    hsecondRaw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun current => (congrFun hderivEq current).symm)
  exact hfirst.unique hsecond

structure FieldGeodesicVariationDomination
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (first last : ℝ) where
  neighborhood : Set ℝ
  firstDerivative : ℝ → ℝ → ℝ
  firstBound : ℝ → ℝ
  secondBound : ℝ → ℝ
  neighborhood_open : IsOpen neighborhood
  zero_mem : (0 : ℝ) ∈ neighborhood
  density_measurable : ∀ parameter ∈ neighborhood,
    AEStronglyMeasurable
      (fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter)
      (volume.restrict (uIoc first last))
  density_integrable : ∀ parameter ∈ neighborhood,
    IntervalIntegrable
      (fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter) volume first last
  first_measurable : ∀ parameter ∈ neighborhood,
    AEStronglyMeasurable (firstDerivative parameter)
      (volume.restrict (uIoc first last))
  second_measurable : AEStronglyMeasurable
    (indexFormIntegrand (I := I) (M := M) cov htor curve field field)
    (volume.restrict (uIoc first last))
  density_lipschitz : ∀ᵐ time ∂volume, time ∈ uIoc first last →
    LipschitzOnWith (Real.nnabs (firstBound time))
      (fun parameter => fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter time) neighborhood
  first_lipschitz : ∀ᵐ time ∂volume, time ∈ uIoc first last →
    LipschitzOnWith (Real.nnabs (secondBound time))
      (fun parameter => firstDerivative parameter time) neighborhood
  firstBound_integrable : IntervalIntegrable firstBound volume first last
  secondBound_integrable : IntervalIntegrable secondBound volume first last
  density_hasDerivAt : ∀ parameter ∈ neighborhood,
    ∀ᵐ time ∂volume, time ∈ uIoc first last →
      HasDerivAt
        (fun current => fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve field current time)
        (firstDerivative parameter time) parameter
  first_hasDerivAt : ∀ᵐ time ∂volume, time ∈ uIoc first last →
    HasDerivAt (fun parameter => firstDerivative parameter time)
      (indexFormIntegrand (I := I) (M := M) cov htor curve field field time) 0

theorem nonempty_fieldGeodesicVariationDomination_of_continuousOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (first last radius : ℝ)
    (hradius : 0 < radius) (firstDerivative secondDerivative : ℝ → ℝ → ℝ)
    (hdensityContinuous : ContinuousOn
      (fun input : ℝ × ℝ => fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field input.1 input.2)
      (Icc (-radius) radius ×ˢ uIcc first last))
    (hfirstContinuous : ContinuousOn
      (fun input : ℝ × ℝ => firstDerivative input.1 input.2)
      (Icc (-radius) radius ×ˢ uIcc first last))
    (hsecondContinuous : ContinuousOn
      (fun input : ℝ × ℝ => secondDerivative input.1 input.2)
      (Icc (-radius) radius ×ˢ uIcc first last))
    (hdensityDerivative : ∀ parameter ∈ Icc (-radius) radius,
      ∀ time ∈ uIcc first last, HasDerivAt
        (fun current => fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve field current time)
        (firstDerivative parameter time) parameter)
    (hfirstDerivative : ∀ parameter ∈ Icc (-radius) radius,
      ∀ time ∈ uIcc first last, HasDerivAt
        (fun current => firstDerivative current time)
        (secondDerivative parameter time) parameter)
    (hsecondZero : ∀ time ∈ uIcc first last, secondDerivative 0 time =
      indexFormIntegrand (I := I) (M := M) cov htor curve field field time) :
    Nonempty (FieldGeodesicVariationDomination
      (I := I) (M := M) cov htor curve field first last) := by
  let parameterSet : Set ℝ := Icc (-radius) radius
  let timeSet : Set ℝ := uIcc first last
  let neighborhood : Set ℝ := Ioo (-radius) radius
  have hzero : (0 : ℝ) ∈ neighborhood := by
    constructor <;> linarith
  have hcompact : IsCompact (parameterSet ×ˢ timeSet) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨rawFirstBound, hrawFirstBound⟩ :=
    hcompact.exists_bound_of_continuousOn hfirstContinuous
  obtain ⟨rawSecondBound, hrawSecondBound⟩ :=
    hcompact.exists_bound_of_continuousOn hsecondContinuous
  let firstBound : ℝ := max rawFirstBound 0
  let secondBound : ℝ := max rawSecondBound 0
  have hfirstBoundNonnegative : 0 ≤ firstBound := le_max_right _ _
  have hsecondBoundNonnegative : 0 ≤ secondBound := le_max_right _ _
  have hdensitySlice (parameter : ℝ) (hparameter : parameter ∈ neighborhood) :
      ContinuousOn (fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter) timeSet := by
    have hinput : ContinuousOn (fun time : ℝ => (parameter, time)) timeSet :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp := hdensityContinuous.comp hinput
      (fun time htime => ⟨Ioo_subset_Icc_self hparameter, htime⟩)
    simpa only [Function.comp_def] using hcomp
  have hfirstSlice (parameter : ℝ) (hparameter : parameter ∈ neighborhood) :
      ContinuousOn (firstDerivative parameter) timeSet := by
    have hinput : ContinuousOn (fun time : ℝ => (parameter, time)) timeSet :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp := hfirstContinuous.comp hinput
      (fun time htime => ⟨Ioo_subset_Icc_self hparameter, htime⟩)
    simpa only [Function.comp_def] using hcomp
  have hsecondSlice : ContinuousOn (secondDerivative 0) timeSet := by
    have hinput : ContinuousOn (fun time : ℝ => ((0 : ℝ), time)) timeSet :=
      continuousOn_const.prodMk continuousOn_id
    have hzeroIcc : (0 : ℝ) ∈ parameterSet := by
      constructor <;> linarith
    have hcomp := hsecondContinuous.comp hinput
      (fun time htime => ⟨hzeroIcc, htime⟩)
    simpa only [Function.comp_def] using hcomp
  refine ⟨{
    neighborhood := neighborhood
    firstDerivative := firstDerivative
    firstBound := fun _ => firstBound
    secondBound := fun _ => secondBound
    neighborhood_open := isOpen_Ioo
    zero_mem := hzero
    density_measurable := ?_
    density_integrable := ?_
    first_measurable := ?_
    second_measurable := ?_
    density_lipschitz := ?_
    first_lipschitz := ?_
    firstBound_integrable := intervalIntegrable_const
    secondBound_integrable := intervalIntegrable_const
    density_hasDerivAt := ?_
    first_hasDerivAt := ?_ }⟩
  · intro parameter hparameter
    exact (hdensitySlice parameter hparameter).mono uIoc_subset_uIcc
      |>.aestronglyMeasurable measurableSet_uIoc
  · intro parameter hparameter
    exact (hdensitySlice parameter hparameter).intervalIntegrable
  · intro parameter hparameter
    exact (hfirstSlice parameter hparameter).mono uIoc_subset_uIcc
      |>.aestronglyMeasurable measurableSet_uIoc
  · apply (hsecondSlice.congr fun time htime => (hsecondZero time htime).symm).mono
      uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [] with time htime
    have htimeSet : time ∈ timeSet := uIoc_subset_uIcc htime
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun parameter => firstDerivative parameter time)
      (convex_Ioo (-radius) radius) ?_ ?_
    · intro parameter hparameter
      exact (hdensityDerivative parameter (Ioo_subset_Icc_self hparameter)
        time htimeSet).hasDerivWithinAt
    · intro parameter hparameter
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs,
        abs_of_nonneg hfirstBoundNonnegative]
      exact (hrawFirstBound (parameter, time)
        ⟨Ioo_subset_Icc_self hparameter, htimeSet⟩).trans (le_max_left _ _)
  · filter_upwards [] with time htime
    have htimeSet : time ∈ timeSet := uIoc_subset_uIcc htime
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun parameter => secondDerivative parameter time)
      (convex_Ioo (-radius) radius) ?_ ?_
    · intro parameter hparameter
      exact (hfirstDerivative parameter (Ioo_subset_Icc_self hparameter)
        time htimeSet).hasDerivWithinAt
    · intro parameter hparameter
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs,
        abs_of_nonneg hsecondBoundNonnegative]
      exact (hrawSecondBound (parameter, time)
        ⟨Ioo_subset_Icc_self hparameter, htimeSet⟩).trans (le_max_left _ _)
  · intro parameter hparameter
    filter_upwards [] with time htime
    exact hdensityDerivative parameter (Ioo_subset_Icc_self hparameter)
      time (uIoc_subset_uIcc htime)
  · filter_upwards [] with time htime
    exact (hfirstDerivative 0 (by constructor <;> linarith) time
      (uIoc_subset_uIcc htime)).congr_deriv
        (hsecondZero time (uIoc_subset_uIcc htime))

theorem fieldGeodesicVariationEnergy_hasSecondDerivAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (first last : ℝ)
    (hdomination : FieldGeodesicVariationDomination
      (I := I) (M := M) cov htor curve field first last) :
    HasSecondDerivAt
      (fieldGeodesicVariationEnergy (I := I) (M := M) curve field first last)
      (indexForm (I := I) (M := M) cov htor curve first last field field) 0 := by
  have hsecond := intervalIntegral_hasSecondDerivAt_of_dominated_loc_of_lip
    hdomination.neighborhood_open hdomination.zero_mem
    hdomination.density_measurable hdomination.density_integrable
    hdomination.first_measurable hdomination.second_measurable
    hdomination.density_lipschitz hdomination.first_lipschitz
    hdomination.firstBound_integrable hdomination.secondBound_integrable
    hdomination.density_hasDerivAt hdomination.first_hasDerivAt
  change HasSecondDerivAt
    (fun parameter => ∫ time in first..last,
      fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter time)
    (∫ time in first..last,
      indexFormIntegrand (I := I) (M := M) cov htor curve field field time) 0
  exact hsecond

theorem fieldGeodesicVariationEnergy_hasSecondDerivAt_of_nonempty_domination
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (first last : ℝ)
    (hdomination : Nonempty (FieldGeodesicVariationDomination
      (I := I) (M := M) cov htor curve field first last)) :
    HasSecondDerivAt
      (fieldGeodesicVariationEnergy (I := I) (M := M) curve field first last)
      (indexForm (I := I) (M := M) cov htor curve first last field field) 0 := by
  rcases hdomination with ⟨domination⟩
  exact fieldGeodesicVariationEnergy_hasSecondDerivAt
    (I := I) (M := M) cov htor curve field first last domination

noncomputable def IsEnergyStationaryNear (energy : ℝ → ℝ) (parameter : ℝ) : Prop :=
  ∀ᶠ current in 𝓝 parameter, HasDerivAt energy 0 current

theorem chartLocalFlowEnergy_stationaryNear_of_endpoints_fixed_near
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ} (hfirstLast : first ≤ last)
    (htimeWindow : Icc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hfixedFirst : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, first)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, first)).1))
    (hfixedLast : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, last)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, last)).1)) :
    IsEnergyStationaryNear
      (chartLocalFlowEnergy
        (I := I) (M := M) p package.toChartLocalFlowPackage
          initial direction first last) 0 := by
  have hdomain := chartLocalFlowParameterDomain_mem_nhds
    (I := I) (M := M) p package.toChartLocalFlowPackage initial hinitial direction
  filter_upwards [hdomain, hfixedFirst.eventuallyEq_nhds,
    hfixedLast.eventuallyEq_nhds] with current hcurrent hcurrentFirst hcurrentLast
  let lower := package.toChartLocalFlowPackage
  let shifted := initial + current • direction
  let curve := chartLocalFlowCurve (I := I) (M := M) p lower shifted
  have hcentral : HasDerivAt
      (chartLocalFlowEnergy
        (I := I) (M := M) p lower shifted direction first last) 0 0 := by
    apply chartLocalFlow_firstVariation_zero_of_endpoints_fixed_near
      (I := I) (M := M) cov htor hmet p curve package shifted hcurrent direction
        hfirstLast htimeWindow
    · exact chartLocalFlowCurve_continuous
        (I := I) (M := M) p lower shifted hcurrent
    · intro time _
      exact chartLocalFlowCurve_mem_source
        (I := I) (M := M) p lower shifted hcurrent time
    · intro time _
      exact chartLocalFlowCurve_coordinate
        (I := I) (M := M) p lower shifted hcurrent time
    · exact chartLocalFlow_endpoint_fixed_near_shift
        (I := I) (M := M) p lower initial direction first current hcurrentFirst
    · exact chartLocalFlow_endpoint_fixed_near_shift
        (I := I) (M := M) p lower initial direction last current hcurrentLast
  have htranslation : HasDerivAt (fun parameter : ℝ => parameter - current) 1 current := by
    simpa only [id_eq] using (hasDerivAt_id current).sub_const current
  have hcentralAt : HasDerivAt
      (chartLocalFlowEnergy
        (I := I) (M := M) p lower shifted direction first last) 0
      ((fun parameter : ℝ => parameter - current) current) := by
    simpa only [sub_self] using hcentral
  have htranslated : HasDerivAt
      ((chartLocalFlowEnergy
        (I := I) (M := M) p lower shifted direction first last) ∘
          fun parameter : ℝ => parameter - current) 0 current := by
    simpa only [zero_mul] using hcentralAt.comp
      (h := fun parameter : ℝ => parameter - current) current htranslation
  apply htranslated.congr_of_eventuallyEq
  filter_upwards [] with parameter
  simpa only [Function.comp_apply, lower, shifted] using
    chartLocalFlowEnergy_shift_sub
      (I := I) (M := M) p package.toChartLocalFlowPackage initial direction
        first last current parameter

theorem hasSecondDerivAt_zero_of_stationaryNear
    (energy : ℝ → ℝ) (parameter : ℝ)
    (hstationary : IsEnergyStationaryNear energy parameter) :
    HasSecondDerivAt energy 0 parameter := by
  have hderivZero : (fun current => deriv energy current) =ᶠ[𝓝 parameter]
      (fun _ => 0) := by
    filter_upwards [hstationary] with current hcurrent
    exact hcurrent.deriv
  exact (hasDerivAt_const parameter (0 : ℝ)).congr_of_eventuallyEq hderivZero

theorem indexForm_self_eq_zero_of_jacobi_fixedEndpoints
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hjacobiFirst : jacobi first = 0) (hjacobiLast : jacobi last = 0)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi jacobi) :
    indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi = 0 := by
  have hboundary := indexForm_jacobi_right
    (I := I) (M := M) cov htor hmet curve jacobi jacobi hfirstLast
      hcurve hposition (fun time htime => (hjacobi.2 time htime).1.1)
      hjacobi hintegrable
  simpa only [hjacobiFirst, hjacobiLast, inner_zero_left, sub_self] using hboundary

theorem hasSecondDerivAt_eq_indexForm_of_stationaryNear_of_fixedEndpointJacobi
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (energy : ℝ → ℝ) (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hstationary : IsEnergyStationaryNear energy 0)
    (hjacobiFirst : jacobi first = 0) (hjacobiLast : jacobi last = 0)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi jacobi) :
    HasSecondDerivAt energy
      (indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi) 0 := by
  have hindexZero := indexForm_self_eq_zero_of_jacobi_fixedEndpoints
    (I := I) (M := M) cov htor hmet curve jacobi hfirstLast
      hjacobiFirst hjacobiLast hcurve hposition hjacobi hintegrable
  exact (hasSecondDerivAt_zero_of_stationaryNear energy 0 hstationary).congr_deriv
    hindexZero.symm

theorem chartLocalFlowEnergy_hasSecondDerivAt_eq_indexForm_of_endpoints_fixed_near
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (direction : E × E) {first last : ℝ} (hfirstLast : first ≤ last)
    (htimeWindow : Icc first last ⊆ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε))
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε), curve time ∈ (extChartAt I p).source)
    (hcoordinate : ∀ time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε),
        curveCoordinate (I := I) p curve time =
          (package.jointFlow (initial, time)).1)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfixedFirst : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, first)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, first)).1))
    (hfixedLast : (fun parameter =>
      (package.jointFlow (initial + parameter • direction, last)).1) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (package.jointFlow (initial, last)).1))
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position) :
    HasSecondDerivAt
      (chartLocalFlowEnergy
        (I := I) (M := M) p package.toChartLocalFlowPackage
          initial direction first last)
      (indexForm (I := I) (M := M) cov htor curve first last
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position
        (chartLocalFlowVariationState
          (I := I) (M := M) p curve package initial direction).position) 0 := by
  let variation := (chartLocalFlowVariationState
    (I := I) (M := M) p curve package initial direction).position
  have hfirstTime := htimeWindow ⟨le_rfl, hfirstLast⟩
  have hlastTime := htimeWindow ⟨hfirstLast, le_rfl⟩
  have hvariationFirst : variation first = 0 :=
    chartLocalFlowVariationState_position_eq_zero_of_endpoint_fixed
      (I := I) (M := M) p curve package initial hinitial direction first
        hfirstTime (hsource first hfirstTime) hfixedFirst
  have hvariationLast : variation last = 0 :=
    chartLocalFlowVariationState_position_eq_zero_of_endpoint_fixed
      (I := I) (M := M) p curve package initial hinitial direction last
        hlastTime (hsource last hlastTime) hfixedLast
  have hjacobiOpen := chartLocalFlowVariation_isJacobiFieldOn
    (I := I) (M := M) cov htor hmet p curve package initial hinitial direction
      hgeodesic hcurve hsource hcoordinate
  have hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve variation (Icc first last) := by
    exact ⟨hjacobiOpen.1,
      fun time htime => hjacobiOpen.2 time (htimeWindow htime)⟩
  apply hasSecondDerivAt_eq_indexForm_of_stationaryNear_of_fixedEndpointJacobi
    (I := I) (M := M) cov htor hmet
      (chartLocalFlowEnergy
        (I := I) (M := M) p package.toChartLocalFlowPackage
          initial direction first last)
      curve variation hfirstLast
  · exact chartLocalFlowEnergy_stationaryNear_of_endpoints_fixed_near
      (I := I) (M := M) cov htor hmet p package initial hinitial direction
        hfirstLast htimeWindow hfixedFirst hfixedLast
  · exact hvariationFirst
  · exact hvariationLast
  · exact hcurve
  · exact hposition
  · exact hjacobi
  · exact hintegrable

theorem indexForm_smul_jacobi_eq_integral_deriv_sq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    (scalar : ℝ → ℝ) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hscalar : ∀ time ∈ Icc first last, DifferentiableAt ℝ scalar time)
    (hscalarFirst : scalar first = 0) (hscalarLast : scalar last = 0)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => deriv scalar time ^ 2 * inner ℝ (jacobi time) (jacobi time))
      volume first last)
    (hjacobiSquareIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi
        (fun time => scalar time ^ 2 • jacobi time))
    (hsquareJacobiIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (fun time => scalar time ^ 2 • jacobi time) jacobi) :
    indexForm (I := I) (M := M) cov htor curve first last
        (fun time => scalar time • jacobi time)
        (fun time => scalar time • jacobi time) =
      ∫ time in first..last,
        deriv scalar time ^ 2 * inner ℝ (jacobi time) (jacobi time) := by
  have huIcc : uIcc first last = Icc first last := uIcc_of_le hfirstLast
  have hcurveDifferentiable : ∀ time ∈ Icc first last,
      CurveDifferentiableAt (I := I) curve time := by
    intro time htime
    exact ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      hposition time htime⟩
  have hsquareDifferentiable : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (fun current => scalar current ^ 2 • jacobi current) time := by
    intro time htime
    exact fieldAlongDifferentiableAt_smul
      (I := I) curve jacobi (fun current => scalar current ^ 2) time hcurve
        (hcurveDifferentiable time htime) (hjacobi.2 time htime).1.1
        ((hscalar time htime).pow 2)
  have hcrossRight : indexForm
      (I := I) (M := M) cov htor curve first last
        (fun time => scalar time ^ 2 • jacobi time) jacobi = 0 := by
    have hboundary := indexForm_jacobi_right
      (I := I) (M := M) cov htor hmet curve
        (fun time => scalar time ^ 2 • jacobi time) jacobi hfirstLast
        hcurve hposition hsquareDifferentiable hjacobi hsquareJacobiIntegrable
    simpa only [hscalarFirst, hscalarLast, zero_pow (by norm_num : 2 ≠ 0),
      zero_smul, inner_zero_left, sub_self] using hboundary
  have hcrossLeft : indexForm
      (I := I) (M := M) cov htor curve first last jacobi
        (fun time => scalar time ^ 2 • jacobi time) = 0 := by
    rw [indexForm_symm (I := I) (M := M) cov htor hmet]
    exact hcrossRight
  unfold indexForm
  calc
    (∫ time in first..last,
        indexFormIntegrand (I := I) (M := M) cov htor curve
          (fun current => scalar current • jacobi current)
          (fun current => scalar current • jacobi current) time) =
        ∫ time in first..last,
          (deriv scalar time ^ 2 * inner ℝ (jacobi time) (jacobi time) +
            indexFormIntegrand (I := I) (M := M) cov htor curve jacobi
              (fun current => scalar current ^ 2 • jacobi current) time) := by
      apply intervalIntegral.integral_congr
      intro time htime
      have htimeIcc : time ∈ Icc first last := by
        simpa only [huIcc] using htime
      exact indexFormIntegrand_smul_self_eq
        (I := I) (M := M) cov htor curve jacobi scalar time hcurve
          (hcurveDifferentiable time htimeIcc) (hjacobi.2 time htimeIcc).1.1
          (hscalar time htimeIcc)
    _ = (∫ time in first..last,
          deriv scalar time ^ 2 * inner ℝ (jacobi time) (jacobi time)) +
        indexForm (I := I) (M := M) cov htor curve first last jacobi
          (fun time => scalar time ^ 2 • jacobi time) := by
      exact intervalIntegral.integral_add hsquareIntegrable hjacobiSquareIntegrable
    _ = _ := by rw [hcrossLeft, add_zero]

theorem indexForm_smul_jacobi_nonnegative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    (scalar : ℝ → ℝ) {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hscalar : ∀ time ∈ Icc first last, DifferentiableAt ℝ scalar time)
    (hscalarFirst : scalar first = 0) (hscalarLast : scalar last = 0)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => deriv scalar time ^ 2 * inner ℝ (jacobi time) (jacobi time))
      volume first last)
    (hjacobiSquareIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi
        (fun time => scalar time ^ 2 • jacobi time))
    (hsquareJacobiIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (fun time => scalar time ^ 2 • jacobi time) jacobi) :
    0 ≤ indexForm (I := I) (M := M) cov htor curve first last
      (fun time => scalar time • jacobi time)
      (fun time => scalar time • jacobi time) := by
  rw [indexForm_smul_jacobi_eq_integral_deriv_sq
    (I := I) (M := M) cov htor hmet curve jacobi scalar hfirstLast
      hcurve hposition hjacobi hscalar hscalarFirst hscalarLast
      hsquareIntegrable hjacobiSquareIntegrable hsquareJacobiIntegrable]
  apply intervalIntegral.integral_nonneg hfirstLast
  intro time _
  exact mul_nonneg (sq_nonneg _) real_inner_self_nonneg

theorem indexForm_decompose_add
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M) (first last : ℝ)
    (variation firstField secondField : FieldAlong (I := I) curve)
    (hvariation : variation = fun time => firstField time + secondField time)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfirst : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time)
    (hfirstFirst : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last firstField firstField)
    (hfirstSecond : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last firstField secondField)
    (hsecondFirst : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last secondField firstField)
    (hsecondSecond : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last secondField secondField) :
    indexForm (I := I) (M := M) cov htor curve first last variation variation =
      (indexForm (I := I) (M := M) cov htor curve first last firstField firstField +
        indexForm (I := I) (M := M) cov htor curve first last firstField secondField) +
      (indexForm (I := I) (M := M) cov htor curve first last secondField firstField +
        indexForm
          (I := I) (M := M) cov htor curve first last secondField secondField) := by
  rw [hvariation]
  unfold indexForm
  calc
    (∫ time in first..last, indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => firstField current + secondField current)
        (fun current => firstField current + secondField current) time) =
        ∫ time in first..last,
          (indexFormIntegrand
              (I := I) (M := M) cov htor curve firstField firstField time +
            indexFormIntegrand
              (I := I) (M := M) cov htor curve firstField secondField time) +
          (indexFormIntegrand
              (I := I) (M := M) cov htor curve secondField firstField time +
            indexFormIntegrand
              (I := I) (M := M) cov htor curve secondField secondField time) := by
      apply intervalIntegral.integral_congr
      intro time htime
      calc
        indexFormIntegrand (I := I) (M := M) cov htor curve
            (fun current => firstField current + secondField current)
            (fun current => firstField current + secondField current) time =
          indexFormIntegrand (I := I) (M := M) cov htor curve firstField
              (fun current => firstField current + secondField current) time +
            indexFormIntegrand (I := I) (M := M) cov htor curve secondField
              (fun current => firstField current + secondField current) time :=
            indexFormIntegrand_add_left
              (I := I) (M := M) cov htor curve firstField secondField
                (fun current => firstField current + secondField current) time hcurve
                (hcurveDifferentiable time htime) (hfirst time htime) (hsecond time htime)
        _ = _ := by
          rw [indexFormIntegrand_add_right
              (I := I) (M := M) cov htor curve firstField firstField secondField time hcurve
                (hcurveDifferentiable time htime) (hfirst time htime) (hsecond time htime),
            indexFormIntegrand_add_right
              (I := I) (M := M) cov htor curve secondField firstField secondField time hcurve
                (hcurveDifferentiable time htime) (hfirst time htime) (hsecond time htime)]
    _ = _ := by
      rw [intervalIntegral.integral_add (hfirstFirst.add hfirstSecond)
          (hsecondFirst.add hsecondSecond),
        intervalIntegral.integral_add hfirstFirst hfirstSecond,
        intervalIntegral.integral_add hsecondFirst hsecondSecond]

theorem indexForm_jacobi_minimizes_of_nonnegative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi difference : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hvariation : variation = fun time => jacobi time + difference time)
    (hdifferenceFirst : difference first = 0)
    (hdifferenceLast : difference last = 0)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hdifference : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve difference time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hjacobiJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi jacobi)
    (hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi difference)
    (hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last difference jacobi)
    (hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last difference difference)
    (hnonnegative :
      0 ≤ indexForm
        (I := I) (M := M) cov htor curve first last difference difference) :
    indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi ≤
      indexForm (I := I) (M := M) cov htor curve first last variation variation := by
  have huIcc : uIcc first last = Icc first last := uIcc_of_le hfirstLast
  have hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time := by
    intro time htime
    have htimeIcc : time ∈ Icc first last := by simpa only [huIcc] using htime
    exact ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      hposition time htimeIcc⟩
  have hjacobiDifferentiable : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobi time := by
    intro time htime
    exact (hjacobi.2 time (by simpa only [huIcc] using htime)).1.1
  have hdifferenceDifferentiable : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve difference time := by
    intro time htime
    exact hdifference time (by simpa only [huIcc] using htime)
  have hdecomposition := indexForm_decompose_add
    (I := I) (M := M) cov htor curve first last variation jacobi difference hvariation
      hcurve hcurveDifferentiable hjacobiDifferentiable hdifferenceDifferentiable
      hjacobiJacobi hjacobiDifference hdifferenceJacobi hdifferenceDifference
  have hcrossRight :
      indexForm (I := I) (M := M) cov htor curve first last difference jacobi = 0 := by
    have hboundary := indexForm_jacobi_right
      (I := I) (M := M) cov htor hmet curve difference jacobi hfirstLast hcurve hposition
        hdifference hjacobi hdifferenceJacobi
    simpa only [hdifferenceFirst, hdifferenceLast, inner_zero_left, sub_self] using hboundary
  have hcrossLeft :
      indexForm (I := I) (M := M) cov htor curve first last jacobi difference = 0 := by
    rw [indexForm_symm (I := I) (M := M) cov htor hmet]
    exact hcrossRight
  have hidentity :
      indexForm (I := I) (M := M) cov htor curve first last variation variation =
        indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi +
          indexForm
            (I := I) (M := M) cov htor curve first last difference difference := by
    simpa only [hcrossLeft, hcrossRight, add_zero, zero_add] using hdecomposition
  rw [hidentity]
  exact le_add_of_nonneg_right hnonnegative

set_option maxHeartbeats 1000000 in
theorem indexForm_jacobi_minimizes_before_conjugate
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi difference : FieldAlong (I := I) curve)
    {source last : ℝ} (hsourceLast : source < last)
    (hvariation : variation = fun time => jacobi time + difference time)
    (hdifferenceSource : difference source = 0)
    (hdifferenceLast : difference last = 0)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hnoConjugate : HasNoConjugateTimesOn
      (I := I) (M := M) cov htor curve source times)
    (hintervalTimes : Ioc source last ⊆ times)
    (hdifference : ∀ time ∈ Icc source last,
      FieldAlongDifferentiableAt (I := I) curve difference time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc source last))
    (hjacobiJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi jacobi)
    (hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi difference)
    (hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last difference jacobi)
    (hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last difference difference)
    (hsquareIntegrable :
      let hinjective :=
        (hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
          (I := I) (M := M) cov htor hmet curve source times hgeodesic hcurve
            hposition).mp hnoConjugate
      ∀ first ∈ Ioc source last, IntervalIntegrable
        (fun time => inner ℝ
          (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective difference) time)
          (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective difference) time)) volume first last) :
    indexForm (I := I) (M := M) cov htor curve source last jacobi jacobi ≤
      indexForm (I := I) (M := M) cov htor curve source last variation variation := by
  let hinjective :=
    (hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hgeodesic hcurve
        hposition).mp hnoConjugate
  change (∀ first ∈ Ioc source last, IntervalIntegrable
    (fun time => inner ℝ
      (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective difference) time)
      (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective difference) time)) volume first last) at hsquareIntegrable
  have hnonnegative : 0 ≤ indexForm
      (I := I) (M := M) cov htor curve source last difference difference := by
    apply indexForm_nonnegative_of_zeroInitialJacobiCoordinatesOn
      (I := I) (M := M) cov htor hmet curve hsourceLast hgeodesic hcurve hposition
        times htimesOpen hinjective hintervalTimes difference
        (hdifference source ⟨le_rfl, hsourceLast.le⟩) hdifferenceSource
        (fun time htime => hdifference time ⟨htime.1.le, htime.2⟩)
        hdifferenceLast hdifferenceDifference
    · intro first hfirst
      exact hdifferenceDifference.mono_set (by
        rw [uIcc_of_le hfirst.2, uIcc_of_le hsourceLast.le]
        exact Icc_subset_Icc hfirst.1.le le_rfl)
    · exact hsquareIntegrable
  exact indexForm_jacobi_minimizes_of_nonnegative
    (I := I) (M := M) cov htor hmet curve variation jacobi difference
      hsourceLast.le hvariation hdifferenceSource hdifferenceLast hcurve
      (fun time _ => (hposition time).differentiableAt (by norm_num))
      hdifference hjacobi hjacobiJacobi hjacobiDifference hdifferenceJacobi
      hdifferenceDifference hnonnegative

theorem indexForm_jacobi_minimizes_of_squareData
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi difference coefficientDerivative
      jacobiPart cross : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hvariation : variation = fun time => jacobi time + difference time)
    (hdifferenceFirst : difference first = 0)
    (hdifferenceLast : difference last = 0)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hdifference : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve difference time)
    (hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve jacobiPart time)
    (hdata : ∀ time ∈ Icc first last, IsIndexSquareDataAt
      (I := I) (M := M) cov htor curve difference coefficientDerivative
        jacobiPart cross time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hjacobiJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi jacobi)
    (hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi difference)
    (hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last difference jacobi)
    (hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last difference difference)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ (coefficientDerivative time) (coefficientDerivative time))
      volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi ≤
      indexForm (I := I) (M := M) cov htor curve first last variation variation := by
  have hnonnegative := indexForm_nonnegative_of_squareData
    (I := I) (M := M) cov htor curve difference coefficientDerivative
      jacobiPart cross hfirstLast hcurve hposition hdifference hjacobiPart hdata
      hdifferenceFirst hdifferenceLast hdifferenceDifference hsquareIntegrable
  exact indexForm_jacobi_minimizes_of_nonnegative
    (I := I) (M := M) cov htor hmet curve variation jacobi difference hfirstLast
      hvariation hdifferenceFirst hdifferenceLast hcurve hposition hdifference
      hjacobi hjacobiJacobi hjacobiDifference hdifferenceJacobi
      hdifferenceDifference hnonnegative

theorem indexForm_jacobi_minimizes_of_jacobiCombination
    {ι : Type*} (indices : Finset ι)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi : FieldAlong (I := I) curve)
    (fields : ι → FieldAlong (I := I) curve) (coefficients : ι → ℝ → ℝ)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hvariation : variation = fun time => jacobi time +
      jacobiCombination (I := I) indices curve fields coefficients time)
    (hdifferenceLast :
      jacobiCombination (I := I) indices curve fields coefficients last = 0)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfields : ∀ index ∈ indices,
      IsJacobiFieldOn (I := I) (M := M) cov htor curve
        (fields index) (Icc first last))
    (hfieldsFirst : ∀ index ∈ indices, fields index first = 0)
    (hcoefficients : ∀ time ∈ Icc first last, ∀ index ∈ indices,
      DifferentiableAt ℝ (coefficients index) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hjacobiJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi jacobi)
    (hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi
        (jacobiCombination (I := I) indices curve fields coefficients))
    (hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (jacobiCombination (I := I) indices curve fields coefficients) jacobi)
    (hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (jacobiCombination (I := I) indices curve fields coefficients)
        (jacobiCombination (I := I) indices curve fields coefficients))
    (hsquareIntegrable : IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time)
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients time))
      volume first last) :
    indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi ≤
      indexForm (I := I) (M := M) cov htor curve first last variation variation := by
  have hdifferenceFirst :
      jacobiCombination (I := I) indices curve fields coefficients first = 0 :=
    jacobiCombination_eq_zero_of_fields_eq_zero
      (I := I) indices curve fields coefficients first hfieldsFirst
  have hdifference : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (jacobiCombination (I := I) indices curve fields coefficients) time := by
    intro time htime
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        hposition time htime⟩
    exact jacobiCombination_fieldAlongDifferentiableAt
      (I := I) indices curve fields coefficients time hcurve hcurveDifferentiable
        (fun index hindex => ((hfields index hindex).2 time htime).1.1)
        (hcoefficients time htime)
  have hjacobiPart : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (jacobiCombinationDerivativePart
          (I := I) (M := M) indices curve fields coefficients) time := by
    intro time htime
    have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
      ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
        hposition time htime⟩
    exact jacobiCombinationDerivativePart_fieldAlongDifferentiableAt
      (I := I) (M := M) indices curve fields coefficients time hcurve
        hcurveDifferentiable
        (fun index hindex => ((hfields index hindex).2 time htime).1)
        (hcoefficients time htime)
  have hdata : ∀ time ∈ Icc first last,
      IsIndexSquareDataAt (I := I) (M := M) cov htor curve
        (jacobiCombination (I := I) indices curve fields coefficients)
        (jacobiCombinationCoefficientDerivative
          (I := I) indices curve fields coefficients)
        (jacobiCombinationDerivativePart
          (I := I) (M := M) indices curve fields coefficients)
        (jacobiCombinationCross
          (I := I) (M := M) indices curve fields coefficients) time :=
    jacobiCombination_isIndexSquareDataAt_of_first_eq_zero
      (I := I) (M := M) indices cov htor hmet curve fields coefficients hcurve
        hposition hfields hfieldsFirst hcoefficients
  exact indexForm_jacobi_minimizes_of_squareData
    (I := I) (M := M) cov htor hmet curve variation jacobi
      (jacobiCombination (I := I) indices curve fields coefficients)
      (jacobiCombinationCoefficientDerivative
        (I := I) indices curve fields coefficients)
      (jacobiCombinationDerivativePart
        (I := I) (M := M) indices curve fields coefficients)
      (jacobiCombinationCross
        (I := I) (M := M) indices curve fields coefficients)
      hfirstLast hvariation hdifferenceFirst hdifferenceLast hcurve hposition
      hdifference hjacobiPart hdata hjacobi hjacobiJacobi hjacobiDifference
      hdifferenceJacobi hdifferenceDifference hsquareIntegrable

theorem indexForm_jacobi_minimizes_of_difference_eq_smul_jacobi
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi difference factorJacobi :
      FieldAlong (I := I) curve)
    (scalar : ℝ → ℝ) {first last : ℝ} (hfirstLast : first ≤ last)
    (hvariation : variation = fun time => jacobi time + difference time)
    (hdifference : difference = fun time => scalar time • factorJacobi time)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve jacobi (Icc first last))
    (hfactorJacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve factorJacobi (Icc first last))
    (hscalar : ∀ time ∈ Icc first last, DifferentiableAt ℝ scalar time)
    (hscalarFirst : scalar first = 0) (hscalarLast : scalar last = 0)
    (hjacobiJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi jacobi)
    (hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last jacobi difference)
    (hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last difference jacobi)
    (hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last difference difference)
    (hsquareIntegrable : IntervalIntegrable
      (fun time => deriv scalar time ^ 2 *
        inner ℝ (factorJacobi time) (factorJacobi time)) volume first last)
    (hfactorSquareIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last factorJacobi
        (fun time => scalar time ^ 2 • factorJacobi time))
    (hsquareFactorIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last
        (fun time => scalar time ^ 2 • factorJacobi time) factorJacobi) :
    indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi ≤
      indexForm (I := I) (M := M) cov htor curve first last variation variation := by
  have hcurveDifferentiable : ∀ time ∈ Icc first last,
      CurveDifferentiableAt (I := I) curve time := by
    intro time htime
    exact ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      hposition time htime⟩
  have hdifferenceDifferentiable : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve difference time := by
    intro time htime
    rw [hdifference]
    exact fieldAlongDifferentiableAt_smul
      (I := I) curve factorJacobi scalar time hcurve
        (hcurveDifferentiable time htime) (hfactorJacobi.2 time htime).1.1
        (hscalar time htime)
  have hdifferenceFirst : difference first = 0 := by
    rw [hdifference]
    change scalar first • factorJacobi first = 0
    rw [hscalarFirst, zero_smul]
  have hdifferenceLast : difference last = 0 := by
    rw [hdifference]
    change scalar last • factorJacobi last = 0
    rw [hscalarLast, zero_smul]
  have hnonnegative : 0 ≤ indexForm
      (I := I) (M := M) cov htor curve first last difference difference := by
    rw [hdifference]
    exact indexForm_smul_jacobi_nonnegative
      (I := I) (M := M) cov htor hmet curve factorJacobi scalar hfirstLast
        hcurve hposition hfactorJacobi hscalar hscalarFirst hscalarLast
        hsquareIntegrable hfactorSquareIntegrable hsquareFactorIntegrable
  exact indexForm_jacobi_minimizes_of_nonnegative
    (I := I) (M := M) cov htor hmet curve variation jacobi difference hfirstLast
      hvariation hdifferenceFirst hdifferenceLast hcurve hposition
      hdifferenceDifferentiable hjacobi hjacobiJacobi hjacobiDifference
      hdifferenceJacobi hdifferenceDifference hnonnegative

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_inner_hasDerivAt
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : FieldAlongDifferentiableAt (I := I) curve first time)
    (hsecond : FieldAlongDifferentiableAt (I := I) curve second time) :
    HasDerivAt (fun current => inner ℝ (first current) (second current))
      (inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve first time)
          (second time) +
        inner ℝ (first time)
          (covariantDerivativeAlong (I := I) (M := M) curve second time)) time := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time), hposition⟩
  have hfirstCoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve first) time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve first time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hfirst
  have hsecondCoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve second) time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve second time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hsecond
  have hinnerDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve first second time hcurve.continuousAt hposition
      hfirstCoordinate hsecondCoordinate
  have hderivative := covariantDerivativeAlong_metric
    (I := I) (M := M) curve first second time hcurve.continuousAt hposition
      hfirstCoordinate hsecondCoordinate
  exact hinnerDifferentiable.hasDerivAt.congr_deriv hderivative

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem coordinateCurvature_comp_differentiableAt
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (p : M) (position first second third : D → E) (time : D)
    (hpositionTarget : position time ∈ (extChartAt I p).target)
    (hposition : DifferentiableAt ℝ position time)
    (hfirst : DifferentiableAt ℝ first time)
    (hsecond : DifferentiableAt ℝ second time)
    (hthird : DifferentiableAt ℝ third time) :
    DifferentiableAt ℝ
      (fun current => coordinateCurvature (I := I) (M := M) p
        (position current) (first current) (second current) (third current)) time := by
  let christoffel := Submission.GeodesicODE.christoffel I M p
  let uncurried := christoffelUncurried (I := I) (M := M) p
  have hpositionNear : ∀ᶠ current in 𝓝 time,
      position current ∈ (extChartAt I p).target :=
    (isOpen_extChartAt_target p).mem_nhds hpositionTarget
      |> hposition.continuousAt.eventually
  have hfirstInput : DifferentiableAt ℝ
      (fun current => (position current, (second current, third current))) time :=
    hposition.prodMk (hsecond.prodMk hthird)
  have hsecondInput : DifferentiableAt ℝ
      (fun current => (position current, (first current, third current))) time :=
    hposition.prodMk (hfirst.prodMk hthird)
  have hfirstDirection : DifferentiableAt ℝ
      (fun current => (first current, ((0 : E), (0 : E)))) time :=
    hfirst.prodMk (differentiableAt_const (c := ((0 : E), (0 : E))))
  have hsecondDirection : DifferentiableAt ℝ
      (fun current => (second current, ((0 : E), (0 : E)))) time :=
    hsecond.prodMk (differentiableAt_const (c := ((0 : E), (0 : E))))
  have huncurriedFirst : ContDiffAt ℝ ∞ uncurried
      (position time, (second time, third time)) :=
    christoffelUncurried_contDiffAt (I := I) (M := M) p _ hpositionTarget
  have huncurriedSecond : ContDiffAt ℝ ∞ uncurried
      (position time, (first time, third time)) :=
    christoffelUncurried_contDiffAt (I := I) (M := M) p _ hpositionTarget
  have hfderivFirst : DifferentiableAt ℝ (fderiv ℝ uncurried)
      (position time, (second time, third time)) :=
    (huncurriedFirst.fderiv_right (m := ∞) (by simp)).differentiableAt (by norm_num)
  have hfderivSecond : DifferentiableAt ℝ (fderiv ℝ uncurried)
      (position time, (first time, third time)) :=
    (huncurriedSecond.fderiv_right (m := ∞) (by simp)).differentiableAt (by norm_num)
  have htermOne : DifferentiableAt ℝ
      (fun current => fderiv ℝ uncurried
        (position current, (second current, third current))
        (first current, (0, 0))) time :=
    (hfderivFirst.comp time hfirstInput).clm_apply hfirstDirection
  have htermTwo : DifferentiableAt ℝ
      (fun current => fderiv ℝ uncurried
        (position current, (first current, third current))
        (second current, (0, 0))) time :=
    (hfderivSecond.comp time hsecondInput).clm_apply hsecondDirection
  have hinnerOne : DifferentiableAt ℝ
      (fun current => uncurried (position current, (second current, third current)))
      time := by
    have h := huncurriedFirst.differentiableAt (by norm_num)
    change DifferentiableAt ℝ
      (uncurried ∘ fun current => (position current, (second current, third current))) time
    exact h.comp (f := fun current =>
      (position current, (second current, third current))) time hfirstInput
  have hinnerTwo : DifferentiableAt ℝ
      (fun current => uncurried (position current, (first current, third current)))
      time := by
    have h := huncurriedSecond.differentiableAt (by norm_num)
    change DifferentiableAt ℝ
      (uncurried ∘ fun current => (position current, (first current, third current))) time
    exact h.comp (f := fun current =>
      (position current, (first current, third current))) time hsecondInput
  have htermThreeInput : DifferentiableAt ℝ
      (fun current => (position current,
        (first current, uncurried (position current, (second current, third current)))))
      time := hposition.prodMk (hfirst.prodMk hinnerOne)
  have htermFourInput : DifferentiableAt ℝ
      (fun current => (position current,
        (second current, uncurried (position current, (first current, third current)))))
      time := hposition.prodMk (hsecond.prodMk hinnerTwo)
  have htermThreeAt : ContDiffAt ℝ ∞ uncurried
      (position time,
        (first time, uncurried (position time, (second time, third time)))) :=
    christoffelUncurried_contDiffAt (I := I) (M := M) p _ hpositionTarget
  have htermFourAt : ContDiffAt ℝ ∞ uncurried
      (position time,
        (second time, uncurried (position time, (first time, third time)))) :=
    christoffelUncurried_contDiffAt (I := I) (M := M) p _ hpositionTarget
  have htermThree : DifferentiableAt ℝ
      (fun current => uncurried (position current,
        (first current, uncurried (position current, (second current, third current)))))
      time := by
    have h := htermThreeAt.differentiableAt (by norm_num)
    change DifferentiableAt ℝ (uncurried ∘ fun current =>
      (position current,
        (first current, uncurried (position current, (second current, third current)))))
      time
    exact h.comp (f := fun current =>
      (position current,
        (first current, uncurried (position current, (second current, third current)))))
      time htermThreeInput
  have htermFour : DifferentiableAt ℝ
      (fun current => uncurried (position current,
        (second current, uncurried (position current, (first current, third current)))))
      time := by
    have h := htermFourAt.differentiableAt (by norm_num)
    change DifferentiableAt ℝ (uncurried ∘ fun current =>
      (position current,
        (second current, uncurried (position current, (first current, third current)))))
      time
    exact h.comp (f := fun current =>
      (position current,
        (second current, uncurried (position current, (first current, third current)))))
      time htermFourInput
  apply (htermOne.sub htermTwo |>.add htermThree |>.sub htermFour).congr_of_eventuallyEq
  filter_upwards [hpositionNear] with current hcurrent
  simpa only [coordinateCurvatureJointFormula, uncurried, christoffelUncurried,
    Pi.add_apply, Pi.sub_apply] using
    coordinateCurvature_eq_jointFormula
      (I := I) (M := M) p hcurrent (first current) (second current) (third current)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem chartLocalFlowPathVariationEnergyData_continuousAt
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : ℝ → E × E) (input : ℝ × ℝ)
    (hanchor : ContDiffAt ℝ 1 anchor input.2)
    (hdirection : ContDiffAt ℝ 1 direction input.2)
    (hanchorMem : anchor input.2 ∈ package.stateDomain)
    (hparameter : input.1 ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ContinuousAt
        (chartLocalFlowPathVariationEnergyDensity
          (I := I) (M := M) p package anchor direction) input ∧
      ContinuousAt
        (chartLocalFlowPathVariationEnergyFirstDerivative
          (I := I) (M := M) p package anchor direction) input ∧
      ContinuousAt
        (chartLocalFlowPathVariationEnergySecondDerivative
          (I := I) (M := M) p package anchor direction) input := by
  let lower := package.toChartLocalFlowPackage
  let stateTime : ℝ × ℝ → (E × E) × ℝ := fun current =>
    (anchor current.2, current.1)
  let orbit : ℝ × ℝ → E × E := fun current => lower.jointFlow (stateTime current)
  let variation : ℝ × ℝ → E × E := fun current =>
    lower.initialVariationAt I M p (anchor current.2) current.1
      (direction current.2)
  let coordinateState : ℝ × ℝ → E × E := fun current =>
    variationJacobiCoordinateState
      (I := I) (M := M) p (orbit current) (variation current)
  have hstateTimeMem : stateTime input ∈ lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) :=
    ⟨hanchorMem, hparameter⟩
  have hstateTime : ContDiffAt ℝ 1 stateTime input :=
    (hanchor.comp input contDiffAt_snd).prodMk contDiffAt_fst
  have hdomain : lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) ∈
        𝓝 (stateTime input) :=
    (lower.stateDomain_open.prod isOpen_Ioo).mem_nhds hstateTimeMem
  have horbitAt : ContDiffAt ℝ 1 lower.jointFlow (stateTime input) :=
    (((package.jointFlow_contDiffOn_two I M p)
      (stateTime input) hstateTimeMem).contDiffAt hdomain).of_le (by norm_num)
  have horbit : ContDiffAt ℝ 1 orbit input := by
    exact horbitAt.comp input hstateTime
  have hvariationOperatorAt : ContDiffAt ℝ 1
      (fun current => lower.initialVariationAt I M p current.1 current.2)
      (stateTime input) :=
    (package.initialVariationAt_contDiffOn_one I M p
      (stateTime input) hstateTimeMem).contDiffAt hdomain
  have hvariationOperator : ContDiffAt ℝ 1
      (fun current => lower.initialVariationAt I M p
        (anchor current.2) current.1) input :=
    hvariationOperatorAt.comp input hstateTime
  have hvariation : ContDiffAt ℝ 1 variation input := by
    exact hvariationOperator.clm_apply (hdirection.comp input contDiffAt_snd)
  have horbitMem : (orbit input).1 ∈ (extChartAt I p).target := by
    rw [show orbit input = lower.jointFlow (stateTime input) by rfl,
      lower.jointFlow_eq_selected]
    exact (lower.selected_mem_chart (stateTime input).1 hstateTimeMem.1 _).1
  have hchristoffelAt : ContDiffAt ℝ 1
      (Submission.GeodesicODE.christoffel I M p) (orbit input).1 :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      (orbit input).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).of_le (by norm_num)
  have hchristoffel : ContDiffAt ℝ 1
      (fun current => Submission.GeodesicODE.christoffel I M p (orbit current).1)
      input := by
    have hcomp : ContDiffAt ℝ 1
        (Submission.GeodesicODE.christoffel I M p ∘
          fun current => (orbit current).1) input :=
      hchristoffelAt.comp input horbit.fst
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hcoordinateState : ContDiffAt ℝ 1 coordinateState input := by
    exact hvariation.fst.prodMk
      (hvariation.snd.add
        ((hchristoffel.clm_apply horbit.snd).clm_apply hvariation.fst))
  have hmetricAt : ContDiffAt ℝ 1
      (Submission.GeodesicODE.coordMetric I M p) (orbit input).1 :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (orbit input).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).of_le (by norm_num)
  have hmetric : ContDiffAt ℝ 1
      (fun current => Submission.GeodesicODE.coordMetric I M p (orbit current).1)
      input := by
    have hcomp : ContDiffAt ℝ 1
        (Submission.GeodesicODE.coordMetric I M p ∘
          fun current => (orbit current).1) input :=
      hmetricAt.comp input horbit.fst
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hdensity : DifferentiableAt ℝ
      (fun current => (2 : ℝ)⁻¹ * Submission.GeodesicODE.coordMetric I M p
        (orbit current).1 (coordinateState current).1 (coordinateState current).1)
      input := by
    exact (differentiableAt_const (c := (2 : ℝ)⁻¹)).mul
      ((hmetric.differentiableAt (by norm_num)
        |>.clm_apply (hcoordinateState.fst.differentiableAt (by norm_num)))
        |>.clm_apply (hcoordinateState.fst.differentiableAt (by norm_num)))
  have hfirst : DifferentiableAt ℝ
      (fun current => Submission.GeodesicODE.coordMetric I M p
        (orbit current).1 (coordinateState current).2 (coordinateState current).1)
      input :=
    (hmetric.differentiableAt (by norm_num)
      |>.clm_apply (hcoordinateState.snd.differentiableAt (by norm_num)))
      |>.clm_apply (hcoordinateState.fst.differentiableAt (by norm_num))
  have hcurvature : DifferentiableAt ℝ
      (fun current => coordinateCurvature (I := I) (M := M) p
        (orbit current).1 (orbit current).2
        (coordinateState current).1 (coordinateState current).1) input :=
    coordinateCurvature_comp_differentiableAt
      (I := I) (M := M) p (fun current => (orbit current).1)
        (fun current => (orbit current).2)
        (fun current => (coordinateState current).1)
        (fun current => (coordinateState current).1) input horbitMem
        (horbit.fst.differentiableAt (by norm_num))
        (horbit.snd.differentiableAt (by norm_num))
        (hcoordinateState.fst.differentiableAt (by norm_num))
        (hcoordinateState.fst.differentiableAt (by norm_num))
  have hsecond : DifferentiableAt ℝ
      (fun current =>
        Submission.GeodesicODE.coordMetric I M p (orbit current).1
            (coordinateState current).2 (coordinateState current).2 -
          Submission.GeodesicODE.coordMetric I M p (orbit current).1
            (coordinateCurvature (I := I) (M := M) p (orbit current).1
              (orbit current).2 (coordinateState current).1
              (coordinateState current).1) (orbit current).2) input := by
    exact ((hmetric.differentiableAt (by norm_num)
      |>.clm_apply (hcoordinateState.snd.differentiableAt (by norm_num)))
      |>.clm_apply (hcoordinateState.snd.differentiableAt (by norm_num))).sub
      ((hmetric.differentiableAt (by norm_num) |>.clm_apply hcurvature)
        |>.clm_apply (horbit.snd.differentiableAt (by norm_num)))
  simpa only [chartLocalFlowPathVariationEnergyDensity,
    chartLocalFlowPathVariationEnergyFirstDerivative,
    chartLocalFlowPathVariationEnergySecondDerivative,
    chartLocalFlowPathVariationCoordinateState,
    chartLocalFlowPathVariationOrbit, lower, stateTime, orbit, variation,
    coordinateState] using
      ⟨hdensity.continuousAt, hfirst.continuousAt, hsecond.continuousAt⟩

omit [CompleteSpace E] in
theorem fieldGeodesicVariationVelocity_eq_fixedLocal
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (referenceTime anchor time parameter : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    let statePath : ℝ → TangentBundle I M := fun current =>
      ⟨curve current, field current⟩
    let referenceState := statePath referenceTime
    let current := globalGeodesicOrbit (I := I) (M := M) referenceState anchor
    let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
    let anchorState : ℝ → TangentBundle I M := fun nearby =>
      globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
    let anchorCoordinate : ℝ → E × E := fun nearby =>
      extChartAt I.tangent current (anchorState nearby)
    let localState := chartLocalFlowVariationState
      (I := I) (M := M) current.1
        (geodesic (I := I) (M := M) (curve time) (field time))
        package.coordinatePackage (anchorCoordinate time)
          (deriv anchorCoordinate time)
    anchorState time ∈ package.stateDomain →
      parameter ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) →
      fieldGeodesicVariationVelocity
          (I := I) (M := M) curve field time parameter =
        localState.position parameter := by
  dsimp only
  let statePath : ℝ → TangentBundle I M := fun current =>
    ⟨curve current, field current⟩
  let referenceState : TangentBundle I M := statePath referenceTime
  let evaluationState : TangentBundle I M := statePath time
  let current := globalGeodesicOrbit (I := I) (M := M) referenceState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let initial := anchorCoordinate time
  let direction := deriv anchorCoordinate time
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let localState := chartLocalFlowVariationState
    (I := I) (M := M) current.1 radial package.coordinatePackage initial direction
  intro hanchorMem hparameter
  have hanchorSmooth : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2 anchorState time := by
    exact (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) evaluationState anchor).comp time hstate
  have hanchorCoordinate : DifferentiableAt ℝ anchorCoordinate time := by
    have hchart : MDifferentiableAt I.tangent 𝓘(ℝ, E × E)
        (extChartAt I.tangent current) (anchorState time) := by
      apply mdifferentiableAt_extChartAt
      simpa only [extChartAt_source] using hanchorMem.1
    exact (hchart.comp time
      (hanchorSmooth.mdifferentiableAt (by norm_num))).differentiableAt
  have hnear : ∀ᶠ nearby in 𝓝 time, anchorState nearby ∈ package.stateDomain :=
    hanchorSmooth.continuousAt.preimage_mem_nhds
      (package.stateDomain_open.mem_nhds hanchorMem)
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    hanchorMem.2
  have hstateEq (nearby : ℝ) (hnearby : anchorState nearby ∈ package.stateDomain) :
      globalGeodesicOrbit (I := I) (M := M) (statePath nearby) parameter =
        package.flow (anchorState nearby) parameter := by
    have hshift := package.globalGeodesicOrbit_shift_eq_flow hnearby hparameter
    rw [← hshift]
    dsimp only [anchorState]
    rw [globalGeodesicOrbit_add]
    congr 1
    ring
  have hcoordinateGerm :
      (fun nearby => extChartAt I current.1
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) =ᶠ[𝓝 time]
      (fun nearby =>
        (package.coordinatePackage.jointFlow
          (anchorCoordinate nearby, parameter)).1) := by
    filter_upwards [hnear] with nearby hnearby
    have hstateEqNearby := hstateEq nearby hnearby
    have hchart := package.extChartAt_flow hnearby (time := parameter)
    rw [← hstateEqNearby] at hchart
    exact congrArg Prod.fst hchart
  have hstateAt := hstateEq time hanchorMem
  have hstateSource : globalGeodesicOrbit (I := I) (M := M)
      evaluationState parameter ∈ (extChartAt I.tangent current).source := by
    rw [hstateAt]
    exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
      hanchorMem (Ioo_subset_Icc_self hparameter)
  have hstateChart : globalGeodesicOrbit (I := I) (M := M)
      evaluationState parameter ∈ (chartAt (ModelProd H E) current).source := by
    simpa only [extChartAt_source] using hstateSource
  have hbaseChart := (TangentBundle.mem_chart_source_iff
    (globalGeodesicOrbit (I := I) (M := M) evaluationState parameter) current).mp
      hstateChart
  have hsource : fieldGeodesicVariation
      (I := I) (M := M) curve field parameter time ∈
        (extChartAt I current.1).source := by
    simpa only [fieldGeodesicVariation, geodesic, evaluationState, statePath,
      extChartAt_source] using hbaseChart
  have hflowDerivative : HasFDerivAt
      (fun nearby => package.coordinatePackage.jointFlow (nearby, parameter))
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial parameter) initial := by
    exact package.coordinatePackage.toChartLocalFlowPackage.jointFlow_initial_hasFDerivAt
      I M current.1 initial hinitial
        (⟨parameter, hparameter⟩ : Ioo
          (anchor - package.coordinatePackage.variation.ε)
          (anchor + package.coordinatePackage.variation.ε))
  have hcomposed := hflowDerivative.comp_hasDerivAt time
    hanchorCoordinate.hasDerivAt
  have hpositionDerivative :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt time hcomposed
  have hpositionDerivative' : HasDerivAt
      (fun nearby =>
        (package.coordinatePackage.jointFlow
          (anchorCoordinate nearby, parameter)).1)
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial parameter direction).1 time := by
    exact hpositionDerivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv rfl
  have hcoordinateDerivative :
      deriv (fun nearby => extChartAt I current.1
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) time =
      (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
        I M current.1 initial parameter direction).1 := by
    rw [hcoordinateGerm.deriv_eq, hpositionDerivative'.deriv]
  have hpositionDifferentiable : DifferentiableAt ℝ
      (curveCoordinate (I := I) current.1
        (fun nearby => fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) time :=
    hcoordinateGerm.differentiableAt_iff.mpr hpositionDerivative'.differentiableAt
  have hvariationSmooth : ContMDiffAt 𝓘(ℝ, ℝ) I 2
      (fun nearby => fieldGeodesicVariation
        (I := I) (M := M) curve field parameter nearby) time := by
    have hinput : ContMDiffAt 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) 2
        (fun nearby => (statePath nearby, parameter)) time :=
      hstate.prodMk contMDiffAt_const
    have hflow := (globalGeodesicFlow_contMDiffAt_two
      (I := I) (M := M) evaluationState parameter).comp time hinput
    have hbase := (Bundle.contMDiffAt_proj
      (n := 2) (TangentSpace I)).comp time hflow
    simpa only [fieldGeodesicVariation, geodesic, globalGeodesicFlow,
      statePath, Function.comp_def] using hbase
  unfold fieldGeodesicVariationVelocity
  rw [curveVelocity_eq_modelToTangent_of_continuousAt
    (I := I) current.1
      (fun nearby => fieldGeodesicVariation
        (I := I) (M := M) curve field parameter nearby)
      time hvariationSmooth.continuousAt hsource hpositionDifferentiable]
  change Submission.GeodesicODE.modelToTangent I current.1
      (geodesic (I := I) (M := M) (curve time) (field time) parameter)
      (deriv (fun nearby => extChartAt I current.1
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter nearby)) time) = _
  rw [hcoordinateDerivative]
  unfold chartLocalFlowVariationState
  rfl

theorem fieldGeodesicVariation_local_coordinate_data
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (referenceTime anchor time parameter : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    let statePath : ℝ → TangentBundle I M := fun current =>
      ⟨curve current, field current⟩
    let referenceState := statePath referenceTime
    let current := globalGeodesicOrbit (I := I) (M := M) referenceState anchor
    let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
    let anchorState : ℝ → TangentBundle I M := fun nearby =>
      globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
    let anchorCoordinate : ℝ → E × E := fun nearby =>
      extChartAt I.tangent current (anchorState nearby)
    let direction := deriv anchorCoordinate
    let radial := geodesic (I := I) (M := M) (curve time) (field time)
    let variation := fieldGeodesicVariationVelocity
      (I := I) (M := M) curve field time
    let orbit := chartLocalFlowPathVariationOrbit
      (I := I) (M := M) current.1 package.coordinatePackage
        anchorCoordinate (parameter, time)
    let coordinateState := chartLocalFlowPathVariationCoordinateState
      (I := I) (M := M) current.1 package.coordinatePackage
        anchorCoordinate direction (parameter, time)
    anchorState time ∈ package.stateDomain →
      parameter ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) →
      radial parameter ∈ (extChartAt I current.1).source ∧
        curveCoordinate (I := I) current.1 radial parameter = orbit.1 ∧
        variation parameter =
          Submission.GeodesicODE.modelToTangent I current.1
            (radial parameter) coordinateState.1 ∧
        curveVelocity (I := I) radial parameter =
          Submission.GeodesicODE.modelToTangent I current.1
            (radial parameter) orbit.2 ∧
        covariantDerivativeAlong (I := I) (M := M) radial variation parameter =
          Submission.GeodesicODE.modelToTangent I current.1
            (radial parameter) coordinateState.2 := by
  dsimp only
  let statePath : ℝ → TangentBundle I M := fun current =>
    ⟨curve current, field current⟩
  let referenceState : TangentBundle I M := statePath referenceTime
  let evaluationState : TangentBundle I M := statePath time
  let current := globalGeodesicOrbit (I := I) (M := M) referenceState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let initial := anchorCoordinate time
  let direction := deriv anchorCoordinate time
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  let localState := chartLocalFlowVariationState
    (I := I) (M := M) current.1 radial package.coordinatePackage initial direction
  let times := Ioo (anchor - package.coordinatePackage.variation.ε)
    (anchor + package.coordinatePackage.variation.ε)
  intro hanchorMem hparameter
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    hanchorMem.2
  have hstateEq (nearby : ℝ) (hnearby : nearby ∈ times) :
      globalGeodesicOrbit (I := I) (M := M) evaluationState nearby =
        package.flow (anchorState time) nearby := by
    have hshift := package.globalGeodesicOrbit_shift_eq_flow hanchorMem hnearby
    rw [← hshift]
    dsimp only [anchorState, evaluationState]
    rw [globalGeodesicOrbit_add]
    congr 1
    ring
  have hradial : Continuous radial :=
    geodesic_continuous (I := I) (M := M) (curve time) (field time)
  have hsource : ∀ nearby ∈ times,
      radial nearby ∈ (extChartAt I current.1).source := by
    intro nearby hnearby
    have hstateSource : globalGeodesicOrbit (I := I) (M := M)
        evaluationState nearby ∈ (extChartAt I.tangent current).source := by
      rw [hstateEq nearby hnearby]
      exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
        hanchorMem (Ioo_subset_Icc_self hnearby)
    have hstateChart : globalGeodesicOrbit (I := I) (M := M)
        evaluationState nearby ∈ (chartAt (ModelProd H E) current).source := by
      simpa only [extChartAt_source] using hstateSource
    have hbaseChart := (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit (I := I) (M := M) evaluationState nearby) current).mp
        hstateChart
    simpa only [radial, geodesic, evaluationState, statePath,
      extChartAt_source] using hbaseChart
  have hcoordinate : ∀ nearby ∈ times,
      curveCoordinate (I := I) current.1 radial nearby =
        (package.coordinatePackage.jointFlow (initial, nearby)).1 := by
    intro nearby hnearby
    have hchart := package.extChartAt_flow hanchorMem (time := nearby)
    rw [← hstateEq nearby hnearby] at hchart
    exact congrArg Prod.fst hchart
  have hdata : IsJacobiStateDataAt (I := I) (M := M) cov htor radial
      localState parameter := by
    exact chartLocalFlowVariationState_data_on
      (I := I) (M := M) cov htor hmet current.1 radial
        package.coordinatePackage initial hinitial direction hradial hsource hcoordinate
          parameter hparameter
  have heq (nearby : ℝ) (hnearby : nearby ∈ times) :
      variation nearby = localState.position nearby := by
    simpa only [statePath, referenceState, current, package, anchorState,
      anchorCoordinate, radial, variation, initial, direction, localState, times] using
      fieldGeodesicVariationVelocity_eq_fixedLocal
        (I := I) (M := M) curve field referenceTime anchor time nearby hstate
          hanchorMem hnearby
  have hfieldGerm : variation =ᶠ[𝓝 parameter] localState.position := by
    filter_upwards [isOpen_Ioo.mem_nhds hparameter] with nearby hnearby
    exact heq nearby hnearby
  have hvariationDerivative :
      covariantDerivativeAlong (I := I) (M := M) radial variation parameter =
        localState.derivative parameter := by
    calc
      covariantDerivativeAlong (I := I) (M := M) radial variation parameter =
          covariantDerivativeAlong
            (I := I) (M := M) radial localState.position parameter :=
        covariantDerivativeAlong_congr_of_eventuallyEq
          (I := I) (M := M) radial variation localState.position parameter hfieldGerm
      _ = localState.derivative parameter := hdata.2.2.1
  have hradialVelocity := chartLocalFlow_curveVelocity_eq_modelToTangent
    (I := I) (M := M) current.1 radial
      package.coordinatePackage.toChartLocalFlowPackage initial hinitial
      parameter hparameter hradial hsource hcoordinate
  have hvariationValue := heq parameter hparameter
  refine ⟨hsource parameter hparameter, hcoordinate parameter hparameter, ?_, ?_, ?_⟩
  · change variation parameter = localState.position parameter
    exact hvariationValue
  · change curveVelocity (I := I) radial parameter =
      Submission.GeodesicODE.modelToTangent I current.1 (radial parameter)
        (package.coordinatePackage.jointFlow (initial, parameter)).2
    exact hradialVelocity
  · change covariantDerivativeAlong (I := I) (M := M) radial variation parameter =
      localState.derivative parameter
    exact hvariationDerivative

theorem fieldGeodesicVariationEnergyData_eq_fixedLocal
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (referenceTime anchor time parameter : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    let statePath : ℝ → TangentBundle I M := fun current =>
      ⟨curve current, field current⟩
    let referenceState := statePath referenceTime
    let current := globalGeodesicOrbit (I := I) (M := M) referenceState anchor
    let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
    let anchorState : ℝ → TangentBundle I M := fun nearby =>
      globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
    let anchorCoordinate : ℝ → E × E := fun nearby =>
      extChartAt I.tangent current (anchorState nearby)
    let direction := deriv anchorCoordinate
    let input := (parameter, time)
    anchorState time ∈ package.stateDomain →
      parameter ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) →
      fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve field parameter time =
          chartLocalFlowPathVariationEnergyDensity
            (I := I) (M := M) current.1 package.coordinatePackage
              anchorCoordinate direction input ∧
        fieldGeodesicVariationEnergyFirstDerivative
          (I := I) (M := M) curve field parameter time =
          chartLocalFlowPathVariationEnergyFirstDerivative
            (I := I) (M := M) current.1 package.coordinatePackage
              anchorCoordinate direction input ∧
        fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve field parameter time =
          chartLocalFlowPathVariationEnergySecondDerivative
            (I := I) (M := M) current.1 package.coordinatePackage
              anchorCoordinate direction input := by
  dsimp only
  let statePath : ℝ → TangentBundle I M := fun current =>
    ⟨curve current, field current⟩
  let referenceState : TangentBundle I M := statePath referenceTime
  let current := globalGeodesicOrbit (I := I) (M := M) referenceState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let direction := deriv anchorCoordinate
  let radial := geodesic (I := I) (M := M) (curve time) (field time)
  let variation := fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time
  let orbit := chartLocalFlowPathVariationOrbit
    (I := I) (M := M) current.1 package.coordinatePackage
      anchorCoordinate (parameter, time)
  let coordinateState := chartLocalFlowPathVariationCoordinateState
    (I := I) (M := M) current.1 package.coordinatePackage
      anchorCoordinate direction (parameter, time)
  intro hanchorMem hparameter
  have hvalues := fieldGeodesicVariation_local_coordinate_data
    (I := I) (M := M) cov htor hmet curve field
      referenceTime anchor time parameter hstate
  have hvalues' :
      radial parameter ∈ (extChartAt I current.1).source ∧
        curveCoordinate (I := I) current.1 radial parameter = orbit.1 ∧
        variation parameter =
          Submission.GeodesicODE.modelToTangent I current.1
            (radial parameter) coordinateState.1 ∧
        curveVelocity (I := I) radial parameter =
          Submission.GeodesicODE.modelToTangent I current.1
            (radial parameter) orbit.2 ∧
        covariantDerivativeAlong (I := I) (M := M) radial variation parameter =
          Submission.GeodesicODE.modelToTangent I current.1
            (radial parameter) coordinateState.2 := by
    simpa only [statePath, referenceState, current, package, anchorState,
      anchorCoordinate, direction, radial, variation, orbit, coordinateState] using
      hvalues hanchorMem hparameter
  rcases hvalues' with ⟨hsource, hposition, hvariation, hradial, hderivative⟩
  have hposition' : extChartAt I current.1 (radial parameter) = orbit.1 := by
    simpa only [curveCoordinate] using hposition
  refine ⟨?_, ?_, ?_⟩
  · change (2 : ℝ)⁻¹ * inner ℝ (variation parameter) (variation parameter) =
      (2 : ℝ)⁻¹ * Submission.GeodesicODE.coordMetric I M current.1 orbit.1
        coordinateState.1 coordinateState.1
    rw [hvariation, inner_modelToTangent_eq_coordMetric_inChart
      (I := I) (M := M) current.1 (radial parameter) hsource]
    rw [hposition']
  · change inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) radial variation parameter)
      (variation parameter) =
      Submission.GeodesicODE.coordMetric I M current.1 orbit.1
        coordinateState.2 coordinateState.1
    rw [hderivative, hvariation, inner_modelToTangent_eq_coordMetric_inChart
      (I := I) (M := M) current.1 (radial parameter) hsource]
    rw [hposition']
  · have hcurvature := coordinateCurvature_eq_curvatureAt_inChart
      (I := I) (M := M) cov htor hmet current.1 (radial parameter) hsource
        orbit.2 coordinateState.1 coordinateState.1
    change
      inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) radial variation parameter)
          (covariantDerivativeAlong (I := I) (M := M) radial variation parameter) -
        inner ℝ
          (curvatureAt (I := I) cov htor (radial parameter)
            (curveVelocity (I := I) radial parameter)
            (variation parameter) (variation parameter))
          (curveVelocity (I := I) radial parameter) =
      Submission.GeodesicODE.coordMetric I M current.1 orbit.1
          coordinateState.2 coordinateState.2 -
        Submission.GeodesicODE.coordMetric I M current.1 orbit.1
          (coordinateCurvature (I := I) (M := M) current.1 orbit.1
            orbit.2 coordinateState.1 coordinateState.1) orbit.2
    rw [hderivative, hradial, hvariation, ← hcurvature,
      inner_modelToTangent_eq_coordMetric_inChart
        (I := I) (M := M) current.1 (radial parameter) hsource,
      inner_modelToTangent_eq_coordMetric_inChart
        (I := I) (M := M) current.1 (radial parameter) hsource]
    rw [hposition']

theorem fieldGeodesicVariationEnergyData_continuousAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (input : ℝ × ℝ) :
    ContinuousAt
        (fun point : ℝ × ℝ => fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve field point.1 point.2) input ∧
      ContinuousAt
        (fun point : ℝ × ℝ => fieldGeodesicVariationEnergyFirstDerivative
          (I := I) (M := M) curve field point.1 point.2) input ∧
      ContinuousAt
        (fun point : ℝ × ℝ => fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve field point.1 point.2) input := by
  let time := input.2
  let anchor := input.1
  let statePath : ℝ → TangentBundle I M := fun current =>
    ⟨curve current, field current⟩
  let initialState : TangentBundle I M := statePath time
  let current := globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package := intrinsicLocalFlowC2PackageAt (I := I) (M := M) current anchor
  let anchorState : ℝ → TangentBundle I M := fun nearby =>
    globalGeodesicOrbit (I := I) (M := M) (statePath nearby) anchor
  let anchorCoordinate : ℝ → E × E := fun nearby =>
    extChartAt I.tangent current (anchorState nearby)
  let direction := deriv anchorCoordinate
  have hanchorValue : anchorState time = current := rfl
  have hanchorSmooth : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2 anchorState time := by
    exact (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) initialState anchor).comp time hstate.contMDiffAt
  have hanchorCoordinate : ContDiffAt ℝ 2 anchorCoordinate time := by
    have hchartAt : ContMDiffAt I.tangent 𝓘(ℝ, E × E) 2
        (extChartAt I.tangent current) (anchorState time) := by
      rw [hanchorValue]
      exact contMDiffAt_extChartAt
    have hcomp := hchartAt.comp time hanchorSmooth
    change ContDiffAt ℝ 2 anchorCoordinate time
    exact hcomp.contDiffAt
  have hdirection : ContDiffAt ℝ 1 direction time := by
    have hfderiv : ContDiffAt ℝ 1 (fderiv ℝ anchorCoordinate) time :=
      hanchorCoordinate.fderiv_right (m := 1) (by norm_num)
    have happly := hfderiv.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    simpa only [direction, fderiv_apply_one_eq_deriv] using happly
  have hanchorMem : anchorState time ∈ package.stateDomain := by
    rw [hanchorValue]
    exact package.state₀_mem
  have hcenter : anchor ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
      (anchor + package.coordinatePackage.variation.ε) := by
    constructor <;> linarith [package.coordinatePackage.variation.ε_pos]
  have hlocal := chartLocalFlowPathVariationEnergyData_continuousAt
    (I := I) (M := M) current.1 package.coordinatePackage
      anchorCoordinate direction input
      (hanchorCoordinate.of_le (by norm_num)) hdirection hanchorMem.2 hcenter
  have hanchorNear : ∀ᶠ nearby in 𝓝 time,
      anchorState nearby ∈ package.stateDomain :=
    hanchorSmooth.continuousAt.preimage_mem_nhds
      (package.stateDomain_open.mem_nhds hanchorMem)
  have hanchorNearPair : ∀ᶠ point : ℝ × ℝ in 𝓝 input,
      anchorState point.2 ∈ package.stateDomain :=
    (continuousAt_snd (p := input)).eventually hanchorNear
  have hparameterNear : ∀ᶠ nearby in 𝓝 anchor,
      nearby ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) :=
    isOpen_Ioo.mem_nhds hcenter
  have hparameterNearPair : ∀ᶠ point : ℝ × ℝ in 𝓝 input,
      point.1 ∈ Ioo (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) :=
    (continuousAt_fst (p := input)).eventually hparameterNear
  have heqData : ∀ᶠ point : ℝ × ℝ in 𝓝 input,
      fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve field point.1 point.2 =
          chartLocalFlowPathVariationEnergyDensity
            (I := I) (M := M) current.1 package.coordinatePackage
              anchorCoordinate direction point ∧
        fieldGeodesicVariationEnergyFirstDerivative
          (I := I) (M := M) curve field point.1 point.2 =
          chartLocalFlowPathVariationEnergyFirstDerivative
            (I := I) (M := M) current.1 package.coordinatePackage
              anchorCoordinate direction point ∧
        fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve field point.1 point.2 =
          chartLocalFlowPathVariationEnergySecondDerivative
            (I := I) (M := M) current.1 package.coordinatePackage
              anchorCoordinate direction point := by
    filter_upwards [hparameterNearPair, hanchorNearPair] with point hparameter hanchor
    simpa only [time, anchor, statePath, initialState, current, package,
      anchorState, anchorCoordinate, direction] using
      fieldGeodesicVariationEnergyData_eq_fixedLocal
        (I := I) (M := M) cov htor hmet curve field time anchor point.2 point.1
          (hstate.contMDiffAt) hanchor hparameter
  refine ⟨hlocal.1.congr ?_, hlocal.2.1.congr ?_, hlocal.2.2.congr ?_⟩
  · exact heqData.mono fun _ hpoint => hpoint.1.symm
  · exact heqData.mono fun _ hpoint => hpoint.2.1.symm
  · exact heqData.mono fun _ hpoint => hpoint.2.2.symm

theorem fieldGeodesicVariationEnergyData_continuous
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))) :
    Continuous
        (fun point : ℝ × ℝ => fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve field point.1 point.2) ∧
      Continuous
        (fun point : ℝ × ℝ => fieldGeodesicVariationEnergyFirstDerivative
          (I := I) (M := M) curve field point.1 point.2) ∧
      Continuous
        (fun point : ℝ × ℝ => fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve field point.1 point.2) := by
  refine ⟨continuous_iff_continuousAt.mpr fun input => ?_,
    continuous_iff_continuousAt.mpr fun input => ?_,
    continuous_iff_continuousAt.mpr fun input => ?_⟩
  · exact (fieldGeodesicVariationEnergyData_continuousAt
      (I := I) (M := M) cov htor hmet curve field hstate input).1
  · exact (fieldGeodesicVariationEnergyData_continuousAt
      (I := I) (M := M) cov htor hmet curve field hstate input).2.1
  · exact (fieldGeodesicVariationEnergyData_continuousAt
      (I := I) (M := M) cov htor hmet curve field hstate input).2.2

theorem nonempty_fieldGeodesicVariationDomination_of_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (first last : ℝ)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))) :
    Nonempty (FieldGeodesicVariationDomination
      (I := I) (M := M) cov htor curve field first last) := by
  have hcontinuous := fieldGeodesicVariationEnergyData_continuous
    (I := I) (M := M) cov htor hmet curve field hstate
  apply nonempty_fieldGeodesicVariationDomination_of_continuousOn
    (I := I) (M := M) cov htor curve field first last 1 (by norm_num)
      (fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field)
      (fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve field)
      hcontinuous.1.continuousOn hcontinuous.2.1.continuousOn
        hcontinuous.2.2.continuousOn
  · intro parameter _ time _
    exact fieldGeodesicVariationEnergyDensity_hasDerivAt
      (I := I) (M := M) cov htor hmet curve field time parameter
        hstate.contMDiffAt
  · intro parameter _ time _
    exact fieldGeodesicVariationEnergyFirstDerivative_hasDerivAt
      (I := I) (M := M) cov htor hmet curve field time parameter
        hstate.contMDiffAt
  · intro time _
    exact fieldGeodesicVariationEnergySecondDerivative_zero
      (I := I) (M := M) cov htor hmet curve field time hstate.contMDiffAt

theorem fieldGeodesicVariationEnergy_hasSecondDerivAt_of_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (first last : ℝ)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))) :
    HasSecondDerivAt
      (fieldGeodesicVariationEnergy (I := I) (M := M) curve field first last)
      (indexForm (I := I) (M := M) cov htor curve first last field field) 0 := by
  exact fieldGeodesicVariationEnergy_hasSecondDerivAt_of_nonempty_domination
    (I := I) (M := M) cov htor curve field first last
      (nonempty_fieldGeodesicVariationDomination_of_contMDiff
        (I := I) (M := M) cov htor hmet curve field first last hstate)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompactSpace M] in
theorem curvatureAlong_fieldAlongDifferentiableAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    [RegularSpace M] [SigmaCompactSpace M]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (first second third : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : FieldAlongDifferentiableAt (I := I) curve first time)
    (hsecond : FieldAlongDifferentiableAt (I := I) curve second time)
    (hthird : FieldAlongDifferentiableAt (I := I) curve third time) :
    FieldAlongDifferentiableAt (I := I) curve
      (fun current => curvatureAt (I := I) cov htor (curve current)
        (first current) (second current) (third current)) time := by
  let p := curve time
  let position := curveCoordinate (I := I) p curve
  let firstCoordinate := fieldAlongCoordinate (I := I) p curve first
  let secondCoordinate := fieldAlongCoordinate (I := I) p curve second
  let thirdCoordinate := fieldAlongCoordinate (I := I) p curve third
  have hsource : curve time ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, p, hsource, hposition⟩
  have hfirstCoordinate : DifferentiableAt ℝ firstCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve first time hcurve hsource hcurveDifferentiable).mp hfirst
  have hsecondCoordinate : DifferentiableAt ℝ secondCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve second time hcurve hsource hcurveDifferentiable).mp hsecond
  have hthirdCoordinate : DifferentiableAt ℝ thirdCoordinate time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve third time hcurve hsource hcurveDifferentiable).mp hthird
  refine ⟨p, hsource, ?_⟩
  have hcoordinateDifferentiable : DifferentiableAt ℝ
      (fun current => coordinateCurvature (I := I) (M := M) p
        (position current) (firstCoordinate current)
        (secondCoordinate current) (thirdCoordinate current)) time :=
    coordinateCurvature_comp_differentiableAt
      (I := I) (M := M) p position firstCoordinate secondCoordinate thirdCoordinate time
        ((extChartAt I p).map_source hsource)
        hposition hfirstCoordinate hsecondCoordinate hthirdCoordinate
  apply hcoordinateDifferentiable.congr_of_eventuallyEq
  have hnear : ∀ᶠ current in 𝓝 time, curve current ∈ (extChartAt I p).source :=
    ((isOpen_extChartAt_source p).preimage hcurve).mem_nhds hsource
  filter_upwards [hnear] with current hcurrent
  have hbase : curve current ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa [extChartAt_source] using hcurrent
  have hfirstModel : Submission.GeodesicODE.modelToTangent I p (curve current)
      (firstCoordinate current) = first current :=
    modelToTangent_coordinate p (curve current) hbase (first current)
  have hsecondModel : Submission.GeodesicODE.modelToTangent I p (curve current)
      (secondCoordinate current) = second current :=
    modelToTangent_coordinate p (curve current) hbase (second current)
  have hthirdModel : Submission.GeodesicODE.modelToTangent I p (curve current)
      (thirdCoordinate current) = third current :=
    modelToTangent_coordinate p (curve current) hbase (third current)
  have hcurvature := coordinateCurvature_eq_curvatureAt_inChart
    (I := I) (M := M) cov htor hmet p (curve current) hcurrent
      (firstCoordinate current) (secondCoordinate current) (thirdCoordinate current)
  rw [hfirstModel, hsecondModel, hthirdModel] at hcurvature
  change ((trivializationAt E (TangentSpace I) p)
    ⟨curve current, curvatureAt (I := I) cov htor (curve current)
      (first current) (second current) (third current)⟩).2 = _
  rw [← hcurvature]
  exact coordinate_modelToTangent
    (I := I) p (curve current) hbase
      (coordinateCurvature (I := I) (M := M) p (position current)
        (firstCoordinate current) (secondCoordinate current) (thirdCoordinate current))

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_inner_continuousOn_Icc
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time) :
    ContinuousOn (fun time => inner ℝ (firstField time) (secondField time))
      (Icc first last) := by
  intro time htime
  exact (fieldAlong_inner_hasDerivAt
    (I := I) (M := M) curve firstField secondField time hcurve
      (hposition time htime) (hfirst time htime)
      (hsecond time htime)).continuousAt.continuousWithinAt

set_option maxHeartbeats 1000000 in
theorem curvaturePairing_continuousOn_Icc
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hfirst : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time) :
    ContinuousOn
      (fun time => inner ℝ
        (curvatureAt (I := I) cov htor (curve time) (firstField time)
          (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time))
        (secondField time)) (Icc first last) := by
  intro time htime
  let curvatureField : FieldAlong (I := I) curve := fun current =>
    curvatureAt (I := I) cov htor (curve current) (firstField current)
      (curveVelocity (I := I) curve current) (curveVelocity (I := I) curve current)
  have hcurvature : FieldAlongDifferentiableAt (I := I) curve curvatureField time :=
    curvatureAlong_fieldAlongDifferentiableAt
      (I := I) (M := M) cov htor hmet curve firstField
        (curveVelocity (I := I) curve) (curveVelocity (I := I) curve) time hcurve
        (hposition time htime) (hfirst time htime)
        (hvelocity time htime) (hvelocity time htime)
  exact (fieldAlong_inner_hasDerivAt
    (I := I) (M := M) curve curvatureField secondField time hcurve
      (hposition time htime) hcurvature
      (hsecond time htime)).continuousAt.continuousWithinAt

set_option maxHeartbeats 1000000 in
theorem indexFormIntegrand_continuousOn_Icc_of_twiceDifferentiable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hfirst : ∀ time ∈ Icc first last,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve firstField time)
    (hsecond : ∀ time ∈ Icc first last,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve secondField time) :
    ContinuousOn
      (indexFormIntegrand (I := I) (M := M) cov htor curve firstField secondField)
      (Icc first last) := by
  let firstDerivative : FieldAlong (I := I) curve := fun current =>
    covariantDerivativeAlong (I := I) (M := M) curve firstField current
  let secondDerivative : FieldAlong (I := I) curve := fun current =>
    covariantDerivativeAlong (I := I) (M := M) curve secondField current
  have hderivativeInner : ContinuousOn
      (fun time => inner ℝ (firstDerivative time) (secondDerivative time))
      (Icc first last) :=
    fieldAlong_inner_continuousOn_Icc
      (I := I) (M := M) curve firstDerivative secondDerivative hcurve
        (fun time htime => (hposition time htime).differentiableAt (by norm_num))
        (fun time htime => (hfirst time htime).2)
        (fun time htime => (hsecond time htime).2)
  have hcurvatureInner := curvaturePairing_continuousOn_Icc
    (I := I) (M := M) cov htor hmet curve firstField secondField hcurve
      (fun time htime => (hposition time htime).differentiableAt (by norm_num))
      hvelocity (fun time htime => (hfirst time htime).1)
      (fun time htime => (hsecond time htime).1)
  exact hderivativeInner.sub hcurvatureInner

set_option maxHeartbeats 1000000 in
theorem indexFormIntegrable_of_twiceDifferentiable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hfirst : ∀ time ∈ Icc first last,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve firstField time)
    (hsecond : ∀ time ∈ Icc first last,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve secondField time) :
    IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last firstField secondField := by
  exact (indexFormIntegrand_continuousOn_Icc_of_twiceDifferentiable
    (I := I) (M := M) cov htor hmet curve firstField secondField hcurve
      hposition hvelocity hfirst hsecond).intervalIntegrable_of_Icc hfirstLast

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_inner_intervalIntegrable
    (curve : ℝ → M) (firstField secondField : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfirst : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time) :
    IntervalIntegrable (fun time => inner ℝ (firstField time) (secondField time))
      volume first last := by
  exact (fieldAlong_inner_continuousOn_Icc
    (I := I) (M := M) curve firstField secondField hcurve hposition hfirst
      hsecond).intervalIntegrable_of_Icc hfirstLast

set_option maxHeartbeats 1000000 in
theorem zeroInitialJacobiCoefficientDerivative_fieldAlongDifferentiableAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time)
    (time : ℝ) (htime : time ∈ times) (hsourceTime : source < time) :
    FieldAlongDifferentiableAt (I := I) curve
      (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field)) time := by
  let fields := zeroInitialJacobiBasisField
    (I := I) (M := M) cov htor hmet curve source hcurve hposition
  let coefficients := zeroInitialJacobiCoordinatesOn
    (I := I) (M := M) cov htor hmet curve source times hcurve hposition
      hinjective field
  let coefficientDerivative := jacobiCombinationCoefficientDerivative
    (I := I) Finset.univ curve fields coefficients
  let jacobiPart := jacobiCombinationDerivativePart
    (I := I) (M := M) Finset.univ curve fields coefficients
  have hcurveDifferentiable (current : ℝ) : CurveDifferentiableAt (I := I) curve current :=
    ⟨hcurve.continuousAt, curve current, mem_extChartAt_source (curve current),
      (hposition current).differentiableAt (by norm_num)⟩
  have hfields (index : Fin (Module.finrank ℝ E)) (current : ℝ) :
      FieldAlongTwiceDifferentiableAt
        (I := I) (M := M) curve (fields index) current :=
    (zeroInitialJacobiBasisField_isJacobiField
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
        index).2 current (Set.mem_univ current) |>.1
  have hcoefficients (index : Fin (Module.finrank ℝ E)) :
      DifferentiableAt ℝ (coefficients index) time :=
    zeroInitialJacobiCoordinatesOn_differentiableAt
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition
        hinjective field index time (htimesOpen.mem_nhds htime) hgeodesic (hfield time).1
  have hjacobiPart : FieldAlongDifferentiableAt (I := I) curve jacobiPart time :=
    jacobiCombinationDerivativePart_fieldAlongDifferentiableAt
      (I := I) (M := M) Finset.univ curve fields coefficients time hcurve
        (hcurveDifferentiable time) (fun index _ => hfields index time)
        (fun index _ => hcoefficients index)
  have hnegativeJacobiPart := fieldAlongDifferentiableAt_const_smul
    (I := I) curve jacobiPart (-1 : ℝ) time hcurve (hcurveDifferentiable time)
      hjacobiPart
  have hsum := fieldAlongDifferentiableAt_add
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve field current)
      (fun current => (-1 : ℝ) • jacobiPart current) time hcurve
      (hcurveDifferentiable time) (hfield time).2 hnegativeJacobiPart
  apply fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve field current +
        (-1 : ℝ) • jacobiPart current) coefficientDerivative time ?_ hsum
  filter_upwards [htimesOpen.mem_nhds htime,
    (isOpen_Ioi.mem_nhds hsourceTime)] with current hcurrentTimes hcurrentSource
  have hdata := zeroInitialJacobiCoordinatesOn_isIndexSquareDataAt
    (I := I) (M := M) cov htor hmet curve source current hgeodesic hcurve
      hposition times htimesOpen hinjective field current hcurrentTimes
      ⟨hcurrentSource.le, le_rfl⟩ (hfield current).1
  change covariantDerivativeAlong (I := I) (M := M) curve field current +
      (-1 : ℝ) • jacobiPart current = coefficientDerivative current
  have hderivative := hdata.1
  change covariantDerivativeAlong (I := I) (M := M) curve field current =
      coefficientDerivative current + jacobiPart current at hderivative
  rw [hderivative]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fieldAlongCoordinate_continuousOn_Icc
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Icc first last,
      curve time ∈ (extChartAt I p).source)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time) :
    ContinuousOn (fieldAlongCoordinate (I := I) p curve field)
      (Icc first last) := by
  intro time htime
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      hposition time htime⟩
  exact ((fieldAlongDifferentiableAt_iff_inChart
    (I := I) p curve field time hcurve (hsource time htime)
      hcurveDifferentiable).mp (hfield time htime)).continuousAt.continuousWithinAt

theorem jacobiFieldCoordinate_continuousOn_Icc
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (p : M) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) {first last : ℝ}
    (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Icc first last,
      curve time ∈ (extChartAt I p).source)
    (hposition : ∀ time ∈ Icc first last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hjacobi : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve field (Icc first last)) :
    ContinuousOn (fieldAlongCoordinate (I := I) p curve field)
      (Icc first last) := by
  exact fieldAlongCoordinate_continuousOn_Icc
    (I := I) (M := M) p curve field hcurve hsource
      (fun time htime => (hposition time htime).differentiableAt (by norm_num))
      (fun time htime => (hjacobi.2 time htime).1.1)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem covariantDerivativeAlongCoordinate_continuousOn_Icc
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hcurve : Continuous curve)
    (hsource : ∀ time ∈ Icc first last,
      curve time ∈ (extChartAt I p).source)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time) :
    ContinuousOn
      (fieldAlongCoordinate (I := I) p curve
        (fun time => covariantDerivativeAlong
          (I := I) (M := M) curve field time))
      (Icc first last) := by
  exact fieldAlongCoordinate_continuousOn_Icc
    (I := I) (M := M) p curve
      (fun time => covariantDerivativeAlong (I := I) (M := M) curve field time)
      hcurve hsource hposition (fun time htime => (hfield time htime).2)

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_squaredNorm_continuousOn_Icc
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time) :
    ContinuousOn (fun time => ‖field time‖ ^ 2) (Icc first last) := by
  simpa only [real_inner_self_eq_norm_sq] using
    (fieldAlong_inner_continuousOn_Icc
      (I := I) (M := M) curve field field hcurve hposition hfield hfield)

set_option maxHeartbeats 1000000 in
theorem zeroInitialJacobiCoefficientDerivative_coordinate_continuousOn_Icc
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time)
    {first last : ℝ}
    (hsourceChart : ∀ time ∈ Icc first last,
      curve time ∈ (extChartAt I p).source)
    (hintervalTimes : Icc first last ⊆ times)
    (hsourceTime : ∀ time ∈ Icc first last, source < time) :
    ContinuousOn
      (fieldAlongCoordinate (I := I) p curve
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field))) (Icc first last) := by
  apply fieldAlongCoordinate_continuousOn_Icc
    (I := I) (M := M) p curve
      (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field)) hcurve hsourceChart
  · intro time _
    exact (hposition time).differentiableAt (by norm_num)
  · intro time htime
    exact zeroInitialJacobiCoefficientDerivative_fieldAlongDifferentiableAt
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
        times htimesOpen hinjective field hfield time (hintervalTimes htime)
        (hsourceTime time htime)

set_option maxHeartbeats 1000000 in
theorem zeroInitialJacobiCoefficientDerivative_squaredNorm_continuousOn_Icc
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time)
    {first last : ℝ}
    (hintervalTimes : Icc first last ⊆ times)
    (hsourceTime : ∀ time ∈ Icc first last, source < time) :
    ContinuousOn
      (fun time => ‖jacobiCombinationCoefficientDerivative
        (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source hcurve hposition)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times hcurve hposition
              hinjective field) time‖ ^ 2) (Icc first last) := by
  apply fieldAlong_squaredNorm_continuousOn_Icc
    (I := I) (M := M) curve
      (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
        (zeroInitialJacobiBasisField
          (I := I) (M := M) cov htor hmet curve source hcurve hposition)
        (zeroInitialJacobiCoordinatesOn
          (I := I) (M := M) cov htor hmet curve source times hcurve hposition
            hinjective field)) hcurve
  · intro time _
    exact (hposition time).differentiableAt (by norm_num)
  · intro time htime
    exact zeroInitialJacobiCoefficientDerivative_fieldAlongDifferentiableAt
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
        times htimesOpen hinjective field hfield time (hintervalTimes htime)
        (hsourceTime time htime)

set_option maxHeartbeats 1000000 in
theorem zeroInitialJacobiCoefficientDerivative_square_intervalIntegrable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ current, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve current) curve) current)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hinjective : IsZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times hcurve hposition)
    (field : FieldAlong (I := I) curve)
    (hfield : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hintervalTimes : Icc first last ⊆ times)
    (hsourceTime : ∀ time ∈ Icc first last, source < time) :
    IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative
          (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective field) time)
        (jacobiCombinationCoefficientDerivative
          (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective field) time)) volume first last := by
  simpa only [real_inner_self_eq_norm_sq] using
    (zeroInitialJacobiCoefficientDerivative_squaredNorm_continuousOn_Icc
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
        times htimesOpen hinjective field hfield hintervalTimes
        hsourceTime).intervalIntegrable_of_Icc hfirstLast

end Submission.SphereTheorem
