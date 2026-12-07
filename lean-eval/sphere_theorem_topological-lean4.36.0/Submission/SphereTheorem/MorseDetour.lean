import Submission.SphereTheorem.MorseMinimax
import Submission.SphereTheorem.MorseLocalModel
import Submission.SphereTheorem.SurfaceOrientation
import Mathlib.Analysis.Calculus.DerivativeTest

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.tacticAnalysis.introMerge false

open LeanEval.Geometry.SphereTheorem
open Filter Set SignType MeasureTheory
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff VectorField CovariantDerivative Metric

namespace Submission.SphereTheorem

namespace MorseDetour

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

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem tangentState_add_contMDiff_two
    (base : (ℝ × ℝ) × ℝ → M)
    (first second :
      (input : (ℝ × ℝ) × ℝ) → TangentSpace I (base input))
    (hfirst :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I.tangent 2
        (fun input =>
          (⟨base input, first input⟩ : TangentBundle I M)))
    (hsecond :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I.tangent 2
        (fun input =>
          (⟨base input, second input⟩ : TangentBundle I M))) :
    ContMDiff
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun input =>
        (⟨base input, first input + second input⟩ : TangentBundle I M)) := by
  intro input
  let trivialization :=
    FiberBundle.trivializationAt E
      (fun x : M => TangentSpace I x) (base input)
  have hfirstAt := hfirst input
  have hsecondAt := hsecond input
  rw [Bundle.contMDiffAt_totalSpace] at hfirstAt hsecondAt ⊢
  refine ⟨hfirstAt.1, ?_⟩
  apply (hfirstAt.2.add hsecondAt.2).congr_of_eventuallyEq
  filter_upwards
      [hfirstAt.1.continuousAt.preimage_mem_nhds
        (trivialization.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt
            E (fun x : M => TangentSpace I x) (base input)))]
      with current hcurrent
  change base current ∈ trivialization.baseSet at hcurrent
  change
    (trivialization
        ⟨base current, first current + second current⟩).2 =
      (trivialization ⟨base current, first current⟩).2 +
        (trivialization ⟨base current, second current⟩).2
  exact (trivialization.linear ℝ hcurrent).map_add _ _

theorem geodesic_scaled_tangentState_eq
    (p : M) (v : TangentSpace I p) (radius time : ℝ) :
    (⟨geodesic (I := I) (M := M) p (radius • v) time,
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) p (radius • v)) time⟩ :
      TangentBundle I M) =
      ⟨geodesic (I := I) (M := M) p v (time * radius),
        radius • curveVelocity (I := I)
          (geodesic (I := I) (M := M) p v) (time * radius)⟩ := by
  have hcurves :
      geodesic (I := I) (M := M) p (radius • v) =
        (fun current : ℝ =>
          geodesic (I := I) (M := M) p v (current * radius)) := by
    funext current
    exact geodesic_scale (I := I) (M := M) p v radius current
  rw [hcurves]
  have hvelocity :=
    PolygonHomotopy.curveVelocity_geodesic_comp
      (I := I) (M := M) p v (fun current : ℝ => current * radius) time
        (contDiffAt_id.mul contDiffAt_const)
  change
    (⟨geodesic (I := I) (M := M) p v (time * radius),
        curveVelocity (I := I)
          (fun current : ℝ =>
            geodesic (I := I) (M := M) p v (current * radius)) time⟩ :
      TangentBundle I M) = _
  apply Bundle.TotalSpace.ext_iff.mpr
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  have hderiv :
      deriv (fun current : ℝ => current * radius) time = radius := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id time).mul_const radius).deriv
  rw [hderiv] at hvelocity
  exact hvelocity

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem tangentState_eq_of_transport_eq_to_common
    {p q target : M}
    {first : TangentSpace I p} {second : TangentSpace I q}
    (hfirst : p = target) (hsecond : q = target)
    (hfiber : hfirst ▸ first = hsecond ▸ second) :
    (⟨p, first⟩ : TangentBundle I M) = ⟨q, second⟩ := by
  subst target
  subst q
  exact Bundle.TotalSpace.mk_inj.mpr hfiber

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem tangent_transport_eq_of_total_eq_to_common
    {p q target : M}
    {first : TangentSpace I p} {second : TangentSpace I q}
    (htotal : (⟨p, first⟩ : TangentBundle I M) = ⟨q, second⟩)
    (hfirst : p = target) (hsecond : q = target) :
    hfirst ▸ first = hsecond ▸ second := by
  have hbase : p = q := congrArg Bundle.TotalSpace.proj htotal
  have hfiber : hbase ▸ first = second :=
    tangent_transport_eq_of_total_eq htotal hbase
  subst target
  subst q
  exact hfiber

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem ne_smul_of_inner_eq_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (connector velocity : F) (radius : ℝ)
    (horth : inner ℝ connector velocity = 0)
    (hvelocity : ‖velocity‖ = 1)
    (hradius : 0 < radius) :
    connector ≠ radius • velocity ∧
      connector ≠ -(radius • velocity) := by
  have hinner : inner ℝ velocity velocity = 1 := by
    rw [real_inner_self_eq_norm_sq, hvelocity]
    norm_num
  constructor
  · intro heq
    rw [heq, inner_smul_left, hinner, mul_one] at horth
    exact hradius.ne' horth
  · intro heq
    rw [heq, inner_neg_left, inner_smul_left, hinner, mul_one] at horth
    exact hradius.ne' (neg_eq_zero.mp horth)

theorem HasSecondDerivAt.eventually_strict_decrease_of_neg
    {energy : ℝ → ℝ} {secondDerivative : ℝ}
    (hsecond : HasSecondDerivAt energy secondDerivative 0)
    (hnegative : secondDerivative < 0)
    (hfirst : deriv energy 0 = 0)
    (hcontinuous : ContinuousAt energy 0) :
    ∀ᶠ parameter in 𝓝[≠] (0 : ℝ), energy parameter < energy 0 := by
  have hderivativeSign :
      ∀ᶠ parameter in 𝓝 (0 : ℝ),
        sign (deriv energy parameter) = sign (0 - parameter) := by
    apply eventually_nhdsWithin_sign_eq_of_deriv_neg
    · rw [hsecond.deriv]
      exact hnegative
    · exact hfirst
  have hleft :
      ∀ᶠ parameter in 𝓝[<] (0 : ℝ), 0 < deriv energy parameter :=
    deriv_pos_left_of_sign_deriv
      (hderivativeSign.filter_mono
        (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left))
  have hright :
      ∀ᶠ parameter in 𝓝[>] (0 : ℝ), deriv energy parameter < 0 :=
    deriv_neg_right_of_sign_deriv
      (hderivativeSign.filter_mono
        (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left))
  obtain ⟨left, hleftZero, hleft⟩ := (nhdsLT_basis 0).eventually_iff.mp hleft
  obtain ⟨right, hzeroRight, hright⟩ := (nhdsGT_basis 0).eventually_iff.mp hright
  rw [← nhdsLT_sup_nhdsGT (0 : ℝ), eventually_sup]
  constructor
  · refine (nhdsLT_basis 0).eventually_iff.mpr ⟨left, hleftZero, ?_⟩
    intro parameter hparameter
    have hparameterLeft : left < parameter := hparameter.1
    have hparameterZero : parameter < 0 := hparameter.2
    have hcontinuousOn : ContinuousOn energy (Icc parameter 0) := by
      intro current hcurrent
      rcases hcurrent.2.eq_or_lt with rfl | hcurrentZero
      · exact hcontinuous.continuousWithinAt
      · have hcurrentLeft : left < current :=
          hparameterLeft.trans_le hcurrent.1
        exact
          (differentiableAt_of_deriv_ne_zero
            (ne_of_gt (hleft ⟨hcurrentLeft, hcurrentZero⟩))).continuousAt
            |>.continuousWithinAt
    have hstrict :=
      strictMonoOn_of_deriv_pos (convex_Icc parameter 0) hcontinuousOn
        (fun current hcurrent => by
          have hcurrentIoo : current ∈ Ioo parameter 0 := by
            simpa only [interior_Icc, hparameterZero.le] using hcurrent
          exact hleft ⟨hparameterLeft.trans hcurrentIoo.1, hcurrentIoo.2⟩)
    exact hstrict (left_mem_Icc.mpr hparameterZero.le)
      (right_mem_Icc.mpr hparameterZero.le) hparameterZero
  · refine (nhdsGT_basis 0).eventually_iff.mpr ⟨right, hzeroRight, ?_⟩
    intro parameter hparameter
    have hzeroParameter : 0 < parameter := hparameter.1
    have hparameterRight : parameter < right := hparameter.2
    have hcontinuousOn : ContinuousOn energy (Icc 0 parameter) := by
      intro current hcurrent
      rcases hcurrent.1.eq_or_lt with rfl | hzeroCurrent
      · exact hcontinuous.continuousWithinAt
      · have hcurrentRight : current < right :=
          hcurrent.2.trans_lt hparameterRight
        exact
          (differentiableAt_of_deriv_ne_zero
            (ne_of_lt (hright ⟨hzeroCurrent, hcurrentRight⟩))).continuousAt
            |>.continuousWithinAt
    have hstrict :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 parameter) hcontinuousOn
        (fun current hcurrent => by
          have hcurrentIoo : current ∈ Ioo 0 parameter := by
            simpa only [interior_Icc, hzeroParameter.le] using hcurrent
          exact hright ⟨hcurrentIoo.1, hcurrentIoo.2.trans hparameterRight⟩)
    exact hstrict (left_mem_Icc.mpr hzeroParameter.le)
      (right_mem_Icc.mpr hzeroParameter.le) hzeroParameter

theorem ContDiffAt.hasSecondDerivAt
    {energy : ℝ → ℝ} (henergy : ContDiffAt ℝ 2 energy 0) :
    HasSecondDerivAt energy (deriv (deriv energy) 0) 0 := by
  unfold HasSecondDerivAt
  exact
    (henergy.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt

theorem secondDeriv_le_of_eventually_le
    {minor major : ℝ → ℝ} {majorSecond : ℝ}
    (hminor : ContDiffAt ℝ 2 minor 0)
    (hmajorSecond : HasSecondDerivAt major majorSecond 0)
    (hmajorDifferentiable :
      ∀ᶠ parameter in 𝓝 (0 : ℝ), DifferentiableAt ℝ major parameter)
    (hle : ∀ᶠ parameter in 𝓝 (0 : ℝ), minor parameter ≤ major parameter)
    (hcontact : minor 0 = major 0) :
    deriv (deriv minor) 0 ≤ majorSecond := by
  let gap : ℝ → ℝ := fun parameter => major parameter - minor parameter
  have hminorSecond :=
    Submission.SphereTheorem.MorseDetour.ContDiffAt.hasSecondDerivAt hminor
  have hminorDifferentiable :
      ∀ᶠ parameter in 𝓝 (0 : ℝ), DifferentiableAt ℝ minor parameter := by
    filter_upwards [hminor.eventually (by norm_num)] with parameter hparameter
    exact (hparameter.of_le (by norm_num)).differentiableAt_one
  have hgapSecond :
      HasSecondDerivAt gap
        (majorSecond - deriv (deriv minor) 0) 0 := by
    unfold HasSecondDerivAt
    have hraw := hmajorSecond.sub hminorSecond
    apply hraw.congr_of_eventuallyEq
    filter_upwards [hmajorDifferentiable, hminorDifferentiable]
        with parameter hmajorParameter hminorParameter
    exact deriv_sub hmajorParameter hminorParameter
  have hgapMin : IsLocalMin gap 0 := by
    filter_upwards [hle] with parameter hparameter
    dsimp only [gap]
    rw [hcontact]
    linarith
  have hgapDifferentiable :
      ∀ᶠ parameter in 𝓝 (0 : ℝ), DifferentiableAt ℝ gap parameter := by
    filter_upwards [hmajorDifferentiable, hminorDifferentiable]
        with parameter hmajorParameter hminorParameter
    exact hmajorParameter.sub hminorParameter
  have hnonnegative :=
    HasSecondDerivAt.nonnegative_of_localMin
      hgapSecond hgapMin hgapDifferentiable
  linarith

theorem HasSecondDerivAt.const_mul
    {energy : ℝ → ℝ} {secondDerivative constant : ℝ}
    (hsecond : HasSecondDerivAt energy secondDerivative 0)
    (hdifferentiable :
      ∀ᶠ parameter in 𝓝 (0 : ℝ), DifferentiableAt ℝ energy parameter) :
    HasSecondDerivAt
      (fun parameter => constant * energy parameter)
      (constant * secondDerivative) 0 := by
  unfold HasSecondDerivAt at hsecond ⊢
  have hraw := hsecond.const_mul constant
  apply hraw.congr_of_eventuallyEq
  filter_upwards [hdifferentiable] with parameter hparameter
  exact deriv_const_mul constant hparameter

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem fieldGeodesicVariationEnergy_hasDerivAt_zero_of_boundaryPairing_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hacceleration : ∀ time ∈ Icc first last,
      covariantDerivativeAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) time = 0)
    (hboundary :
      inner ℝ (field last) (curveVelocity (I := I) curve last) =
        inner ℝ (field first) (curveVelocity (I := I) curve first))
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun time => (⟨curve time, field time⟩ : TangentBundle I M))) :
    HasDerivAt
      (fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last)
      0 0 := by
  obtain ⟨domination⟩ :=
    nonempty_fieldGeodesicVariationDomination_of_contMDiff
      (I := I) (M := M) cov htor hmet curve field first last hstate
  let variationTerm : ℝ → ℝ := fun time =>
    inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) curve field time)
      (curveVelocity (I := I) curve time)
  have henergyDerivative :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (domination.neighborhood_open.mem_nhds domination.zero_mem)
      (by
        filter_upwards
            [domination.neighborhood_open.mem_nhds domination.zero_mem]
            with parameter hparameter
        exact domination.density_measurable parameter hparameter)
      (domination.density_integrable 0 domination.zero_mem)
      (domination.first_measurable 0 domination.zero_mem)
      domination.density_lipschitz domination.firstBound_integrable
      (domination.density_hasDerivAt 0 domination.zero_mem)
  have hfirstEq :
      domination.firstDerivative 0 =ᵐ[volume.restrict (uIoc first last)]
        variationTerm := by
    change ∀ᵐ time ∂volume.restrict (uIoc first last),
      domination.firstDerivative 0 time = variationTerm time
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards
        [domination.density_hasDerivAt 0 domination.zero_mem]
        with time htimeDerivative
    intro htime
    have hactual :=
      fieldGeodesicVariationEnergyDensity_hasDerivAt
        (I := I) (M := M) cov htor hmet curve field time 0
          hstate.contMDiffAt
    have heq := htimeDerivative htime |>.unique hactual
    have hactualValue :
        fieldGeodesicVariationEnergyFirstDerivative
            (I := I) (M := M) curve field 0 time =
          variationTerm time := by
      let radial :=
        geodesic (I := I) (M := M) (curve time) (field time)
      let variation :=
        fieldGeodesicVariationVelocity
          (I := I) (M := M) curve field time
      change inner ℝ
          (covariantDerivativeAlong
            (I := I) (M := M) radial variation 0)
          (variation 0) =
        variationTerm time
      rw [show covariantDerivativeAlong
          (I := I) (M := M) radial variation 0 =
            covariantDerivativeAlong
              (I := I) (M := M) curve field time by
        exact fieldGeodesicVariationVelocity_covariantDerivative_zero
          (I := I) (M := M) cov htor hmet curve field time
            hstate.contMDiffAt]
      rw [show variation 0 = curveVelocity (I := I) curve time by
        exact fieldGeodesicVariationVelocity_zero
          (I := I) (M := M) curve field time]
      rw [show radial 0 = curve time by
        exact geodesic_initial
          (I := I) (M := M) (curve time) (field time)]
    exact heq.trans hactualValue
  have hvariationIntegrable :
      IntervalIntegrable variationTerm volume first last :=
    henergyDerivative.1.congr_ae hfirstEq
  let accelerationTerm : ℝ → ℝ := fun time =>
    inner ℝ (field time)
      (covariantDerivativeAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) time)
  have haccelerationZero : EqOn accelerationTerm 0 (uIoo first last) := by
    intro time htime
    unfold accelerationTerm
    rw [hacceleration time]
    · exact inner_zero_right _
    · rw [uIoo_of_le hfirstLast] at htime
      exact ⟨htime.1.le, htime.2.le⟩
  have haccelerationIntegrable :
      IntervalIntegrable accelerationTerm volume first last := by
    apply intervalIntegrable_const.congr_uIoo
    exact haccelerationZero.symm
  have haccelerationIntegral :
      (∫ time in first..last, accelerationTerm time) = 0 := by
    calc
      (∫ time in first..last, accelerationTerm time) =
          ∫ _time in first..last, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro time htime
        unfold accelerationTerm
        rw [hacceleration time
          (by simpa only [uIcc_of_le hfirstLast] using htime)]
        exact inner_zero_right _
      _ = 0 := intervalIntegral.integral_zero
  have hintegration :=
    firstVariation_integrationByParts
      (I := I) (M := M) curve field hfirstLast hcurve hposition
        hfield hvelocity hvariationIntegrable haccelerationIntegrable
  have hvariationIntegral :
      (∫ time in first..last, variationTerm time) = 0 := by
    change
      (∫ time in first..last, variationTerm time) =
        inner ℝ (field last) (curveVelocity (I := I) curve last) -
          inner ℝ (field first) (curveVelocity (I := I) curve first) -
            ∫ time in first..last, accelerationTerm time at hintegration
    rw [hintegration]
    rw [hboundary, haccelerationIntegral]
    ring
  have hderivativeIntegral :
      (∫ time in first..last, domination.firstDerivative 0 time) = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict hfirstEq]
    exact hvariationIntegral
  exact henergyDerivative.2.congr_deriv hderivativeIntegral

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem fieldGeodesicVariationEnergy_hasDerivAt_zero_of_fixedEndpoints
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last,
      DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hvelocity : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hacceleration : ∀ time ∈ Icc first last,
      covariantDerivativeAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) time = 0)
    (hfieldFirst : field first = 0) (hfieldLast : field last = 0)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun time => (⟨curve time, field time⟩ : TangentBundle I M))) :
    HasDerivAt
      (fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last)
      0 0 := by
  apply fieldGeodesicVariationEnergy_hasDerivAt_zero_of_boundaryPairing_eq
    (I := I) (M := M) cov htor hmet curve field hfirstLast hcurve hposition
      hfield hvelocity hacceleration
  · calc
      inner ℝ (field last) (curveVelocity (I := I) curve last) = 0 := by
        rw [hfieldLast, inner_zero_left]
      _ = inner ℝ (field first) (curveVelocity (I := I) curve first) := by
        rw [hfieldFirst, inner_zero_left]
  · exact hstate

omit [CompleteSpace E] [Nonempty M] in
theorem fieldGeodesicVariation_pathELength_eq_ofReal_integral_speed
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    Manifold.pathELength I
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter) first last =
      ENNReal.ofReal
        (∫ time in first..last,
          fieldGeodesicVariationSpeed
            (I := I) (M := M) curve field parameter time) := by
  let varied : ℝ → M := fun time =>
    fieldGeodesicVariation (I := I) (M := M) curve field parameter time
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  have hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 varied :=
    fieldGeodesicVariation_contMDiff_two
      (I := I) (M := M) curve field hstate parameter
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hspeedDerivative : ∀ time,
      ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ = speed time := by
    intro time
    rw [mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
      (I := I) varied time ((hvariedSmooth.of_le (by norm_num)) time)]
    rfl
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hspeedIntegrableOn : IntegrableOn speed (Icc first last) :=
    hspeedContinuous.continuousOn.integrableOn_Icc
  calc
    (∫⁻ time in Icc first last,
        ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ₑ) =
        ∫⁻ time in Icc first last, ‖speed time‖ₑ := by
          apply setLIntegral_congr_fun measurableSet_Icc
          intro time _
          change ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ₑ = ‖speed time‖ₑ
          rw [← ofReal_norm, ← ofReal_norm, hspeedDerivative]
          apply congrArg ENNReal.ofReal
          exact (Real.norm_of_nonneg (by
            dsimp only [speed, fieldGeodesicVariationSpeed]
            exact norm_nonneg _)).symm
    _ = ENNReal.ofReal (∫ time in Icc first last, speed time) := by
          rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
            hspeedIntegrableOn]
          apply congrArg ENNReal.ofReal
          exact setIntegral_congr_fun measurableSet_Icc fun time _ =>
            Real.norm_of_nonneg (norm_nonneg _)
    _ = ENNReal.ofReal (∫ time in first..last, speed time) := by
          rw [intervalIntegral.integral_of_le hfirstLast,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]

theorem fieldGeodesicVariation_endpoint_eq_of_tangentState_eq
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (first last parameter : ℝ)
    (hstate :
      (⟨curve last, field last⟩ : TangentBundle I M) =
        (⟨curve first, field first⟩ : TangentBundle I M)) :
    fieldGeodesicVariation
        (I := I) (M := M) curve field parameter last =
      fieldGeodesicVariation
        (I := I) (M := M) curve field parameter first := by
  unfold fieldGeodesicVariation geodesic
  exact congrArg
    (fun state : TangentBundle I M =>
      (globalGeodesicOrbit (I := I) (M := M) state parameter).1)
    hstate

structure PeriodicStrictShorteningData (period : ℝ) where
  parameter : ℝ
  parameter_ne : parameter ≠ 0
  varied : ℝ → M
  closed : varied period = varied 0
  pathELength_lt :
    Manifold.pathELength I varied 0 period < ENNReal.ofReal period

noncomputable def periodicStrictShorteningData_of_parameter
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period parameter : ℝ) (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hparameterNe : parameter ≠ 0)
    (hparameterEnergy :
      fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period parameter <
        period / 2) :
    PeriodicStrictShorteningData (I := I) (M := M) period := by
  let varied : ℝ → M := fun time =>
    fieldGeodesicVariation
      (I := I) (M := M) curve field parameter time
  let speed : ℝ → ℝ :=
    fieldGeodesicVariationSpeed
      (I := I) (M := M) curve field parameter
  let speedIntegral : ℝ := ∫ time in (0 : ℝ)..period, speed time
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hspeedIntegralNonnegative : 0 ≤ speedIntegral := by
    exact intervalIntegral.integral_nonneg hperiod.le fun time _ =>
      norm_nonneg _
  have hspeedSquareLower :
      speedIntegral ^ 2 / period ≤
        ∫ time in (0 : ℝ)..period, speed time ^ 2 := by
    have hraw :=
      continuous_speed_sq_integral_lower_bound
        speed hperiod hspeedContinuous le_rfl hspeedIntegralNonnegative
    simpa only [sub_zero] using hraw
  have hspeedSquareStrict :
      (∫ time in (0 : ℝ)..period, speed time ^ 2) < period := by
    have henergyIdentity :=
      fieldGeodesicVariationEnergy_eq_integral_speed_sq
        (I := I) (M := M) curve field 0 period parameter
    change
      fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period parameter =
        (2 : ℝ)⁻¹ * ∫ time in (0 : ℝ)..period, speed time ^ 2
      at henergyIdentity
    rw [henergyIdentity] at hparameterEnergy
    nlinarith
  have hspeedIntegralLt : speedIntegral < period := by
    have hdivLt :
        speedIntegral ^ 2 / period < period :=
      lt_of_le_of_lt hspeedSquareLower hspeedSquareStrict
    have hsquareLt : speedIntegral ^ 2 < period ^ 2 := by
      have hscaled := (div_lt_iff₀ hperiod).mp hdivLt
      simpa only [pow_two] using hscaled
    exact (sq_lt_sq₀ hspeedIntegralNonnegative hperiod.le).mp hsquareLt
  have hclosed : varied period = varied 0 :=
    fieldGeodesicVariation_endpoint_eq_of_tangentState_eq
      (I := I) (M := M) curve field 0 period parameter hstatePeriodic
  have hpathLength :=
    fieldGeodesicVariation_pathELength_eq_ofReal_integral_speed
      (I := I) (M := M) curve field hperiod.le hstate parameter
  have hpathLengthLt :
      Manifold.pathELength I varied 0 period < ENNReal.ofReal period := by
    rw [hpathLength]
    exact (ENNReal.ofReal_lt_ofReal_iff hperiod).2 hspeedIntegralLt
  exact {
    parameter := parameter
    parameter_ne := hparameterNe
    varied := varied
    closed := hclosed
    pathELength_lt := hpathLengthLt }

theorem exists_periodicStrictShorteningData_of_negative_secondVariation
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period secondDerivative : ℝ) (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hfirst :
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period)
        0 0)
    (hsecond :
      HasSecondDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period)
        secondDerivative 0)
    (hnegative : secondDerivative < 0)
    (henergyZero :
      fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period 0 =
        period / 2) :
    Nonempty (PeriodicStrictShorteningData
      (I := I) (M := M) period) := by
  let energy :=
    fieldGeodesicVariationEnergy
      (I := I) (M := M) curve field 0 period
  have hstrict :
      ∀ᶠ parameter in 𝓝[≠] (0 : ℝ), energy parameter < energy 0 :=
    HasSecondDerivAt.eventually_strict_decrease_of_neg
      hsecond hnegative hfirst.deriv hfirst.continuousAt
  have hnonzero :
      ∀ᶠ parameter in 𝓝[≠] (0 : ℝ), parameter ≠ 0 :=
    self_mem_nhdsWithin
  obtain ⟨parameter, hparameterNe, hparameterEnergy⟩ :=
    (hnonzero.and hstrict).exists
  refine ⟨periodicStrictShorteningData_of_parameter
    (I := I) (M := M) curve field period parameter hperiod hstate
      hstatePeriodic hparameterNe ?_⟩
  rw [← henergyZero]
  exact hparameterEnergy

structure PeriodicStrictShorteningSequenceData
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period : ℝ) where
  parameter : ℕ → ℝ
  parameter_ne : ∀ index, parameter index ≠ 0
  parameter_tendsto :
    Tendsto parameter atTop (𝓝 0)
  energy_lt : ∀ index,
    fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field 0 period (parameter index) <
      period / 2

noncomputable def PeriodicStrictShorteningSequenceData.shortening
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (index : ℕ) :
    PeriodicStrictShorteningData (I := I) (M := M) period :=
  periodicStrictShorteningData_of_parameter
    (I := I) (M := M) curve field period (data.parameter index)
      hperiod hstate hstatePeriodic (data.parameter_ne index)
      (data.energy_lt index)

theorem nonempty_periodicStrictShorteningSequenceData_of_negative_secondVariation
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period secondDerivative : ℝ)
    (hfirst :
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period)
        0 0)
    (hsecond :
      HasSecondDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period)
        secondDerivative 0)
    (hnegative : secondDerivative < 0)
    (henergyZero :
      fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period 0 =
        period / 2) :
    Nonempty (PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period) := by
  let energy :=
    fieldGeodesicVariationEnergy
      (I := I) (M := M) curve field 0 period
  have hstrict :
      ∀ᶠ parameter in 𝓝[≠] (0 : ℝ), energy parameter < energy 0 :=
    HasSecondDerivAt.eventually_strict_decrease_of_neg
      hsecond hnegative hfirst.deriv hfirst.continuousAt
  let raw : ℕ → ℝ := fun index => 1 / ((index : ℝ) + 1)
  have hrawTendsto : Tendsto raw atTop (𝓝 (0 : ℝ)) := by
    simpa only [raw] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrawNe : ∀ index, raw index ≠ 0 := by
    intro index
    positivity
  have hrawPunctured :
      Tendsto raw atTop (𝓝[≠] (0 : ℝ)) := by
    rw [nhdsWithin]
    refine tendsto_inf.2 ⟨hrawTendsto, ?_⟩
    exact tendsto_principal.2 (Eventually.of_forall fun index => by
      simpa only [mem_compl_iff, mem_singleton_iff] using hrawNe index)
  have hrawStrict :
      ∀ᶠ index in atTop, energy (raw index) < energy 0 :=
    hrawPunctured.eventually hstrict
  obtain ⟨shift, hshift⟩ := eventually_atTop.1 hrawStrict
  let parameter : ℕ → ℝ := fun index => raw (index + shift)
  have hparameterTendsto :
      Tendsto parameter atTop (𝓝 (0 : ℝ)) :=
    hrawTendsto.comp (tendsto_add_atTop_nat shift)
  refine ⟨{
    parameter := parameter
    parameter_ne := fun index => hrawNe (index + shift)
    parameter_tendsto := hparameterTendsto
    energy_lt := ?_ }⟩
  intro index
  have henergyStrict :
      energy (parameter index) < energy 0 := by
    exact hshift (index + shift) (Nat.le_add_left shift index)
  change
    fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field 0 period (parameter index) <
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field 0 period 0
    at henergyStrict
  rw [henergyZero] at henergyStrict
  exact henergyStrict

theorem PeriodicStrictShorteningData.exists_farthest_time
    {period : ℝ} (data : PeriodicStrictShorteningData
      (I := I) (M := M) period)
    (hperiod : 0 < period)
    (hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 data.varied) :
    ∃ time ∈ Icc (0 : ℝ) period,
      IsMaxOn (fun current => dist (data.varied 0) (data.varied current))
        (Icc (0 : ℝ) period) time ∧
      dist (data.varied 0) (data.varied time) < period / 2 := by
  have hcontinuous :
      Continuous (fun current => dist (data.varied 0) (data.varied current)) :=
    continuous_const.dist hvariedSmooth.continuous
  obtain ⟨time, htime, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 hperiod.le) hcontinuous.continuousOn
  let firstLength := Manifold.pathELength I data.varied 0 time
  let secondLength := Manifold.pathELength I data.varied time period
  let totalLength := Manifold.pathELength I data.varied 0 period
  have htotalFinite : totalLength ≠ (⊤ : ENNReal) := by
    exact ne_of_lt (data.pathELength_lt.trans ENNReal.ofReal_lt_top)
  have hfirstLe : firstLength ≤ totalLength :=
    Manifold.pathELength_mono (I := I) (γ := data.varied) le_rfl htime.2
  have hsecondLe : secondLength ≤ totalLength :=
    Manifold.pathELength_mono (I := I) (γ := data.varied) htime.1 le_rfl
  have hfirstFinite : firstLength ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top htotalFinite hfirstLe
  have hsecondFinite : secondLength ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top htotalFinite hsecondLe
  have hadd : firstLength + secondLength = totalLength :=
    Manifold.pathELength_add (I := I) (γ := data.varied) htime.1 htime.2
  have hfirstSmooth : CMDiff[Icc (0 : ℝ) time] 1 data.varied :=
    hvariedSmooth.contMDiffOn.of_le (by norm_num)
  have hsecondSmooth : CMDiff[Icc time period] 1 data.varied :=
    hvariedSmooth.contMDiffOn.of_le (by norm_num)
  have hfirstEDist :
      edist (data.varied 0) (data.varied time) ≤ firstLength := by
    rw [show edist (data.varied 0) (data.varied time) =
        Manifold.riemannianEDist I (data.varied 0) (data.varied time) from
      IsRiemannianManifold.out _ _]
    exact Manifold.riemannianEDist_le_pathELength
      (I := I) hfirstSmooth rfl rfl htime.1
  have hsecondEDist :
      edist (data.varied 0) (data.varied time) ≤ secondLength := by
    have hraw :
        edist (data.varied time) (data.varied period) ≤ secondLength := by
      rw [show edist (data.varied time) (data.varied period) =
          Manifold.riemannianEDist I (data.varied time) (data.varied period) from
        IsRiemannianManifold.out _ _]
      exact Manifold.riemannianEDist_le_pathELength
        (I := I) hsecondSmooth rfl rfl htime.2
    calc
      edist (data.varied 0) (data.varied time) =
          edist (data.varied time) (data.varied period) := by
        rw [data.closed]
        exact edist_comm _ _
      _ ≤ secondLength := hraw
  have hfirstDist :
      dist (data.varied 0) (data.varied time) ≤ firstLength.toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hfirstFinite hfirstEDist
  have hsecondDist :
      dist (data.varied 0) (data.varied time) ≤ secondLength.toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hsecondFinite hsecondEDist
  have haddReal :
      firstLength.toReal + secondLength.toReal = totalLength.toReal := by
    rw [← ENNReal.toReal_add hfirstFinite hsecondFinite, hadd]
  have htotalReal : totalLength.toReal < period := by
    have hraw :=
      (ENNReal.toReal_lt_toReal htotalFinite ENNReal.ofReal_ne_top).2
        data.pathELength_lt
    simpa [ENNReal.toReal_ofReal hperiod.le] using hraw
  refine ⟨time, htime, hmax, ?_⟩
  linarith

structure FarthestConnectorData
    {period : ℝ}
    (shortening : PeriodicStrictShorteningData
      (I := I) (M := M) period)
    (time : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_half : radius < period / 2
  tangentState : TangentBundle I M
  base :
    tangentState.1 = shortening.varied time
  endpoint :
    expMap (I := I) (M := M) tangentState.1 tangentState.2 =
      shortening.varied 0
  norm :
    ‖tangentState.2‖ =
      dist (shortening.varied 0) (shortening.varied time)
  minimizing :
    IsMinimizingExpMapVector
      (I := I) (M := M) tangentState.1 tangentState.2

theorem PeriodicStrictShorteningData.nonempty_farthestConnectorData
    {period time : ℝ}
    (shortening : PeriodicStrictShorteningData
      (I := I) (M := M) period)
    (hperiod : 0 < period)
    (hdistance :
      dist (shortening.varied 0) (shortening.varied time) < period / 2)
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)) :
    Nonempty (FarthestConnectorData
      (I := I) (M := M) shortening time) := by
  let distance := dist (shortening.varied 0) (shortening.varied time)
  let radius := (distance + period / 2) / 2
  have hhalfPos : 0 < period / 2 := by linarith
  have hradiusPos : 0 < radius := by
    have hdistanceNonneg :
        0 ≤ dist (shortening.varied 0) (shortening.varied time) :=
      dist_nonneg
    dsimp only [radius]
    linarith
  have hdistanceRadius : distance ≤ radius := by
    dsimp only [radius, distance]
    linarith
  have hradiusHalf : radius < period / 2 := by
    dsimp only [radius, distance]
    linarith
  have hradiusGlobal :
      radius < globalInjectivityRadius (I := I) (M := M) := by
    rwa [← hhalf]
  let endpoints :
      ↥(ShortEndpointPair.set (M := M) radius) :=
    ⟨(shortening.varied time, shortening.varied 0), by
      change dist (shortening.varied 0) (shortening.varied time) ≤ radius
      exact hdistanceRadius⟩
  let tangentState :=
    ShortEndpointPair.tangentState
      (I := I) (M := M) radius hradiusPos hradiusGlobal endpoints
  have hbase :
      tangentState.1 = shortening.varied time := by
    exact ShortEndpointPair.tangentState_base
      (I := I) radius hradiusPos hradiusGlobal endpoints
  have hendpoint :
      expMap (I := I) (M := M) tangentState.1 tangentState.2 =
        shortening.varied 0 := by
    exact ShortEndpointPair.tangentState_endpoint
      (I := I) radius hradiusPos hradiusGlobal endpoints
  have hnorm :
      ‖tangentState.2‖ =
        dist (shortening.varied 0) (shortening.varied time) := by
    have hraw :=
      ShortEndpointPair.tangentState_norm
        (I := I) radius hradiusPos hradiusGlobal endpoints
    change ‖tangentState.2‖ =
      dist (shortening.varied time) (shortening.varied 0) at hraw
    simpa only [dist_comm] using hraw
  have hminimizing :
      IsMinimizingExpMapVector
        (I := I) (M := M) tangentState.1 tangentState.2 := by
    unfold IsMinimizingExpMapVector
    rw [hnorm, hendpoint, hbase]
    exact dist_comm _ _
  exact ⟨{
    radius := radius
    radius_pos := hradiusPos
    radius_lt_half := hradiusHalf
    tangentState := tangentState
    base := hbase
    endpoint := hendpoint
    norm := hnorm
    minimizing := hminimizing }⟩

structure PeriodicStrictShorteningFarthestData
    {period : ℝ}
    (shortening : PeriodicStrictShorteningData
      (I := I) (M := M) period) where
  time : ℝ
  time_mem : time ∈ Icc (0 : ℝ) period
  isMax :
    IsMaxOn (fun current => dist (shortening.varied 0) (shortening.varied current))
      (Icc (0 : ℝ) period) time
  distance_lt :
    dist (shortening.varied 0) (shortening.varied time) < period / 2
  connector :
    FarthestConnectorData (I := I) (M := M) shortening time

theorem PeriodicStrictShorteningData.nonempty_farthestData
    {period : ℝ}
    (shortening : PeriodicStrictShorteningData
      (I := I) (M := M) period)
    (hperiod : 0 < period)
    (hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 shortening.varied)
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)) :
    Nonempty (PeriodicStrictShorteningFarthestData
      (I := I) (M := M) shortening) := by
  obtain ⟨time, htime, hmax, hdistance⟩ :=
    shortening.exists_farthest_time hperiod hvariedSmooth
  obtain ⟨connector⟩ :=
    shortening.nonempty_farthestConnectorData hperiod hdistance hhalf
  exact ⟨{
    time := time
    time_mem := htime
    isMax := hmax
    distance_lt := hdistance
    connector := connector }⟩

theorem PeriodicStrictShorteningFarthestData.connector_inner_curveVelocity_eq_zero
    {period : ℝ}
    (shortening : PeriodicStrictShorteningData
      (I := I) (M := M) period)
    (farthest : PeriodicStrictShorteningFarthestData
      (I := I) (M := M) shortening)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hperiod : 0 < period)
    (hperiodPi : period < Real.pi)
    (hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 shortening.varied)
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M))
    (hdistancePos :
      0 < dist (shortening.varied 0)
        (shortening.varied farthest.time)) :
    inner ℝ
        (farthest.connector.base ▸ farthest.connector.tangentState.2)
        (curveVelocity (I := I) shortening.varied farthest.time) =
      0 := by
  obtain ⟨reverse⟩ :=
    exists_reversedExpMapVectorData
      (I := I) (M := M)
      farthest.connector.tangentState.1
      (shortening.varied 0)
      farthest.connector.tangentState.2
      farthest.connector.endpoint
  have hreverseEndpoint :
      expMap (I := I) (M := M)
          (shortening.varied 0) reverse.backward =
        shortening.varied farthest.time :=
    reverse.backward_endpoint.trans farthest.connector.base
  have hreverseNorm :
      ‖reverse.backward‖ =
        dist (shortening.varied 0)
          (shortening.varied farthest.time) := by
    rw [reverse.backward_norm, farthest.connector.norm]
  have hreverseNormPi : ‖reverse.backward‖ < Real.pi / 2 := by
    rw [hreverseNorm]
    exact farthest.distance_lt.trans (div_lt_div_of_pos_right hperiodPi (by norm_num))
  have hreverseNormGlobal :
      ‖reverse.backward‖ <
        globalInjectivityRadius (I := I) (M := M) := by
    rw [← hhalf, hreverseNorm]
    exact farthest.distance_lt
  have hinjective :
      Function.Injective
        (expMapTangentMap
          (I := I) (M := M)
          (shortening.varied 0) reverse.backward) :=
    LongHomotopy.expMapTangentMap_injective_of_norm_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
      (shortening.varied 0) reverse.backward hreverseNormPi
  let localDiffeomorph :=
    LongHomotopy.expMap_isLocalDiffeomorphAt_of_tangentMap_injective
      (I := I) (M := M)
      (shortening.varied 0) reverse.backward hinjective
  let lift : ℝ → TangentSpace I (shortening.varied 0) :=
    localDiffeomorph.localInverse ∘ shortening.varied
  have hliftTime : lift farthest.time = reverse.backward := by
    dsimp only [lift]
    rw [Function.comp_apply, ← hreverseEndpoint]
    exact localDiffeomorph.localInverse_left_inv
      localDiffeomorph.localInverse_mem_target
  have hpathSource :
      ∀ᶠ current in 𝓝 farthest.time,
        shortening.varied current ∈ localDiffeomorph.localInverse.source := by
    apply hvariedSmooth.continuous.continuousAt.preimage_mem_nhds
    have hcenter :
        shortening.varied farthest.time ∈
          localDiffeomorph.localInverse.source := by
      rw [← hreverseEndpoint]
      exact localDiffeomorph.localInverse_mem_source
    exact localDiffeomorph.localInverse.open_source.mem_nhds hcenter
  have hexp :
      (fun current =>
        expMap (I := I) (M := M)
          (shortening.varied 0) (lift current)) =ᶠ[𝓝 farthest.time]
        shortening.varied := by
    filter_upwards [hpathSource] with current hcurrent
    dsimp only [lift]
    rw [Function.comp_apply]
    exact localDiffeomorph.localInverse_right_inv hcurrent
  have hliftContinuous : ContinuousAt lift farthest.time := by
    dsimp only [lift]
    exact localDiffeomorph.localInverse_contMDiffAt.continuousAt.comp_of_eq
      hvariedSmooth.continuous.continuousAt hreverseEndpoint.symm
  have hliftSmooth : ContDiffAt ℝ 1 lift farthest.time := by
    apply LongHomotopy.contDiffAt_of_continuous_expMap_lift
      (I := I) (M := M) cov htor hmet hpinch
      (shortening.varied 0) shortening.varied lift farthest.time
      ((hvariedSmooth.of_le (by norm_num)) farthest.time)
      hliftContinuous
    · rwa [hliftTime]
    · exact hexp
  have hliftNormGlobal :
      ∀ᶠ current in 𝓝 farthest.time,
        ‖lift current‖ <
          globalInjectivityRadius (I := I) (M := M) := by
    have hnormContinuous :
        ContinuousAt (fun current => ‖lift current‖) farthest.time :=
      continuous_norm.continuousAt.comp hliftContinuous
    apply hnormContinuous.eventually_lt continuousAt_const
    rwa [hliftTime]
  have hnormDistance :
      (fun current => ‖lift current‖) =ᶠ[𝓝 farthest.time]
        (fun current =>
          dist (shortening.varied 0) (shortening.varied current)) := by
    filter_upwards [hexp, hliftNormGlobal] with current hcurrent hnorm
    have hminimizing :=
      isMinimizingExpMapVector_of_norm_lt_globalInjectivityRadius
        (I := I) (M := M)
        (shortening.varied 0) (lift current) hnorm
    unfold IsMinimizingExpMapVector at hminimizing
    rw [hcurrent] at hminimizing
    exact hminimizing
  have htimeNeZero : farthest.time ≠ 0 := by
    intro htime
    rw [htime, dist_self] at hdistancePos
    exact lt_irrefl 0 hdistancePos
  have htimeNePeriod : farthest.time ≠ period := by
    intro htime
    rw [htime, shortening.closed, dist_self] at hdistancePos
    exact lt_irrefl 0 hdistancePos
  have htimePos : 0 < farthest.time :=
    lt_of_le_of_ne farthest.time_mem.1 (Ne.symm htimeNeZero)
  have htimeLt : farthest.time < period :=
    lt_of_le_of_ne farthest.time_mem.2 htimeNePeriod
  have hlocalMaxDistance :
      IsLocalMax
        (fun current =>
          dist (shortening.varied 0) (shortening.varied current))
        farthest.time :=
    farthest.isMax.localize.isLocalMax (Icc_mem_nhds htimePos htimeLt)
  have hlocalMaxDistanceSq :
      IsLocalMax
        (fun current =>
          dist (shortening.varied 0) (shortening.varied current) ^ 2)
        farthest.time := by
    unfold IsLocalMax IsMaxFilter at hlocalMaxDistance ⊢
    filter_upwards [hlocalMaxDistance] with current hcurrent
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).2 hcurrent
  have hnormDistanceSq :
      (fun current =>
        dist (shortening.varied 0) (shortening.varied current) ^ 2) =ᶠ[
          𝓝 farthest.time]
        (fun current => ‖lift current‖ ^ 2) := by
    filter_upwards [hnormDistance] with current hcurrent
    rw [hcurrent]
  have hlocalMaxNormSq :
      IsLocalMax (fun current => ‖lift current‖ ^ 2) farthest.time :=
    hlocalMaxDistanceSq.congr hnormDistanceSq
  have hgauss :=
    LongHomotopy.hasDerivAt_norm_sq_of_expMap_lift
      (I := I) (M := M) cov htor hmet
      (shortening.varied 0) lift (deriv lift farthest.time) farthest.time
      (hliftSmooth.differentiableAt (by norm_num)).hasDerivAt
  have hderivativeZero :=
    hlocalMaxNormSq.hasDerivAt_eq_zero hgauss
  have hpairingZero :
      inner ℝ
          (expMapTangentMap
            (I := I) (M := M)
            (shortening.varied 0) (lift farthest.time)
            (deriv lift farthest.time))
          (curveVelocity (I := I)
            (geodesic (I := I) (M := M)
              (shortening.varied 0) (lift farthest.time)) 1) =
        0 := by
    linarith
  have hvariationVelocity :=
    LongHomotopy.curveVelocity_expMap_lift
      (I := I) (M := M)
      (shortening.varied 0) lift farthest.time hliftSmooth
  have hcurveVelocity :=
    LongHomotopy.curveVelocity_heq_of_eventuallyEq
      (I := I) (M := M)
      (fun current =>
        expMap (I := I) (M := M)
          (shortening.varied 0) (lift current))
      shortening.varied farthest.time hexp
  have hradiusVelocity :=
    reverse.terminal_velocity_eq_neg
  rw [hliftTime] at hpairingZero hvariationVelocity
  let tangentTransport :
      {p q : M} → p = q → TangentSpace I p → TangentSpace I q :=
    fun {_ _} hpq vector => hpq ▸ vector
  have transport_trans (p q r : M) (hpq : p = q) (hqr : q = r)
      (vector : TangentSpace I p) :
      tangentTransport (hpq.trans hqr) vector =
        tangentTransport hqr (tangentTransport hpq vector) := by
    cases hpq
    cases hqr
    rfl
  have transport_neg (p q : M) (hpq : p = q)
      (vector : TangentSpace I p) :
      tangentTransport hpq (-vector) =
        -(tangentTransport hpq vector) := by
    cases hpq
    rfl
  have transport_inner (p q : M) (hpq : p = q)
      (first second : TangentSpace I p) :
      Inner.inner ℝ (tangentTransport hpq first)
          (tangentTransport hpq second) =
        Inner.inner ℝ first second := by
    cases hpq
    rfl
  let endpoint :=
    expMap (I := I) (M := M)
      (shortening.varied 0) reverse.backward
  let radialVelocity : TangentSpace I endpoint :=
    expMapTangentMap
      (I := I) (M := M)
      (shortening.varied 0) reverse.backward
      (deriv lift farthest.time)
  let terminalVelocity : TangentSpace I endpoint :=
    curveVelocity (I := I)
      (geodesic (I := I) (M := M)
        (shortening.varied 0) reverse.backward) 1
  change endpoint = shortening.varied farthest.time at hreverseEndpoint
  have hradialHeq :
      radialVelocity ≍
        curveVelocity (I := I) shortening.varied farthest.time := by
    exact (heq_of_eq hvariationVelocity.symm).trans hcurveVelocity
  have hradialTransport :
      tangentTransport hreverseEndpoint radialVelocity =
        curveVelocity (I := I) shortening.varied farthest.time :=
    eq_of_heq ((eqRec_heq hreverseEndpoint radialVelocity).trans hradialHeq)
  have hendpointProof :
      hreverseEndpoint =
        reverse.backward_endpoint.trans farthest.connector.base :=
    Subsingleton.elim _ _
  have hradiusVelocity' :
      tangentTransport reverse.backward_endpoint terminalVelocity =
        -farthest.connector.tangentState.2 := by
    simpa only [tangentTransport, terminalVelocity, endpoint] using
      hradiusVelocity
  have hterminalTransport :
      tangentTransport hreverseEndpoint terminalVelocity =
        -(tangentTransport farthest.connector.base
          farthest.connector.tangentState.2) := by
    rw [hendpointProof]
    calc
      tangentTransport
          (reverse.backward_endpoint.trans farthest.connector.base)
          terminalVelocity =
          tangentTransport farthest.connector.base
            (tangentTransport reverse.backward_endpoint terminalVelocity) :=
        transport_trans _ _ _ reverse.backward_endpoint
          farthest.connector.base terminalVelocity
      _ = tangentTransport farthest.connector.base
          (-farthest.connector.tangentState.2) := by
        rw [hradiusVelocity']
      _ = -(tangentTransport farthest.connector.base
          farthest.connector.tangentState.2) :=
        transport_neg _ _ farthest.connector.base
          farthest.connector.tangentState.2
  have htransportedPairing :
      inner ℝ
          (curveVelocity (I := I) shortening.varied farthest.time)
          (-(tangentTransport farthest.connector.base
            farthest.connector.tangentState.2)) =
        0 := by
    rw [← hradialTransport, ← hterminalTransport]
    rw [transport_inner]
    exact hpairingZero
  rw [real_inner_comm] at htransportedPairing
  simpa only [inner_neg_left, neg_eq_zero] using htransportedPairing

theorem PeriodicStrictShorteningSequenceData.shortening_varied
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (index : ℕ) :
    (data.shortening hperiod hstate hstatePeriodic index).varied =
      fun time =>
        fieldGeodesicVariation
          (I := I) (M := M) curve field (data.parameter index) time := by
  rfl

noncomputable def PeriodicStrictShorteningSequenceData.farthestData
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M))
    (index : ℕ) :
    PeriodicStrictShorteningFarthestData
      (I := I) (M := M)
      (data.shortening hperiod hstate hstatePeriodic index) := by
  let shortening := data.shortening hperiod hstate hstatePeriodic index
  have hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 shortening.varied := by
    rw [PeriodicStrictShorteningSequenceData.shortening_varied
      data hperiod hstate hstatePeriodic index]
    exact fieldGeodesicVariation_contMDiff_two
      (I := I) (M := M) curve field hstate (data.parameter index)
  exact Classical.choice
    (shortening.nonempty_farthestData hperiod hvariedSmooth hhalf)

theorem PeriodicStrictShorteningSequenceData.exists_farthestConnector_clusterPoint
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)) :
    ∃ limitTime : ℝ, ∃ limitState : TangentBundle I M,
      limitTime ∈ Icc (0 : ℝ) period ∧
      limitState ∈ boundedSpeedStates (I := I) (M := M) (period / 2) ∧
      MapClusterPt (limitTime, limitState) atTop
        (fun index =>
          let farthest :=
            data.farthestData hperiod hstate hstatePeriodic hhalf index
          (farthest.time, farthest.connector.tangentState)) := by
  let farthest : (index : ℕ) →
      PeriodicStrictShorteningFarthestData
        (I := I) (M := M)
        (data.shortening hperiod hstate hstatePeriodic index) :=
    fun index =>
      data.farthestData hperiod hstate hstatePeriodic hhalf index
  let points : ℕ → ℝ × TangentBundle I M := fun index =>
    ((farthest index).time, (farthest index).connector.tangentState)
  have hpointMem : ∀ index,
      points index ∈
        Icc (0 : ℝ) period ×ˢ
          boundedSpeedStates (I := I) (M := M) (period / 2) := by
    intro index
    constructor
    · exact (farthest index).time_mem
    · change ‖(farthest index).connector.tangentState.2‖ ≤ period / 2
      rw [(farthest index).connector.norm]
      exact (farthest index).distance_lt.le
  have hcompact :
      IsCompact
        (Icc (0 : ℝ) period ×ˢ
          boundedSpeedStates (I := I) (M := M) (period / 2)) :=
    isCompact_Icc.prod
      (boundedSpeedStates_isCompact (I := I) (M := M) (period / 2))
  have hpoints :
      Tendsto points atTop
        (𝓟 (Icc (0 : ℝ) period ×ˢ
          boundedSpeedStates (I := I) (M := M) (period / 2))) :=
    tendsto_principal.2 (Eventually.of_forall hpointMem)
  obtain ⟨limit, hlimit, hcluster⟩ :=
    hcompact.exists_mapClusterPt hpoints
  refine ⟨limit.1, limit.2, hlimit.1, hlimit.2, ?_⟩
  simpa only [points, farthest] using hcluster

theorem PeriodicStrictShorteningSequenceData.exists_farthestConnector_ultrafilter
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)) :
    ∃ limitTime : ℝ, ∃ limitState : TangentBundle I M,
      ∃ limitFilter : Ultrafilter ℕ,
      limitTime ∈ Icc (0 : ℝ) period ∧
      limitState ∈ boundedSpeedStates (I := I) (M := M) (period / 2) ∧
      (limitFilter : Filter ℕ) ≤ atTop ∧
      Tendsto data.parameter limitFilter (𝓝 0) ∧
      Tendsto
        (fun index =>
          let farthest :=
            data.farthestData hperiod hstate hstatePeriodic hhalf index
          (farthest.time, farthest.connector.tangentState))
        limitFilter (𝓝 (limitTime, limitState)) := by
  obtain ⟨limitTime, limitState, hlimitTime, hlimitState, hcluster⟩ :=
    data.exists_farthestConnector_clusterPoint
      hperiod hstate hstatePeriodic hhalf
  obtain ⟨limitFilter, hfilterAtTop, hpoints⟩ :=
    mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨limitTime, limitState, limitFilter,
    hlimitTime, hlimitState, hfilterAtTop, ?_, hpoints⟩
  exact data.parameter_tendsto.mono_left hfilterAtTop

structure PeriodicStrictShorteningConnectorLimitData
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period : ℝ)
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)) where
  time : ℝ
  state : TangentBundle I M
  limitFilter : Ultrafilter ℕ
  time_mem : time ∈ Icc (0 : ℝ) period
  state_mem :
    state ∈ boundedSpeedStates (I := I) (M := M) (period / 2)
  filter_le : (limitFilter : Filter ℕ) ≤ atTop
  parameter_tendsto :
    Tendsto data.parameter limitFilter (𝓝 0)
  points_tendsto :
    Tendsto
      (fun index =>
        let farthest :=
          data.farthestData
            hperiod hstate hstatePeriodic hhalf index
        (farthest.time, farthest.connector.tangentState))
      limitFilter (𝓝 (time, state))
  base : state.1 = curve time
  endpoint :
    expMap (I := I) (M := M) state.1 state.2 = curve 0
  norm : ‖state.2‖ = dist (curve 0) (curve time)
  minimizing :
    IsMinimizingExpMapVector (I := I) (M := M) state.1 state.2

theorem
    PeriodicStrictShorteningSequenceData.nonempty_farthestConnectorLimitData
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    (data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period)
    (hperiod : 0 < period)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M))
    (hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)) :
    Nonempty
      (PeriodicStrictShorteningConnectorLimitData
        (I := I) (M := M) curve field period data
        hperiod hstate hstatePeriodic hhalf) := by
  let farthest : (index : ℕ) →
      PeriodicStrictShorteningFarthestData
        (I := I) (M := M)
        (data.shortening hperiod hstate hstatePeriodic index) :=
    fun index =>
      data.farthestData hperiod hstate hstatePeriodic hhalf index
  let points : ℕ → ℝ × TangentBundle I M := fun index =>
    ((farthest index).time, (farthest index).connector.tangentState)
  obtain ⟨limitTime, limitState, limitFilter,
      hlimitTime, hlimitState, hfilterAtTop, hparameter, hpoints⟩ :=
    data.exists_farthestConnector_ultrafilter
      hperiod hstate hstatePeriodic hhalf
  have hpoints' :
      Tendsto points limitFilter (𝓝 (limitTime, limitState)) := by
    simpa only [points, farthest] using hpoints
  have htime :
      Tendsto (fun index => (farthest index).time)
        limitFilter (𝓝 limitTime) := by
    have hpointsProduct := hpoints'
    rw [nhds_prod_eq] at hpointsProduct
    simpa only [points] using hpointsProduct.fst
  have hstateLimit :
      Tendsto (fun index => (farthest index).connector.tangentState)
        limitFilter (𝓝 limitState) := by
    have hpointsProduct := hpoints'
    rw [nhds_prod_eq] at hpointsProduct
    simpa only [points] using hpointsProduct.snd
  have hshorteningVaried (index : ℕ) (time : ℝ) :
      (data.shortening hperiod hstate hstatePeriodic index).varied time =
        fieldGeodesicVariation
          (I := I) (M := M) curve field (data.parameter index) time :=
    congrArg (fun varied : ℝ → M => varied time)
      (PeriodicStrictShorteningSequenceData.shortening_varied
        data hperiod hstate hstatePeriodic index)
  have hvariationTime :
      Tendsto
        (fun index =>
          fieldGeodesicVariation
            (I := I) (M := M) curve field
            (data.parameter index) (farthest index).time)
        limitFilter (𝓝 (curve limitTime)) := by
    have hinput :
        Tendsto
          (fun index => (data.parameter index, (farthest index).time))
          limitFilter (𝓝 (0, limitTime)) := by
      rw [nhds_prod_eq]
      exact hparameter.prodMk htime
    have hvariation :=
      (fieldGeodesicVariation_joint_contMDiff_two
        (I := I) (M := M) curve field hstate).continuous
    simpa only [Function.comp_def, fieldGeodesicVariation_zero] using
      (hvariation.tendsto (0, limitTime)).comp hinput
  have hvariationZero :
      Tendsto
        (fun index =>
          fieldGeodesicVariation
            (I := I) (M := M) curve field (data.parameter index) 0)
        limitFilter (𝓝 (curve 0)) := by
    have hinput :
        Tendsto (fun index => (data.parameter index, (0 : ℝ)))
          limitFilter (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact hparameter.prodMk tendsto_const_nhds
    have hvariation :=
      (fieldGeodesicVariation_joint_contMDiff_two
        (I := I) (M := M) curve field hstate).continuous
    simpa only [Function.comp_def, fieldGeodesicVariation_zero] using
      (hvariation.tendsto (0, 0)).comp hinput
  have hbaseLimit :
      Tendsto
        (fun index => (farthest index).connector.tangentState.1)
        limitFilter (𝓝 limitState.1) := by
    exact
      ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto limitState).comp
        hstateLimit
  have hbaseVariation :
      Tendsto
        (fun index => (farthest index).connector.tangentState.1)
        limitFilter (𝓝 (curve limitTime)) := by
    refine hvariationTime.congr' (Eventually.of_forall fun index => ?_)
    calc
        fieldGeodesicVariation
            (I := I) (M := M) curve field
            (data.parameter index) (farthest index).time =
            (data.shortening hperiod hstate hstatePeriodic index).varied
              (farthest index).time :=
          (hshorteningVaried index (farthest index).time).symm
        _ = (farthest index).connector.tangentState.1 :=
          (farthest index).connector.base.symm
  letI : NeBot (limitFilter : Filter ℕ) := limitFilter.neBot
  have hbase : limitState.1 = curve limitTime :=
    tendsto_nhds_unique hbaseLimit hbaseVariation
  have hendpointLimit :
      Tendsto
        (fun index =>
          expMap (I := I) (M := M)
            (farthest index).connector.tangentState.1
            (farthest index).connector.tangentState.2)
        limitFilter
        (𝓝 (expMap (I := I) (M := M) limitState.1 limitState.2)) := by
    have hcontinuous :
        Continuous (fun state : TangentBundle I M =>
          expMap (I := I) (M := M) state.1 state.2) :=
      continuous_snd.comp
        (expMapEndpointPair_continuous (I := I) (M := M))
    exact (hcontinuous.tendsto limitState).comp hstateLimit
  have hendpointVariation :
      Tendsto
        (fun index =>
          expMap (I := I) (M := M)
            (farthest index).connector.tangentState.1
            (farthest index).connector.tangentState.2)
        limitFilter (𝓝 (curve 0)) := by
    refine hvariationZero.congr' (Eventually.of_forall fun index => ?_)
    calc
        fieldGeodesicVariation
            (I := I) (M := M) curve field (data.parameter index) 0 =
            (data.shortening hperiod hstate hstatePeriodic index).varied 0 :=
          (hshorteningVaried index 0).symm
        _ =
            expMap (I := I) (M := M)
              (farthest index).connector.tangentState.1
              (farthest index).connector.tangentState.2 :=
          (farthest index).connector.endpoint.symm
  have hendpoint :
      expMap (I := I) (M := M) limitState.1 limitState.2 = curve 0 :=
    tendsto_nhds_unique hendpointLimit hendpointVariation
  have hnormLimit :
      Tendsto
        (fun index => ‖(farthest index).connector.tangentState.2‖)
        limitFilter (𝓝 ‖limitState.2‖) :=
    ((tangentNorm_continuous (I := I) (M := M)).tendsto limitState).comp
      hstateLimit
  have hdistanceLimit :
      Tendsto
        (fun index =>
          dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field (data.parameter index) 0)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field
              (data.parameter index) (farthest index).time))
        limitFilter (𝓝 (dist (curve 0) (curve limitTime))) :=
    hvariationZero.dist hvariationTime
  have hnormDistance :
      Tendsto
        (fun index => ‖(farthest index).connector.tangentState.2‖)
        limitFilter (𝓝 (dist (curve 0) (curve limitTime))) := by
    refine hdistanceLimit.congr' (Eventually.of_forall fun index => ?_)
    calc
        dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field (data.parameter index) 0)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field
              (data.parameter index) (farthest index).time) =
            dist
              ((data.shortening hperiod hstate hstatePeriodic index).varied 0)
              ((data.shortening hperiod hstate hstatePeriodic index).varied
                (farthest index).time) := by
          rw [hshorteningVaried index 0,
            hshorteningVaried index (farthest index).time]
        _ = ‖(farthest index).connector.tangentState.2‖ :=
          (farthest index).connector.norm.symm
  have hnorm : ‖limitState.2‖ = dist (curve 0) (curve limitTime) :=
    tendsto_nhds_unique hnormLimit hnormDistance
  have hminimizing :
      IsMinimizingExpMapVector
        (I := I) (M := M) limitState.1 limitState.2 := by
    unfold IsMinimizingExpMapVector
    rw [hnorm, hendpoint, hbase]
    exact dist_comm _ _
  exact ⟨{
    time := limitTime
    state := limitState
    limitFilter := limitFilter
    time_mem := hlimitTime
    state_mem := hlimitState
    filter_le := hfilterAtTop
    parameter_tendsto := hparameter
    points_tendsto := by
      simpa only [farthest] using hpoints
    base := hbase
    endpoint := hendpoint
    norm := hnorm
    minimizing := hminimizing }⟩

theorem PeriodicStrictShorteningConnectorLimitData.isMaxOn_distance
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period data
      hperiod hstate hstatePeriodic hhalf) :
    IsMaxOn (fun current => dist (curve 0) (curve current))
      (Icc (0 : ℝ) period) limit.time := by
  let farthest : (index : ℕ) →
      PeriodicStrictShorteningFarthestData
        (I := I) (M := M)
        (data.shortening hperiod hstate hstatePeriodic index) :=
    fun index =>
      data.farthestData hperiod hstate hstatePeriodic hhalf index
  have hpoints :
      Tendsto
        (fun index => ((farthest index).time,
          (farthest index).connector.tangentState))
        limit.limitFilter (𝓝 (limit.time, limit.state)) := by
    simpa only [farthest] using limit.points_tendsto
  have htime :
      Tendsto (fun index => (farthest index).time)
        limit.limitFilter (𝓝 limit.time) := by
    rw [nhds_prod_eq] at hpoints
    exact hpoints.fst
  intro current hcurrent
  have hleft :
      Tendsto
        (fun index =>
          dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field (data.parameter index) 0)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field
              (data.parameter index) current))
        limit.limitFilter (𝓝 (dist (curve 0) (curve current))) := by
    have hzeroInput :
        Tendsto (fun index => (data.parameter index, (0 : ℝ)))
          limit.limitFilter (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact limit.parameter_tendsto.prodMk tendsto_const_nhds
    have hinput :
        Tendsto (fun index => (data.parameter index, current))
          limit.limitFilter (𝓝 (0, current)) := by
      rw [nhds_prod_eq]
      exact limit.parameter_tendsto.prodMk tendsto_const_nhds
    have hvariation :=
      (fieldGeodesicVariation_joint_contMDiff_two
        (I := I) (M := M) curve field hstate).continuous
    simpa only [Function.comp_def, fieldGeodesicVariation_zero] using
      ((hvariation.tendsto (0, 0)).comp
          hzeroInput).dist
        ((hvariation.tendsto (0, current)).comp hinput)
  have hright :
      Tendsto
        (fun index =>
          dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field (data.parameter index) 0)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field
              (data.parameter index) (farthest index).time))
        limit.limitFilter
        (𝓝 (dist (curve 0) (curve limit.time))) := by
    have hzeroInput :
        Tendsto (fun index => (data.parameter index, (0 : ℝ)))
          limit.limitFilter (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact limit.parameter_tendsto.prodMk tendsto_const_nhds
    have htimeInput :
        Tendsto
          (fun index => (data.parameter index, (farthest index).time))
          limit.limitFilter (𝓝 (0, limit.time)) := by
      rw [nhds_prod_eq]
      exact limit.parameter_tendsto.prodMk htime
    have hvariation :=
      (fieldGeodesicVariation_joint_contMDiff_two
        (I := I) (M := M) curve field hstate).continuous
    simpa only [Function.comp_def, fieldGeodesicVariation_zero] using
      ((hvariation.tendsto (0, 0)).comp hzeroInput).dist
        ((hvariation.tendsto (0, limit.time)).comp htimeInput)
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall fun index => by
      have hshorteningVaried :=
        PeriodicStrictShorteningSequenceData.shortening_varied
          data hperiod hstate hstatePeriodic index
      calc
        dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field (data.parameter index) 0)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field
              (data.parameter index) current) =
            dist
              ((data.shortening hperiod hstate hstatePeriodic index).varied 0)
              ((data.shortening hperiod hstate hstatePeriodic index).varied
                current) := by rw [hshorteningVaried]
        _ ≤
            dist
              ((data.shortening hperiod hstate hstatePeriodic index).varied 0)
              ((data.shortening hperiod hstate hstatePeriodic index).varied
                (farthest index).time) :=
          (farthest index).isMax hcurrent
        _ =
            dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field (data.parameter index) 0)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field
                (data.parameter index) (farthest index).time) := by
          rw [hshorteningVaried])

theorem PeriodicStrictShorteningConnectorLimitData.time_eq_half_of_arc_bounds
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period data
      hperiod hstate hstatePeriodic hhalf)
    (hmidpoint :
      dist (curve 0) (curve (period / 2)) = period / 2)
    (hfirst :
      dist (curve 0) (curve limit.time) ≤ limit.time)
    (hsecond :
      dist (curve 0) (curve limit.time) ≤ period - limit.time) :
    limit.time = period / 2 := by
  have hhalfMem : period / 2 ∈ Icc (0 : ℝ) period := by
    constructor <;> linarith
  have hmax :=
    limit.isMaxOn_distance (I := I) (M := M) hhalfMem
  change
    dist (curve 0) (curve (period / 2)) ≤
      dist (curve 0) (curve limit.time) at hmax
  rw [hmidpoint] at hmax
  linarith

theorem PeriodicStrictShorteningConnectorLimitData.norm_eq_half_of_arc_bounds
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period data
      hperiod hstate hstatePeriodic hhalf)
    (hmidpoint :
      dist (curve 0) (curve (period / 2)) = period / 2)
    (hfirst :
      dist (curve 0) (curve limit.time) ≤ limit.time)
    (hsecond :
      dist (curve 0) (curve limit.time) ≤ period - limit.time) :
    ‖limit.state.2‖ = period / 2 := by
  rw [limit.norm,
    limit.time_eq_half_of_arc_bounds (I := I) (M := M)
      hmidpoint hfirst hsecond,
    hmidpoint]

theorem PeriodicStrictShorteningConnectorLimitData.time_norm_eq_cutTime
    {state : TangentBundle I M}
    (hunit : state ∈ unitTangentStateSet (I := I) (M := M))
    (loop : MinimalCutPeriodicLoopData (I := I) (M := M) state)
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period data
      hperiod hstate hstatePeriodic hhalf)
    (hcurve :
      curve = geodesic (I := I) (M := M) state.1 state.2)
    (hperiodEq :
      period = 2 * cutTimeState (I := I) (M := M) state) :
    limit.time = cutTimeState (I := I) (M := M) state ∧
      ‖limit.state.2‖ = cutTimeState (I := I) (M := M) state := by
  subst curve
  subst period
  let radius := cutTimeState (I := I) (M := M) state
  let curve := geodesic (I := I) (M := M) state.1 state.2
  have hhalfPeriod : (2 * radius) / 2 = radius := by ring
  have hminimizes :=
    radialMinimizesTo_cutTime
      (I := I) (M := M) state.1 state.2 hunit
  have hmidpoint :
      dist (curve 0) (curve ((2 * radius) / 2)) =
        (2 * radius) / 2 := by
    calc
      dist (curve 0) (curve ((2 * radius) / 2)) =
          dist state.1 (curve radius) := by
        rw [hhalfPeriod]
        simp only [curve, geodesic_initial]
      _ = radius :=
        hminimizes.2 radius ⟨loop.radius_pos.le, le_rfl⟩
      _ = (2 * radius) / 2 := hhalfPeriod.symm
  have hfirst :
      dist (curve 0) (curve limit.time) ≤ limit.time := by
    have hbound :=
      dist_geodesic_le_time
        (I := I) (M := M) state.1 state.2 hunit limit.time_mem.1
    simpa only [curve, geodesic_initial] using hbound
  have hcurvePeriod : curve (2 * radius) = curve 0 := by
    change
      (globalGeodesicOrbit (I := I) (M := M) state (2 * radius)).1 =
        (globalGeodesicOrbit (I := I) (M := M) state 0).1
    rw [loop.unitState_periodic (I := I) (M := M),
      globalGeodesicOrbit_initial]
  have hsecond :
      dist (curve 0) (curve limit.time) ≤
        2 * radius - limit.time := by
    have hbound :=
      dist_geodesic_le_time_sub
        (I := I) (M := M) state.1 state.2 hunit limit.time_mem.2
    calc
      dist (curve 0) (curve limit.time) =
          dist (curve limit.time) (curve (2 * radius)) := by
        rw [hcurvePeriod, dist_comm]
      _ ≤ 2 * radius - limit.time := hbound
  have htime :=
    limit.time_eq_half_of_arc_bounds
      (I := I) (M := M) hmidpoint hfirst hsecond
  have hnorm :=
    limit.norm_eq_half_of_arc_bounds
      (I := I) (M := M) hmidpoint hfirst hsecond
  constructor
  · exact htime.trans hhalfPeriod
  · exact hnorm.trans hhalfPeriod

structure ReversedLimitConnectorData
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {sequence : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period sequence
        hperiod hstate hstatePeriodic hhalf)
    (state : TangentBundle I M) where
  third : TangentSpace I state.1
  norm :
    ‖third‖ = cutTimeState (I := I) (M := M) state
  endpoint :
    expMap (I := I) (M := M) state.1 third = curve limit.time
  terminal_velocity :
    endpoint ▸
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) state.1 third) 1 =
      -(limit.base ▸ limit.state.2)

theorem
    PeriodicStrictShorteningConnectorLimitData.nonempty_reversedLimitConnectorData
    {state : TangentBundle I M}
    (hunit : state ∈ unitTangentStateSet (I := I) (M := M))
    (loop : MinimalCutPeriodicLoopData (I := I) (M := M) state)
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {sequence : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period sequence
        hperiod hstate hstatePeriodic hhalf)
    (hcurve :
      curve = geodesic (I := I) (M := M) state.1 state.2)
    (hperiodEq :
      period = 2 * cutTimeState (I := I) (M := M) state) :
    Nonempty
      (ReversedLimitConnectorData
        (I := I) (M := M) limit state) := by
  have hcurveZero : curve 0 = state.1 := by
    rw [hcurve, geodesic_initial]
  obtain ⟨reverse⟩ :=
    exists_reversedExpMapVectorData
      (I := I) (M := M) limit.state.1 (curve 0) limit.state.2
        limit.endpoint
  let third : TangentSpace I state.1 := hcurveZero ▸ reverse.backward
  have hthirdHeq : third ≍ reverse.backward := by
    dsimp only [third]
    exact eqRec_heq hcurveZero reverse.backward
  have hinitialState :
      (⟨state.1, third⟩ : TangentBundle I M) =
        (⟨curve 0, reverse.backward⟩ : TangentBundle I M) :=
    Bundle.TotalSpace.ext hcurveZero.symm hthirdHeq
  have hnorm :
      ‖third‖ = cutTimeState (I := I) (M := M) state := by
    calc
      ‖third‖ = ‖reverse.backward‖ := by
        exact congrArg (fun z : TangentBundle I M => ‖z.2‖) hinitialState
      _ = ‖limit.state.2‖ := reverse.backward_norm
      _ = cutTimeState (I := I) (M := M) state :=
        (limit.time_norm_eq_cutTime
          (I := I) (M := M) hunit loop hcurve hperiodEq).2
  have hendpoint :
      expMap (I := I) (M := M) state.1 third = curve limit.time := by
    have hpairs :=
      congrArg (expMapEndpointPair (I := I) (M := M)) hinitialState
    calc
      expMap (I := I) (M := M) state.1 third =
          expMap (I := I) (M := M) (curve 0) reverse.backward := by
        exact congrArg Prod.snd hpairs
      _ = limit.state.1 := reverse.backward_endpoint
      _ = curve limit.time := limit.base
  have hterminal :
      hendpoint ▸
          curveVelocity (I := I)
            (geodesic (I := I) (M := M) state.1 third) 1 =
        -(limit.base ▸ limit.state.2) := by
    let thirdInitial : TangentBundle I M := ⟨state.1, third⟩
    let reverseInitial : TangentBundle I M := ⟨curve 0, reverse.backward⟩
    let thirdTerminal : TangentBundle I M :=
      globalGeodesicOrbit (I := I) (M := M) thirdInitial 1
    let reverseTerminal : TangentBundle I M :=
      globalGeodesicOrbit (I := I) (M := M) reverseInitial 1
    have horbit : thirdTerminal = reverseTerminal := by
      exact congrArg
        (fun initial =>
          globalGeodesicOrbit (I := I) (M := M) initial 1)
        hinitialState
    have htotal :
        thirdTerminal =
          Submission.GeodesicFlow.fiberScale I (-1)
            (⟨limit.state.1, limit.state.2⟩ : TangentBundle I M) :=
      horbit.trans reverse.terminal_state
    have hthirdVelocity :
        thirdTerminal.2 =
          curveVelocity (I := I)
            (geodesic (I := I) (M := M) state.1 third) 1 := by
      exact globalGeodesicOrbit_snd_eq_curveVelocity
        (I := I) (M := M) thirdInitial 1
    have hthirdBase : thirdTerminal.1 = curve limit.time := by
      change expMap (I := I) (M := M) state.1 third = curve limit.time
      exact hendpoint
    have hleftState :
        thirdTerminal =
          (⟨curve limit.time,
            hendpoint ▸
              curveVelocity (I := I)
                (geodesic (I := I) (M := M) state.1 third) 1⟩ :
            TangentBundle I M) := by
      apply Bundle.TotalSpace.ext hthirdBase
      exact (heq_of_eq hthirdVelocity).trans
        (eqRec_heq hendpoint
          (curveVelocity (I := I)
            (geodesic (I := I) (M := M) state.1 third) 1)).symm
    have hrightState :
        Submission.GeodesicFlow.fiberScale I (-1)
            (⟨limit.state.1, limit.state.2⟩ : TangentBundle I M) =
          (⟨curve limit.time, -(limit.base ▸ limit.state.2)⟩ :
            TangentBundle I M) := by
      apply Bundle.TotalSpace.ext limit.base
      have hraw :
          (Submission.GeodesicFlow.fiberScale I (-1)
              (⟨limit.state.1, limit.state.2⟩ :
                TangentBundle I M)).2 ≍
            -limit.state.2 := by
        change (-1 : ℝ) • limit.state.2 ≍ -limit.state.2
        simpa only [neg_one_smul] using
          (HEq.rfl : (-limit.state.2) ≍ (-limit.state.2))
      have transport_neg :
          ∀ {firstPoint lastPoint : M}
            (hpoint : firstPoint = lastPoint)
            (vector : TangentSpace I firstPoint),
            hpoint ▸ (-vector) = -(hpoint ▸ vector) := by
        intro firstPoint lastPoint hpoint vector
        subst lastPoint
        rfl
      have hnegTransport :
          limit.base ▸ (-limit.state.2) =
            -(limit.base ▸ limit.state.2) := by
        exact transport_neg limit.base limit.state.2
      exact hraw.trans
        ((eqRec_heq limit.base (-limit.state.2)).symm.trans
          (heq_of_eq hnegTransport))
    have hdesired := hleftState.symm.trans (htotal.trans hrightState)
    exact eq_of_heq (Bundle.TotalSpace.mk.inj hdesired).2
  exact ⟨{
    third := third
    norm := hnorm
    endpoint := hendpoint
    terminal_velocity := hterminal }⟩

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem fieldGeodesicVariationEnergy_zero_geodesic
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M) p velocity))
    (last : ℝ)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨geodesic (I := I) (M := M) p velocity current,
          field current⟩ : TangentBundle I M))) :
    fieldGeodesicVariationEnergy
        (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity)
        field 0 last 0 =
      last * ((2 : ℝ)⁻¹ * ‖velocity‖ ^ 2) := by
  unfold fieldGeodesicVariationEnergy
  calc
    (∫ time in (0 : ℝ)..last,
        fieldGeodesicVariationEnergyDensity
          (I := I) (M := M)
          (geodesic (I := I) (M := M) p velocity)
          field 0 time) =
        ∫ _time in (0 : ℝ)..last,
          (2 : ℝ)⁻¹ * ‖velocity‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro time _
      rw [fieldGeodesicVariationEnergyDensity_zero_eq
        (I := I) (M := M) cov htor hmet
          (geodesic (I := I) (M := M) p velocity)
          field time hstate.contMDiffAt]
      rw [real_inner_self_eq_norm_sq]
      rw [geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) p velocity time]
    _ = last * ((2 : ℝ)⁻¹ * ‖velocity‖ ^ 2) := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]

theorem periodicUnitNormal_nonempty_periodicStrictShorteningSequenceData_of_same
    {state : TangentBundle I M}
    {loop : MinimalCutPeriodicLoopData (I := I) (M := M) state}
    (data : PeriodicUnitNormalData (I := I) (M := M) state loop)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      1 ≤ sectionalCurvature (I := I) cov htor frame)
    (hsame :
      data.curve_periodic ▸ data.parallel
          (2 * cutTimeState (I := I) (M := M) state) =
        data.parallel 0) :
    Nonempty (PeriodicStrictShorteningSequenceData
      (I := I) (M := M)
      (geodesic (I := I) (M := M) state.1 state.2)
      data.parallel
      (2 * cutTimeState (I := I) (M := M) state)) := by
  let curve := geodesic (I := I) (M := M) state.1 state.2
  let period := 2 * cutTimeState (I := I) (M := M) state
  have hperiod : 0 < period := mul_pos (by norm_num) loop.radius_pos
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) state.1 state.2
  have hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve :=
    geodesic_contMDiff_two (I := I) (M := M) state.1 state.2
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) state.1 state.2
  have hfieldState : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun time =>
        (⟨curve time, data.parallel time⟩ : TangentBundle I M)) :=
    parallelFieldTangentState_contMDiff_two
      (I := I) (M := M) curve data.parallel
        hcurveSmooth hcurve hposition data.isParallel
  have hvelocityParallel :
      IsParallelAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong
      (I := I) (M := M) state.1 state.2
  have hstatePeriod :=
    loop.unitState_periodic (I := I) (M := M)
  have horbitPeriod :
      globalGeodesicOrbit (I := I) (M := M) state period =
        globalGeodesicOrbit (I := I) (M := M) state 0 := by
    rw [hstatePeriod, globalGeodesicOrbit_initial]
  have hcurvePeriodic : curve period = curve 0 :=
    congrArg Bundle.TotalSpace.proj horbitPeriod
  have hboundary :
      inner ℝ (data.parallel period)
          (curveVelocity (I := I) curve period) =
        inner ℝ (data.parallel 0)
          (curveVelocity (I := I) curve 0) := by
    calc
      inner ℝ (data.parallel period)
          (curveVelocity (I := I) curve period) = 0 := data.normal period
      _ = inner ℝ (data.parallel 0)
          (curveVelocity (I := I) curve 0) := (data.normal 0).symm
  have hfirst :
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M) curve data.parallel 0 period)
        0 0 := by
    apply fieldGeodesicVariationEnergy_hasDerivAt_zero_of_boundaryPairing_eq
      (I := I) (M := M) cov htor hmet curve data.parallel hperiod.le
        hcurve
    · intro time _
      exact (hposition time).differentiableAt (by norm_num)
    · intro time _
      exact (data.isParallel time (Set.mem_univ time)).2.1
    · intro time _
      exact (hvelocityParallel time (Set.mem_univ time)).2.1
    · intro time _
      exact (hvelocityParallel time (Set.mem_univ time)).2.2
    · exact hboundary
    · exact hfieldState
  have hsecond :=
    fieldGeodesicVariationEnergy_hasSecondDerivAt_of_contMDiff
      (I := I) (M := M) cov htor hmet
        curve data.parallel 0 period hfieldState
  have hnegative :=
    data.indexForm_neg
      (I := I) (M := M) hstate cov htor hmet hsectional
  have henergyZero :
      fieldGeodesicVariationEnergy
          (I := I) (M := M) curve data.parallel 0 period 0 =
        period / 2 := by
    rw [fieldGeodesicVariationEnergy_zero_geodesic
      (I := I) (M := M) cov htor hmet
        state.1 state.2 data.parallel period hfieldState]
    rw [show ‖state.2‖ = 1 by exact hstate]
    ring
  have htotalPeriodic :
      (⟨curve period, data.parallel period⟩ : TangentBundle I M) =
        (⟨curve 0, data.parallel 0⟩ : TangentBundle I M) := by
    change
      (⟨geodesic (I := I) (M := M) state.1 state.2 period,
          data.parallel period⟩ : TangentBundle I M) =
        ⟨geodesic (I := I) (M := M) state.1 state.2 0,
          data.parallel 0⟩
    have hfieldHEq :
        data.parallel period ≍
          data.curve_periodic ▸ data.parallel period :=
      (eqRec_heq data.curve_periodic (data.parallel period)).symm
    have hsame' :
        data.curve_periodic ▸ data.parallel period = data.parallel 0 :=
      hsame
    exact Bundle.TotalSpace.ext data.curve_periodic
      (hfieldHEq.trans (heq_of_eq hsame'))
  exact nonempty_periodicStrictShorteningSequenceData_of_negative_secondVariation
    curve data.parallel period
      (indexForm (I := I) (M := M) cov htor
        curve 0 period data.parallel data.parallel)
      hfirst hsecond hnegative henergyZero

omit [CompleteSpace E] [Nonempty M] in
theorem fieldGeodesicVariation_distance_le_integral_speed_general
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first < last)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    dist
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter first)
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter last) ≤
      ∫ time in first..last,
        fieldGeodesicVariationSpeed
          (I := I) (M := M) curve field parameter time := by
  let varied : ℝ → M := fun time =>
    fieldGeodesicVariation (I := I) (M := M) curve field parameter time
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  have hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 varied :=
    fieldGeodesicVariation_contMDiff_two
      (I := I) (M := M) curve field hstate parameter
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hspeedDerivative : ∀ time,
      ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ = speed time := by
    intro time
    rw [mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
      (I := I) varied time ((hvariedSmooth.of_le (by norm_num)) time)]
    rfl
  have hpathLength : Manifold.pathELength I varied first last =
      ENNReal.ofReal (∫ time in first..last, speed time) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hspeedIntegrableOn : IntegrableOn speed (Icc first last) :=
      hspeedContinuous.continuousOn.integrableOn_Icc
    calc
      (∫⁻ time in Icc first last,
          ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ₑ) =
          ∫⁻ time in Icc first last, ‖speed time‖ₑ := by
            apply setLIntegral_congr_fun measurableSet_Icc
            intro time _
            change ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ₑ = ‖speed time‖ₑ
            rw [← ofReal_norm, ← ofReal_norm, hspeedDerivative]
            apply congrArg ENNReal.ofReal
            exact (Real.norm_of_nonneg (by
              dsimp only [speed, fieldGeodesicVariationSpeed]
              exact norm_nonneg _)).symm
      _ = ENNReal.ofReal (∫ time in Icc first last, speed time) := by
            rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
              hspeedIntegrableOn]
            apply congrArg ENNReal.ofReal
            exact setIntegral_congr_fun measurableSet_Icc fun time _ =>
              Real.norm_of_nonneg (norm_nonneg _)
      _ = ENNReal.ofReal (∫ time in first..last, speed time) := by
            rw [intervalIntegral.integral_of_le hfirstLast.le,
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hlength := Manifold.riemannianEDist_le_pathELength
    (I := I) (x := varied first) (y := varied last)
    ((hvariedSmooth.of_le (by norm_num)).contMDiffOn) rfl rfl hfirstLast.le
  have hspeedIntegralNonnegative : 0 ≤ ∫ time in first..last, speed time :=
    intervalIntegral.integral_nonneg hfirstLast.le fun time _ => norm_nonneg _
  rw [← IsRiemannianManifold.out, edist_dist, hpathLength] at hlength
  exact (ENNReal.ofReal_le_ofReal_iff hspeedIntegralNonnegative).mp hlength

omit [CompleteSpace E] in
theorem fieldGeodesicVariationEnergy_lower_bound_general
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first < last)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    dist
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter first)
        (fieldGeodesicVariation
          (I := I) (M := M) curve field parameter last) ^ 2 /
          (2 * (last - first)) ≤
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last parameter := by
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hdistanceLength :=
    fieldGeodesicVariation_distance_le_integral_speed_general
      (I := I) (M := M) curve field hfirstLast hstate parameter
  have hspeedSquareLower := continuous_speed_sq_integral_lower_bound
    speed hfirstLast hspeedContinuous hdistanceLength dist_nonneg
  rw [fieldGeodesicVariationEnergy_eq_integral_speed_sq
    (I := I) (M := M)]
  calc
    dist
          (fieldGeodesicVariation
            (I := I) (M := M) curve field parameter first)
          (fieldGeodesicVariation
            (I := I) (M := M) curve field parameter last) ^ 2 /
        (2 * (last - first)) =
        (2 : ℝ)⁻¹ *
          (dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter first)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter last) ^ 2 /
            (last - first)) := by
              field_simp [ne_of_gt (sub_pos.mpr hfirstLast)]
    _ ≤ (2 : ℝ)⁻¹ * ∫ time in first..last, speed time ^ 2 :=
      mul_le_mul_of_nonneg_left hspeedSquareLower (by norm_num)

noncomputable def sampledFieldGeodesicVariationVertices
    (pairCount : ℕ) (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period parameter : ℝ) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  (fun index =>
      fieldGeodesicVariation
        (I := I) (M := M) curve field parameter
          (period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index : ℝ)),
    fun index =>
      fieldGeodesicVariation
        (I := I) (M := M) curve field parameter
          (period *
            (Submission.SphereTheorem.FillingSampling.oddTime
              pairCount index : ℝ)))

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem sampledFieldGeodesicVariationVertices_zero
    (pairCount : ℕ) (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (period : ℝ) :
    sampledFieldGeodesicVariationVertices
        (I := I) pairCount curve field period 0 =
      (fun index =>
          curve
            (period *
              (Submission.SphereTheorem.FillingSampling.evenTime
                pairCount index : ℝ)),
        fun index =>
          curve
            (period *
              (Submission.SphereTheorem.FillingSampling.oddTime
                pairCount index : ℝ))) := by
  apply Prod.ext <;> funext index
  · exact fieldGeodesicVariation_zero
      (I := I) (M := M) curve field _
  · exact fieldGeodesicVariation_zero
      (I := I) (M := M) curve field _

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem fieldGeodesicVariationEnergy_add_adjacent
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter first middle last : ℝ) :
    fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field first middle parameter +
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field middle last parameter =
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last parameter := by
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  rw [fieldGeodesicVariationEnergy_eq_integral_speed_sq
      (I := I) (M := M),
    fieldGeodesicVariationEnergy_eq_integral_speed_sq
      (I := I) (M := M),
    fieldGeodesicVariationEnergy_eq_integral_speed_sq
      (I := I) (M := M)]
  rw [← mul_add]
  congr 1
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hspeedContinuous.pow 2).intervalIntegrable _ _)
    ((hspeedContinuous.pow 2).intervalIntegrable _ _)

omit [CompleteSpace E] in
theorem scaled_distance_sq_le_period_mul_variationEnergy
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (count : ℕ) (hcount : 0 < count)
    {period first last : ℝ} (hperiod : 0 < period)
    (hduration :
      last - first = period / (2 * (count : ℝ)))
    (parameter : ℝ) :
    (count : ℝ) *
        dist
          (fieldGeodesicVariation
            (I := I) (M := M) curve field parameter first)
          (fieldGeodesicVariation
            (I := I) (M := M) curve field parameter last) ^ 2 ≤
      period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field first last parameter := by
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcount
  have hfirstLast : first < last := by
    rw [← sub_pos, hduration]
    positivity
  have hlower :=
    fieldGeodesicVariationEnergy_lower_bound_general
      (I := I) (M := M) curve field hfirstLast hstate parameter
  have hrewrite :
      dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter first)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter last) ^ 2 /
          (2 * (last - first)) =
        (count : ℝ) *
            dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter first)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter last) ^ 2 /
          period := by
    rw [hduration]
    field_simp [ne_of_gt hperiod, ne_of_gt hcountReal]
  rw [hrewrite] at hlower
  calc
    (count : ℝ) *
          dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter first)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter last) ^ 2 =
        period *
          ((count : ℝ) *
              dist
                (fieldGeodesicVariation
                  (I := I) (M := M) curve field parameter first)
                (fieldGeodesicVariation
                  (I := I) (M := M) curve field parameter last) ^ 2 /
            period) := by
              field_simp [ne_of_gt hperiod]
    _ ≤ period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field first last parameter :=
      mul_le_mul_of_nonneg_left hlower hperiod.le

omit [CompleteSpace E] in
theorem sampledVariation_pairEnergy_le
    (pairCount : ℕ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    {period : ℝ} (hperiod : 0 < period)
    (parameter : ℝ) (index : Fin (pairCount + 1)) :
    ((pairCount : ℝ) + 1) *
        (dist
            ((sampledFieldGeodesicVariationVertices
              (I := I) pairCount curve field period parameter).1
                index.castSucc)
            ((sampledFieldGeodesicVariationVertices
              (I := I) pairCount curve field period parameter).2
                index) ^ 2 +
          dist
            ((sampledFieldGeodesicVariationVertices
              (I := I) pairCount curve field period parameter).2
                index)
            ((sampledFieldGeodesicVariationVertices
              (I := I) pairCount curve field period parameter).1
                index.succ) ^ 2) ≤
      period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field
            (period *
              (Submission.SphereTheorem.FillingSampling.evenTime
                pairCount index.castSucc : ℝ))
            (period *
              (Submission.SphereTheorem.FillingSampling.evenTime
                pairCount index.succ : ℝ))
            parameter := by
  let first :=
    period *
      (Submission.SphereTheorem.FillingSampling.evenTime
        pairCount index.castSucc : ℝ)
  let middle :=
    period *
      (Submission.SphereTheorem.FillingSampling.oddTime
        pairCount index : ℝ)
  let last :=
    period *
      (Submission.SphereTheorem.FillingSampling.evenTime
        pairCount index.succ : ℝ)
  have hcount : 0 < pairCount + 1 := by omega
  have hfirstDuration :
      middle - first =
        period / (2 * ((pairCount + 1 : ℕ) : ℝ)) := by
    dsimp only [first, middle]
    rw [Submission.SphereTheorem.FillingSampling.oddTime_eq_evenTime_add_halfStep]
    push_cast
    field_simp
    ring
  have hlastDuration :
      last - middle =
        period / (2 * ((pairCount + 1 : ℕ) : ℝ)) := by
    dsimp only [last, middle]
    rw [Submission.SphereTheorem.FillingSampling.oddTime_eq_evenTime_add_halfStep,
      Submission.SphereTheorem.FillingSampling.evenTime_succ_eq_add_step]
    push_cast
    field_simp
    ring
  have hfirstBound :=
    scaled_distance_sq_le_period_mul_variationEnergy
      (I := I) (M := M) curve field hstate (pairCount + 1) hcount
        hperiod hfirstDuration parameter
  have hlastBound :=
    scaled_distance_sq_le_period_mul_variationEnergy
      (I := I) (M := M) curve field hstate (pairCount + 1) hcount
        hperiod hlastDuration parameter
  change ((pairCount : ℝ) + 1) *
        (dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter first)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter middle) ^ 2 +
          dist
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter middle)
            (fieldGeodesicVariation
              (I := I) (M := M) curve field parameter last) ^ 2) ≤ _
  calc
    ((pairCount : ℝ) + 1) *
          (dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter first)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter middle) ^ 2 +
            dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter middle)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter last) ^ 2) =
        ((pairCount : ℝ) + 1) *
            dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter first)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter middle) ^ 2 +
          ((pairCount : ℝ) + 1) *
            dist
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter middle)
              (fieldGeodesicVariation
                (I := I) (M := M) curve field parameter last) ^ 2 := by ring
    _ ≤ period *
          fieldGeodesicVariationEnergy
            (I := I) (M := M) curve field first middle parameter +
        period *
          fieldGeodesicVariationEnergy
            (I := I) (M := M) curve field middle last parameter :=
      add_le_add
        (by
          simpa only [Nat.cast_add, Nat.cast_one] using hfirstBound)
        (by
          simpa only [Nat.cast_add, Nat.cast_one] using hlastBound)
    _ = period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field first last parameter := by
      rw [← mul_add]
      congr 1
      exact fieldGeodesicVariationEnergy_add_adjacent
        (I := I) (M := M) curve field hstate parameter first middle last

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem sampledVariation_gridEnergy_sum_eq
    (pairCount : ℕ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (period parameter : ℝ) :
    (∑ index : Fin (pairCount + 1),
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field
          (period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index.castSucc : ℝ))
          (period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index.succ : ℝ))
          parameter) =
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field 0 period parameter := by
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  let grid : ℕ → ℝ := fun index =>
    period * (index : ℝ) / ((pairCount : ℝ) + 1)
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hgridCurrent : ∀ index : Fin (pairCount + 1),
      period *
          (Submission.SphereTheorem.FillingSampling.evenTime
            pairCount index.castSucc : ℝ) =
        grid index := by
    intro index
    simp only [Submission.SphereTheorem.FillingSampling.evenTime, grid]
    have hcast :
        ((index.castSucc : Fin (pairCount + 2)) : ℝ) =
          (index : ℝ) := by
      rfl
    rw [hcast]
    have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hgridNext : ∀ index : Fin (pairCount + 1),
      period *
          (Submission.SphereTheorem.FillingSampling.evenTime
            pairCount index.succ : ℝ) =
        grid (index + 1) := by
    intro index
    simp only [Submission.SphereTheorem.FillingSampling.evenTime, grid,
      Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hgridZero : grid 0 = 0 := by
    simp only [grid, Nat.cast_zero, mul_zero, zero_div]
  have hgridLast : grid (pairCount + 1) = period := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsum :
      (∑ index : Fin (pairCount + 1),
        ∫ time in grid index..grid (index + 1), speed time ^ 2) =
        ∫ time in (0 : ℝ)..period, speed time ^ 2 := by
    calc
      (∑ index : Fin (pairCount + 1),
          ∫ time in grid index..grid (index + 1), speed time ^ 2) =
          ∑ index ∈ Finset.range (pairCount + 1),
            ∫ time in grid index..grid (index + 1),
              speed time ^ 2 := by
        exact Fin.sum_univ_eq_sum_range
          (fun index =>
            ∫ time in grid index..grid (index + 1), speed time ^ 2)
          (pairCount + 1)
      _ = ∫ time in grid 0..grid (pairCount + 1),
          speed time ^ 2 := by
        exact intervalIntegral.sum_integral_adjacent_intervals
          fun _index _ =>
            (hspeedContinuous.pow 2).intervalIntegrable _ _
      _ = ∫ time in (0 : ℝ)..period, speed time ^ 2 := by
        rw [hgridZero, hgridLast]
  rw [fieldGeodesicVariationEnergy_eq_integral_speed_sq
    (I := I) (M := M)]
  calc
    (∑ index : Fin (pairCount + 1),
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field
          (period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index.castSucc : ℝ))
          (period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index.succ : ℝ))
          parameter) =
        ∑ index : Fin (pairCount + 1),
          (2 : ℝ)⁻¹ *
            ∫ time in grid index..grid (index + 1), speed time ^ 2 := by
      apply Finset.sum_congr rfl
      intro index _
      rw [fieldGeodesicVariationEnergy_eq_integral_speed_sq
        (I := I) (M := M), hgridCurrent index, hgridNext index]
    _ = (2 : ℝ)⁻¹ *
        ∑ index : Fin (pairCount + 1),
          ∫ time in grid index..grid (index + 1), speed time ^ 2 := by
      rw [Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ *
        ∫ time in (0 : ℝ)..period, speed time ^ 2 := by rw [hsum]

omit [CompleteSpace E] in
theorem sampledVariation_energy_le
    (pairCount : ℕ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    {period : ℝ} (hperiod : 0 < period) (parameter : ℝ) :
    GlobalEnergyReplacement.vertexDataEnergy
        (sampledFieldGeodesicVariationVertices
          (I := I) pairCount curve field period parameter) ≤
      period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period parameter := by
  unfold GlobalEnergyReplacement.vertexDataEnergy
    GlobalEnergyReplacement.vertexDataSquaredLength
  rw [Finset.mul_sum]
  calc
    (∑ index : Fin (pairCount + 1),
        ((pairCount + 1 : ℕ) : ℝ) *
          (dist
              ((sampledFieldGeodesicVariationVertices
                (I := I) pairCount curve field period parameter).1
                  index.castSucc)
              ((sampledFieldGeodesicVariationVertices
                (I := I) pairCount curve field period parameter).2
                  index) ^ 2 +
            dist
              ((sampledFieldGeodesicVariationVertices
                (I := I) pairCount curve field period parameter).2
                  index)
              ((sampledFieldGeodesicVariationVertices
                (I := I) pairCount curve field period parameter).1
                  index.succ) ^ 2)) ≤
        ∑ index : Fin (pairCount + 1),
          period *
            fieldGeodesicVariationEnergy
              (I := I) (M := M) curve field
                (period *
                  (Submission.SphereTheorem.FillingSampling.evenTime
                    pairCount index.castSucc : ℝ))
                (period *
                  (Submission.SphereTheorem.FillingSampling.evenTime
                    pairCount index.succ : ℝ))
                parameter := by
      apply Finset.sum_le_sum
      intro index _
      simpa only [Nat.cast_add, Nat.cast_one] using
        sampledVariation_pairEnergy_le
          (I := I) (M := M) pairCount curve field hstate hperiod
            parameter index
    _ = period *
        ∑ index : Fin (pairCount + 1),
          fieldGeodesicVariationEnergy
            (I := I) (M := M) curve field
              (period *
                (Submission.SphereTheorem.FillingSampling.evenTime
                  pairCount index.castSucc : ℝ))
              (period *
                (Submission.SphereTheorem.FillingSampling.evenTime
                  pairCount index.succ : ℝ))
              parameter := by
      rw [Finset.mul_sum]
    _ = period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 period parameter := by
      rw [sampledVariation_gridEnergy_sum_eq
        (I := I) (M := M) pairCount curve field hstate]

omit [CompleteSpace E] [Nonempty M] in
theorem sampledVariation_zero_eq_energyCritical_replaced
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (data.oddTriple 0).initial.2)) :
    sampledFieldGeodesicVariationVertices
        (I := I) pairCount
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (data.oddTriple 0).initial.2)
        field data.period 0 =
      data.replaced := by
  let initial := (data.oddTriple 0).initial
  let curve := geodesic
    (I := I) (M := M) initial.1 initial.2
  rw [sampledFieldGeodesicVariationVertices_zero
    (I := I) (M := M)]
  apply Prod.ext
  · funext index
    refine Fin.lastCases ?_ (fun interior => ?_) index
    · change geodesic
          (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (data.oddTriple 0).initial.2
          (data.period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount (Fin.last (pairCount + 1)) : ℝ)) =
        data.replaced.1 (Fin.last (pairCount + 1))
      rw [Submission.SphereTheorem.FillingSampling.evenTime_last]
      change curve (data.period * (1 : ℝ)) =
        data.replaced.1 (Fin.last (pairCount + 1))
      calc
        curve (data.period * (1 : ℝ)) =
            (globalGeodesicOrbit
              (I := I) (M := M) initial data.period).1 := by
                simp only [mul_one]
                rfl
        _ = base := data.orbit_period_eq_base
        _ = data.vertices.1 (Fin.last (pairCount + 1)) :=
          data.based.2.symm
        _ = data.replaced.1 (Fin.last (pairCount + 1)) := rfl
    · have htime :
          data.period *
              (Submission.SphereTheorem.FillingSampling.evenTime
                pairCount interior.castSucc : ℝ) =
            (interior : ℝ) := by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        simp only [Submission.SphereTheorem.FillingSampling.evenTime]
        have hcast :
            ((interior.castSucc : Fin (pairCount + 2)) : ℝ) =
              (interior : ℝ) := by
          rfl
        rw [hcast]
        have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      change curve
          (data.period *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount interior.castSucc : ℝ)) =
        data.replaced.1 interior.castSucc
      rw [htime]
      calc
        curve (interior : ℝ) =
            (globalGeodesicOrbit
              (I := I) (M := M) initial (interior : ℝ)).1 := rfl
        _ = (data.oddTriple interior).initial.1 := by
          exact congrArg Bundle.TotalSpace.proj
            (data.oddTriple_initial_eq_orbit interior)
        _ = data.replaced.1 interior.castSucc :=
          (data.oddTriple interior).base_eq
  · funext index
    have htime :
        data.period *
            (Submission.SphereTheorem.FillingSampling.oddTime
              pairCount index : ℝ) =
          (index : ℝ) + 1 / 2 := by
      unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
      simp only [Submission.SphereTheorem.FillingSampling.oddTime]
      have hcount : (pairCount : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    change curve
        (data.period *
          (Submission.SphereTheorem.FillingSampling.oddTime
            pairCount index : ℝ)) =
      data.replaced.2 index
    rw [htime]
    calc
      curve ((index : ℝ) + 1 / 2) =
          (globalGeodesicOrbit
            (I := I) (M := M) initial ((index : ℝ) + 1 / 2)).1 := rfl
      _ =
          (globalGeodesicOrbit
            (I := I) (M := M)
              (globalGeodesicOrbit
                (I := I) (M := M) initial (index : ℝ))
              (1 / 2)).1 := by
        simpa only [add_comm] using congrArg Bundle.TotalSpace.proj
          (globalGeodesicOrbit_add
            (I := I) (M := M) initial (index : ℝ) (1 / 2)).symm
      _ =
          (globalGeodesicOrbit
            (I := I) (M := M)
              (data.oddTriple index).initial (1 / 2)).1 := by
        rw [data.oddTriple_initial_eq_orbit index]
      _ = data.replaced.2 index :=
        (data.oddTriple index).midpoint_eq

theorem sampledVariation_energy_zero_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (data.oddTriple 0).initial.2))
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (data.oddTriple 0).initial.2 current,
          field current⟩ : TangentBundle I M))) :
    GlobalEnergyReplacement.vertexDataEnergy
        (sampledFieldGeodesicVariationVertices
          (I := I) pairCount
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (data.oddTriple 0).initial.2)
          field data.period 0) =
      data.period *
        fieldGeodesicVariationEnergy
          (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (data.oddTriple 0).initial.2)
          field 0 data.period 0 := by
  let initial := (data.oddTriple 0).initial
  have hperiod : 0 < data.period := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
    positivity
  have hcontinuousEnergy :=
    fieldGeodesicVariationEnergy_zero_geodesic
      (I := I) (M := M) cov htor hmet initial.1 initial.2 field
        data.period hstate
  have hreplacedEnergy :=
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaceOdd_energy_eq
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical
  rw [sampledVariation_zero_eq_energyCritical_replaced
    (I := I) (M := M) data field]
  change GlobalEnergyReplacement.vertexDataEnergy
      (GlobalReplacement.replaceOddVertices
        (I := I) radius hradius hglobal data.vertices) =
    _
  rw [hreplacedEnergy]
  rw [← data.loopLength_sq_div_two_eq_energy]
  rw [hcontinuousEnergy]
  unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
  rw [(data.oddTriple 0).norm_eq]
  ring

theorem eventually_sampledVariation_energy_lt_of_indexForm_neg
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (data.oddTriple 0).initial.2))
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (data.oddTriple 0).initial.2 current,
          field current⟩ : TangentBundle I M)))
    (hfirstDerivative :
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (data.oddTriple 0).initial.2)
          field 0 data.period)
        0 0)
    (hnegative :
      indexForm (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (data.oddTriple 0).initial.2)
          0 data.period field field < 0) :
    ∀ᶠ parameter in 𝓝[≠] (0 : ℝ),
      GlobalEnergyReplacement.vertexDataEnergy
          (sampledFieldGeodesicVariationVertices
            (I := I) pairCount
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (data.oddTriple 0).initial.2)
            field data.period parameter) <
        GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
  let curve := geodesic
    (I := I) (M := M)
    (data.oddTriple 0).initial.1
    (data.oddTriple 0).initial.2
  let energy :=
    fieldGeodesicVariationEnergy
      (I := I) (M := M) curve field 0 data.period
  have hperiod : 0 < data.period := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
    positivity
  have hsecond :
      HasSecondDerivAt energy
        (indexForm (I := I) (M := M) cov htor
          curve 0 data.period field field) 0 :=
    fieldGeodesicVariationEnergy_hasSecondDerivAt_of_contMDiff
      (I := I) (M := M) cov htor hmet curve field 0 data.period hstate
  have hstrict :
      ∀ᶠ parameter in 𝓝[≠] (0 : ℝ), energy parameter < energy 0 :=
    HasSecondDerivAt.eventually_strict_decrease_of_neg hsecond hnegative
      (by exact hfirstDerivative.deriv)
      hfirstDerivative.continuousAt
  have hcenter :=
    sampledVariation_energy_zero_eq
      (I := I) (M := M) cov htor hmet data field hstate
  have hsampleZero :=
    sampledVariation_zero_eq_energyCritical_replaced
      (I := I) (M := M) data field
  have hreplacedEnergy :=
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaceOdd_energy_eq
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical
  filter_upwards [hstrict] with parameter hparameter
  have hmajorization :=
    sampledVariation_energy_le
      (I := I) (M := M) pairCount curve field hstate hperiod parameter
  calc
    GlobalEnergyReplacement.vertexDataEnergy
        (sampledFieldGeodesicVariationVertices
          (I := I) pairCount curve field data.period parameter) ≤
        data.period * energy parameter :=
      hmajorization
    _ < data.period * energy 0 :=
      mul_lt_mul_of_pos_left hparameter hperiod
    _ =
        GlobalEnergyReplacement.vertexDataEnergy
          (sampledFieldGeodesicVariationVertices
            (I := I) pairCount curve field data.period 0) :=
      hcenter.symm
    _ = GlobalEnergyReplacement.vertexDataEnergy data.replaced := by
      rw [hsampleZero]
    _ = GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
      change GlobalEnergyReplacement.vertexDataEnergy
          (GlobalReplacement.replaceOddVertices
            (I := I) radius hradius hglobal data.vertices) =
        GlobalEnergyReplacement.vertexDataEnergy data.vertices
      exact hreplacedEnergy

noncomputable def energyCriticalOrbitSpeed
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) : ℝ :=
  ‖(data.oddTriple 0).initial.2‖

noncomputable def energyCriticalOrbitUnitVelocity
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    TangentSpace I (data.oddTriple 0).initial.1 :=
  (energyCriticalOrbitSpeed (I := I) data)⁻¹ •
    (data.oddTriple 0).initial.2

omit [CompleteSpace E] [Nonempty M] in
theorem energyCriticalOrbitSpeed_pos
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    0 < energyCriticalOrbitSpeed (I := I) data := by
  unfold energyCriticalOrbitSpeed
  rw [(data.oddTriple 0).norm_eq]
  exact mul_pos (by norm_num) data.edgeLength_pos

omit [CompleteSpace E] [Nonempty M] in
theorem energyCriticalOrbitUnitVelocity_norm
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    ‖energyCriticalOrbitUnitVelocity (I := I) data‖ = 1 := by
  unfold energyCriticalOrbitUnitVelocity
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (energyCriticalOrbitSpeed_pos (I := I) data))]
  exact inv_mul_cancel₀
    (energyCriticalOrbitSpeed_pos (I := I) data).ne'

omit [CompleteSpace E] [Nonempty M] in
theorem sampledVariation_zero_eq_energyCritical_replaced_unit
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    sampledFieldGeodesicVariationVertices
        (I := I) pairCount
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data))
        field data.loopLength 0 =
      data.replaced := by
  let initial := (data.oddTriple 0).initial
  let originalCurve :=
    geodesic (I := I) (M := M) initial.1 initial.2
  let zeroField : FieldAlong (I := I) originalCurve := fun _ => 0
  have hspeed :
      energyCriticalOrbitSpeed (I := I) data =
        ‖initial.2‖ := rfl
  have hloopLength :
      data.loopLength =
        data.period * energyCriticalOrbitSpeed (I := I) data := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
      energyCriticalOrbitSpeed
    rw [(data.oddTriple 0).norm_eq]
  have hcurveEq : ∀ time : ℝ,
      geodesic (I := I) (M := M) initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data) time =
        originalCurve
          (time * (energyCriticalOrbitSpeed (I := I) data)⁻¹) := by
    intro time
    unfold energyCriticalOrbitUnitVelocity
    exact geodesic_scale
      (I := I) (M := M) initial.1 initial.2
        (energyCriticalOrbitSpeed (I := I) data)⁻¹ time
  calc
    sampledFieldGeodesicVariationVertices
        (I := I) pairCount
        (geodesic (I := I) (M := M)
          initial.1 (energyCriticalOrbitUnitVelocity (I := I) data))
        field data.loopLength 0 =
        sampledFieldGeodesicVariationVertices
          (I := I) pairCount originalCurve zeroField data.period 0 := by
      rw [sampledFieldGeodesicVariationVertices_zero
          (I := I) (M := M),
        sampledFieldGeodesicVariationVertices_zero
          (I := I) (M := M)]
      apply Prod.ext <;> funext index
      · change geodesic
            (I := I) (M := M) initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data)
            (data.loopLength *
              (Submission.SphereTheorem.FillingSampling.evenTime
                pairCount index : ℝ)) =
          originalCurve
            (data.period *
              (Submission.SphereTheorem.FillingSampling.evenTime
                pairCount index : ℝ))
        rw [hcurveEq, hloopLength]
        have hspeedNe :
            energyCriticalOrbitSpeed (I := I) data ≠ 0 :=
          (energyCriticalOrbitSpeed_pos (I := I) data).ne'
        congr 1
        field_simp
      · change geodesic
            (I := I) (M := M) initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data)
            (data.loopLength *
              (Submission.SphereTheorem.FillingSampling.oddTime
                pairCount index : ℝ)) =
          originalCurve
            (data.period *
              (Submission.SphereTheorem.FillingSampling.oddTime
                pairCount index : ℝ))
        rw [hcurveEq, hloopLength]
        have hspeedNe :
            energyCriticalOrbitSpeed (I := I) data ≠ 0 :=
          (energyCriticalOrbitSpeed_pos (I := I) data).ne'
        congr 1
        field_simp
    _ = data.replaced :=
      sampledVariation_zero_eq_energyCritical_replaced
        (I := I) (M := M) data zeroField

omit [CompleteSpace E] [Nonempty M] in
theorem sampledVariation_zero_eq_energyCritical_vertices_unit
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    sampledFieldGeodesicVariationVertices
        (I := I) pairCount
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data))
        field data.loopLength 0 =
      data.vertices := by
  rw [sampledVariation_zero_eq_energyCritical_replaced_unit
    (I := I) (M := M) data field]
  exact data.critical.1.replaceOddVertices_eq
    (I := I) radius edgeBound hradius hglobal data.two_edgeBound_le data.fine

theorem sampledVariation_energy_zero_eq_unit
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data) current,
          field current⟩ : TangentBundle I M))) :
    GlobalEnergyReplacement.vertexDataEnergy
        (sampledFieldGeodesicVariationVertices
          (I := I) pairCount
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          field data.loopLength 0) =
      data.loopLength *
        fieldGeodesicVariationEnergy
          (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          field 0 data.loopLength 0 := by
  let unitVelocity := energyCriticalOrbitUnitVelocity (I := I) data
  have hlength : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  have hcontinuousEnergy :=
    fieldGeodesicVariationEnergy_zero_geodesic
      (I := I) (M := M) cov htor hmet
        (data.oddTriple 0).initial.1 unitVelocity field
        data.loopLength hstate
  have hreplacedEnergy :=
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaceOdd_energy_eq
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical
  rw [sampledVariation_zero_eq_energyCritical_replaced_unit
    (I := I) (M := M) data field]
  change GlobalEnergyReplacement.vertexDataEnergy
      (GlobalReplacement.replaceOddVertices
        (I := I) radius hradius hglobal data.vertices) =
    _
  rw [hreplacedEnergy]
  rw [← data.loopLength_sq_div_two_eq_energy]
  rw [hcontinuousEnergy]
  rw [energyCriticalOrbitUnitVelocity_norm (I := I) data]
  ring

theorem eventually_sampledVariation_energy_lt_of_indexForm_neg_unit
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data) current,
          field current⟩ : TangentBundle I M)))
    (hfirstDerivative :
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          field 0 data.loopLength)
        0 0)
    (hnegative :
      indexForm (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          0 data.loopLength field field < 0) :
    ∀ᶠ parameter in 𝓝[≠] (0 : ℝ),
      GlobalEnergyReplacement.vertexDataEnergy
          (sampledFieldGeodesicVariationVertices
            (I := I) pairCount
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            field data.loopLength parameter) <
        GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
  let curve := geodesic
    (I := I) (M := M)
    (data.oddTriple 0).initial.1
    (energyCriticalOrbitUnitVelocity (I := I) data)
  let energy :=
    fieldGeodesicVariationEnergy
      (I := I) (M := M) curve field 0 data.loopLength
  have hlength : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  have hsecond :
      HasSecondDerivAt energy
        (indexForm (I := I) (M := M) cov htor
          curve 0 data.loopLength field field) 0 :=
    fieldGeodesicVariationEnergy_hasSecondDerivAt_of_contMDiff
      (I := I) (M := M) cov htor hmet
        curve field 0 data.loopLength hstate
  have hstrict :
      ∀ᶠ parameter in 𝓝[≠] (0 : ℝ), energy parameter < energy 0 :=
    HasSecondDerivAt.eventually_strict_decrease_of_neg hsecond hnegative
      (by exact hfirstDerivative.deriv)
      hfirstDerivative.continuousAt
  have hcenter :=
    sampledVariation_energy_zero_eq_unit
      (I := I) (M := M) cov htor hmet data field hstate
  have hsampleZero :=
    sampledVariation_zero_eq_energyCritical_replaced_unit
      (I := I) (M := M) data field
  have hreplacedEnergy :=
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaceOdd_energy_eq
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical
  filter_upwards [hstrict] with parameter hparameter
  have hmajorization :=
    sampledVariation_energy_le
      (I := I) (M := M) pairCount curve field hstate hlength parameter
  calc
    GlobalEnergyReplacement.vertexDataEnergy
        (sampledFieldGeodesicVariationVertices
          (I := I) pairCount curve field data.loopLength parameter) ≤
        data.loopLength * energy parameter :=
      hmajorization
    _ < data.loopLength * energy 0 :=
      mul_lt_mul_of_pos_left hparameter hlength
    _ =
        GlobalEnergyReplacement.vertexDataEnergy
          (sampledFieldGeodesicVariationVertices
            (I := I) pairCount curve field data.loopLength 0) :=
      hcenter.symm
    _ = GlobalEnergyReplacement.vertexDataEnergy data.replaced := by
      rw [hsampleZero]
    _ = GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
      change GlobalEnergyReplacement.vertexDataEnergy
          (GlobalReplacement.replaceOddVertices
            (I := I) radius hradius hglobal data.vertices) =
        GlobalEnergyReplacement.vertexDataEnergy data.vertices
      exact hreplacedEnergy

theorem twoBonnetSineField_regular_and_stationary
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p)
    {last : ℝ} (hlast : 0 < last)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M) p velocity))
    (hfirstParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity) first)
    (hsecondParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity) second)
    (firstCoefficient secondCoefficient : ℝ) :
    let field :=
      KlingenbergIndex.twoBonnetSineField
        (I := I) 0 last
        (geodesic (I := I) (M := M) p velocity)
        first second firstCoefficient secondCoefficient
    ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
        (fun current =>
          (⟨geodesic (I := I) (M := M) p velocity current,
            field current⟩ : TangentBundle I M)) ∧
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M)
          (geodesic (I := I) (M := M) p velocity)
          field 0 last)
        0 0 := by
  let curve := geodesic (I := I) (M := M) p velocity
  let parallel : FieldAlong (I := I) curve := fun time =>
    firstCoefficient • first time + secondCoefficient • second time
  let field :=
    KlingenbergIndex.twoBonnetSineField
      (I := I) 0 last curve first second
        firstCoefficient secondCoefficient
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve :=
    geodesic_contMDiff_two (I := I) (M := M) p velocity
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity
  have hparallel :
      IsParallelAlong (I := I) (M := M) curve parallel :=
    KlingenbergIndex.linearCombination_isParallelAlong
      (I := I) curve first second hcurve
        hfirstParallel hsecondParallel firstCoefficient secondCoefficient
  have hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨curve current, field current⟩ : TangentBundle I M)) := by
    change ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨curve current,
          bonnetSineField (I := I) 0 last curve parallel current⟩ :
            TangentBundle I M))
    exact bonnetSineFieldTangentState_contMDiff_two
      (I := I) (M := M) curve parallel hlast
        hcurveSmooth hcurve hposition hparallel
  have hvelocityParallel :
      IsParallelAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong
      (I := I) (M := M) p velocity
  have hfirstDerivative :
      HasDerivAt
        (fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 last)
        0 0 := by
    apply fieldGeodesicVariationEnergy_hasDerivAt_zero_of_fixedEndpoints
      (I := I) (M := M) cov htor hmet curve field hlast.le
        hcurve
    · intro time _
      exact (hposition time).differentiableAt (by norm_num)
    · intro time _
      exact (bonnetSineField_twiceDifferentiableAt
        (I := I) (M := M) curve parallel hlast time hcurve hparallel).1
    · intro time _
      exact (hvelocityParallel time (Set.mem_univ time)).2.1
    · intro time _
      exact (hvelocityParallel time (Set.mem_univ time)).2.2
    · change bonnetSineField (I := I) 0 last curve parallel 0 = 0
      exact bonnetSineField_source (I := I) 0 last curve parallel
    · change bonnetSineField (I := I) 0 last curve parallel last = 0
      exact bonnetSineField_last (I := I) hlast curve parallel
    · exact hstate
  exact ⟨hstate, hfirstDerivative⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem twoBonnetSineField_joint_tangentState_contMDiff_two
    (p : M) (velocity : TangentSpace I p)
    {last : ℝ} (hlast : 0 < last)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M) p velocity))
    (hfirstParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity) first)
    (hsecondParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity) second) :
    let curve := geodesic (I := I) (M := M) p velocity
    ContMDiff
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun input : (ℝ × ℝ) × ℝ =>
        (⟨curve input.2,
          input.1.1 •
              bonnetSineField
                (I := I) 0 last curve first input.2 +
            input.1.2 •
              bonnetSineField
                (I := I) 0 last curve second input.2⟩ :
          TangentBundle I M)) := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve :=
    geodesic_contMDiff_two (I := I) (M := M) p velocity
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity
  have hfirstState :=
    bonnetSineFieldTangentState_contMDiff_two
      (I := I) (M := M) curve first hlast
        hcurveSmooth hcurve hposition hfirstParallel
  have hsecondState :=
    bonnetSineFieldTangentState_contMDiff_two
      (I := I) (M := M) curve second hlast
        hcurveSmooth hcurve hposition hsecondParallel
  have htime :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, ℝ) 2
        (fun input : (ℝ × ℝ) × ℝ => input.2) :=
    contMDiff_snd
  have hfirstCoefficient :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, ℝ) 2
        (fun input : (ℝ × ℝ) × ℝ => input.1.1) :=
    contMDiff_fst.fst
  have hsecondCoefficient :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, ℝ) 2
        (fun input : (ℝ × ℝ) × ℝ => input.1.2) :=
    contMDiff_fst.snd
  have hfirstOverInput := hfirstState.comp htime
  have hsecondOverInput := hsecondState.comp htime
  have hfirstScaled :=
    (fiberScale_joint_contMDiff_two (I := I) (M := M)).comp
      (hfirstCoefficient.prodMk hfirstOverInput)
  have hsecondScaled :=
    (fiberScale_joint_contMDiff_two (I := I) (M := M)).comp
      (hsecondCoefficient.prodMk hsecondOverInput)
  change
    ContMDiff
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun input : (ℝ × ℝ) × ℝ =>
        Submission.GeodesicFlow.fiberScale I input.1.1
          (⟨curve input.2,
            bonnetSineField
              (I := I) 0 last curve first input.2⟩ :
            TangentBundle I M)) at hfirstScaled
  change
    ContMDiff
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I.tangent 2
      (fun input : (ℝ × ℝ) × ℝ =>
        Submission.GeodesicFlow.fiberScale I input.1.2
          (⟨curve input.2,
            bonnetSineField
              (I := I) 0 last curve second input.2⟩ :
            TangentBundle I M)) at hsecondScaled
  apply tangentState_add_contMDiff_two
    (I := I) (M := M) (base := fun input => curve input.2)
    (first := fun input =>
      input.1.1 •
        bonnetSineField (I := I) 0 last curve first input.2)
    (second := fun input =>
      input.1.2 •
        bonnetSineField (I := I) 0 last curve second input.2)
  · simpa only [Submission.GeodesicFlow.fiberScale] using hfirstScaled
  · simpa only [Submission.GeodesicFlow.fiberScale] using hsecondScaled

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [IsRiemannianManifold I M] in
theorem coordinateCurvature_comp_continuousAt
    {D : Type*} [TopologicalSpace D]
    (p : M) (position first second third : D → E) (time : D)
    (hpositionTarget : position time ∈ (extChartAt I p).target)
    (hposition : ContinuousAt position time)
    (hfirst : ContinuousAt first time)
    (hsecond : ContinuousAt second time)
    (hthird : ContinuousAt third time) :
    ContinuousAt
      (fun current =>
        coordinateCurvature (I := I) (M := M) p
          (position current) (first current) (second current) (third current))
      time := by
  let uncurried := christoffelUncurried (I := I) (M := M) p
  have hpositionNear : ∀ᶠ current in 𝓝 time,
      position current ∈ (extChartAt I p).target :=
    (isOpen_extChartAt_target p).mem_nhds hpositionTarget
      |> hposition.eventually
  have hfirstInput :
      ContinuousAt
        (fun current =>
          (position current, (second current, third current))) time :=
    hposition.prodMk (hsecond.prodMk hthird)
  have hsecondInput :
      ContinuousAt
        (fun current =>
          (position current, (first current, third current))) time :=
    hposition.prodMk (hfirst.prodMk hthird)
  have hfirstDirection :
      ContinuousAt
        (fun current => (first current, ((0 : E), (0 : E)))) time :=
    hfirst.prodMk continuousAt_const
  have hsecondDirection :
      ContinuousAt
        (fun current => (second current, ((0 : E), (0 : E)))) time :=
    hsecond.prodMk continuousAt_const
  have huncurriedFirst :
      ContDiffAt ℝ ∞ uncurried
        (position time, (second time, third time)) :=
    christoffelUncurried_contDiffAt
      (I := I) (M := M) p _ hpositionTarget
  have huncurriedSecond :
      ContDiffAt ℝ ∞ uncurried
        (position time, (first time, third time)) :=
    christoffelUncurried_contDiffAt
      (I := I) (M := M) p _ hpositionTarget
  have hfderivFirst :
      ContinuousAt (fderiv ℝ uncurried)
        (position time, (second time, third time)) :=
    (huncurriedFirst.fderiv_right (m := ∞) (by simp)).continuousAt
  have hfderivSecond :
      ContinuousAt (fderiv ℝ uncurried)
        (position time, (first time, third time)) :=
    (huncurriedSecond.fderiv_right (m := ∞) (by simp)).continuousAt
  have htermOne :
      ContinuousAt
        (fun current =>
          fderiv ℝ uncurried
            (position current, (second current, third current))
            (first current, (0, 0))) time :=
    by
      have hoperator : ContinuousAt
          (fun current =>
            fderiv ℝ uncurried
              (position current, (second current, third current))) time := by
        have hcomp :=
          ContinuousAt.comp
            (f := fun current =>
              (position current, (second current, third current)))
            hfderivFirst hfirstInput
        exact hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      exact hoperator.clm_apply hfirstDirection
  have htermTwo :
      ContinuousAt
        (fun current =>
          fderiv ℝ uncurried
            (position current, (first current, third current))
            (second current, (0, 0))) time :=
    by
      have hoperator : ContinuousAt
          (fun current =>
            fderiv ℝ uncurried
              (position current, (first current, third current))) time := by
        have hcomp :=
          ContinuousAt.comp
            (f := fun current =>
              (position current, (first current, third current)))
            hfderivSecond hsecondInput
        exact hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      exact hoperator.clm_apply hsecondDirection
  have hinnerOne :
      ContinuousAt
        (fun current =>
          uncurried
            (position current, (second current, third current))) time := by
    have h := huncurriedFirst.continuousAt
    change ContinuousAt
      (uncurried ∘ fun current =>
        (position current, (second current, third current))) time
    exact ContinuousAt.comp
      (f := fun current =>
        (position current, (second current, third current)))
      h hfirstInput
  have hinnerTwo :
      ContinuousAt
        (fun current =>
          uncurried
            (position current, (first current, third current))) time := by
    have h := huncurriedSecond.continuousAt
    change ContinuousAt
      (uncurried ∘ fun current =>
        (position current, (first current, third current))) time
    exact ContinuousAt.comp
      (f := fun current =>
        (position current, (first current, third current)))
      h hsecondInput
  have htermThreeInput :
      ContinuousAt
        (fun current =>
          (position current,
            (first current,
              uncurried
                (position current, (second current, third current))))) time :=
    hposition.prodMk (hfirst.prodMk hinnerOne)
  have htermFourInput :
      ContinuousAt
        (fun current =>
          (position current,
            (second current,
              uncurried
                (position current, (first current, third current))))) time :=
    hposition.prodMk (hsecond.prodMk hinnerTwo)
  have htermThreeAt :
      ContDiffAt ℝ ∞ uncurried
        (position time,
          (first time,
            uncurried (position time, (second time, third time)))) :=
    christoffelUncurried_contDiffAt
      (I := I) (M := M) p _ hpositionTarget
  have htermFourAt :
      ContDiffAt ℝ ∞ uncurried
        (position time,
          (second time,
            uncurried (position time, (first time, third time)))) :=
    christoffelUncurried_contDiffAt
      (I := I) (M := M) p _ hpositionTarget
  have htermThree :
      ContinuousAt
        (fun current =>
          uncurried
            (position current,
              (first current,
                uncurried
                  (position current, (second current, third current))))) time := by
    have h := htermThreeAt.continuousAt
    change ContinuousAt
      (uncurried ∘ fun current =>
        (position current,
          (first current,
            uncurried
              (position current, (second current, third current))))) time
    exact ContinuousAt.comp
      (f := fun current =>
        (position current,
          (first current,
            uncurried
              (position current, (second current, third current)))))
      h htermThreeInput
  have htermFour :
      ContinuousAt
        (fun current =>
          uncurried
            (position current,
              (second current,
                uncurried
                  (position current, (first current, third current))))) time := by
    have h := htermFourAt.continuousAt
    change ContinuousAt
      (uncurried ∘ fun current =>
        (position current,
          (second current,
            uncurried
              (position current, (first current, third current))))) time
    exact ContinuousAt.comp
      (f := fun current =>
        (position current,
          (second current,
            uncurried
              (position current, (first current, third current)))))
      h htermFourInput
  apply
    (htermOne.sub htermTwo |>.add htermThree |>.sub htermFour)
      |>.congr_of_eventuallyEq
  filter_upwards [hpositionNear] with current hcurrent
  simpa only [coordinateCurvatureJointFormula, uncurried,
    christoffelUncurried, Pi.add_apply, Pi.sub_apply] using
    coordinateCurvature_eq_jointFormula
      (I := I) (M := M) p hcurrent
        (first current) (second current) (third current)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [IsRiemannianManifold I M] in
theorem chartLocalFlowCoefficientVariationCoordinateState_continuousAt
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package :
      Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : (ℝ × ℝ) × ℝ → E × E)
    (input : ((ℝ × ℝ) × ℝ) × ℝ)
    (hanchor : ContinuousAt anchor input.1)
    (hdirection : ContinuousAt direction input.1)
    (hanchorMem : anchor input.1 ∈ package.stateDomain)
    (hparameter : input.2 ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    let orbit : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
      fun current =>
        package.toChartLocalFlowPackage.jointFlow
          (anchor current.1, current.2)
    let variation : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
      fun current =>
        package.toChartLocalFlowPackage.initialVariationAt I M p
          (anchor current.1) current.2 (direction current.1)
    let coordinateState : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
      fun current =>
        variationJacobiCoordinateState
          (I := I) (M := M) p (orbit current) (variation current)
    ContinuousAt orbit input ∧ ContinuousAt coordinateState input := by
  dsimp only
  let lower := package.toChartLocalFlowPackage
  let stateTime : ((ℝ × ℝ) × ℝ) × ℝ → (E × E) × ℝ :=
    fun current => (anchor current.1, current.2)
  let orbit : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
    fun current => lower.jointFlow (stateTime current)
  let variation : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
    fun current =>
      lower.initialVariationAt I M p
        (anchor current.1) current.2 (direction current.1)
  let coordinateState : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
    fun current =>
      variationJacobiCoordinateState
        (I := I) (M := M) p (orbit current) (variation current)
  have hstateTimeMem : stateTime input ∈ lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) :=
    ⟨hanchorMem, hparameter⟩
  have hstateTime : ContinuousAt stateTime input :=
    (hanchor.comp continuousAt_fst).prodMk continuousAt_snd
  have hdomain : lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) ∈
        𝓝 (stateTime input) :=
    (lower.stateDomain_open.prod isOpen_Ioo).mem_nhds hstateTimeMem
  have horbitAt : ContinuousAt lower.jointFlow (stateTime input) :=
    (((package.jointFlow_contDiffOn_two I M p)
      (stateTime input) hstateTimeMem).contDiffAt hdomain).continuousAt
  have horbit : ContinuousAt orbit input :=
    horbitAt.comp hstateTime
  have hvariationOperatorAt : ContinuousAt
      (fun current => lower.initialVariationAt I M p current.1 current.2)
      (stateTime input) :=
    (package.initialVariationAt_contDiffOn_one I M p
      (stateTime input) hstateTimeMem).contDiffAt hdomain |>.continuousAt
  have hvariationOperator : ContinuousAt
      (fun current =>
        lower.initialVariationAt I M p (anchor current.1) current.2) input :=
    hvariationOperatorAt.comp hstateTime
  have hvariation : ContinuousAt variation input :=
    hvariationOperator.clm_apply
      (hdirection.comp continuousAt_fst)
  have horbitMem : (orbit input).1 ∈ (extChartAt I p).target := by
    rw [show orbit input = lower.jointFlow (stateTime input) by rfl,
      lower.jointFlow_eq_selected]
    exact (lower.selected_mem_chart (stateTime input).1 hstateTimeMem.1 _).1
  have hchristoffelAt : ContinuousAt
      (Submission.GeodesicODE.christoffel I M p) (orbit input).1 :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      (orbit input).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).continuousAt
  have hchristoffel : ContinuousAt
      (fun current =>
        Submission.GeodesicODE.christoffel I M p (orbit current).1) input := by
    have hposition :
        ContinuousAt (fun current => (orbit current).1) input :=
      continuousAt_fst.comp horbit
    have hcomp : ContinuousAt
        (Submission.GeodesicODE.christoffel I M p ∘
          fun current => (orbit current).1) input :=
      ContinuousAt.comp
        (f := fun current => (orbit current).1)
        hchristoffelAt hposition
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hcoordinateState : ContinuousAt coordinateState input :=
    hvariation.fst.prodMk
      (hvariation.snd.add
        ((hchristoffel.clm_apply horbit.snd).clm_apply hvariation.fst))
  exact ⟨horbit, hcoordinateState⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [IsRiemannianManifold I M] in
theorem chartLocalFlowCoefficientVariationEnergyData_continuousAt
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package :
      Submission.GeodesicFlow.ChartLocalFlowC2Package I M p state₀ t₀)
    (anchor direction : (ℝ × ℝ) × ℝ → E × E)
    (input : ((ℝ × ℝ) × ℝ) × ℝ)
    (hanchor : ContinuousAt anchor input.1)
    (hdirection : ContinuousAt direction input.1)
    (hanchorMem : anchor input.1 ∈ package.stateDomain)
    (hparameter : input.2 ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    ContinuousAt
        (fun current =>
          chartLocalFlowPathVariationEnergyDensity
            (I := I) (M := M) p package
              (fun time => anchor (current.1.1, time))
              (fun time => direction (current.1.1, time))
              (current.2, current.1.2)) input ∧
      ContinuousAt
        (fun current =>
          chartLocalFlowPathVariationEnergyFirstDerivative
            (I := I) (M := M) p package
              (fun time => anchor (current.1.1, time))
              (fun time => direction (current.1.1, time))
              (current.2, current.1.2)) input ∧
      ContinuousAt
        (fun current =>
          chartLocalFlowPathVariationEnergySecondDerivative
            (I := I) (M := M) p package
              (fun time => anchor (current.1.1, time))
              (fun time => direction (current.1.1, time))
              (current.2, current.1.2)) input := by
  let lower := package.toChartLocalFlowPackage
  let stateTime : ((ℝ × ℝ) × ℝ) × ℝ → (E × E) × ℝ :=
    fun current => (anchor current.1, current.2)
  let orbit : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
    fun current => lower.jointFlow (stateTime current)
  let variation : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
    fun current =>
      lower.initialVariationAt I M p
        (anchor current.1) current.2 (direction current.1)
  let coordinateState : ((ℝ × ℝ) × ℝ) × ℝ → E × E :=
    fun current =>
      variationJacobiCoordinateState
        (I := I) (M := M) p (orbit current) (variation current)
  have hstateTimeMem : stateTime input ∈ lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) :=
    ⟨hanchorMem, hparameter⟩
  have hstateTime : ContinuousAt stateTime input :=
    (hanchor.comp continuousAt_fst).prodMk continuousAt_snd
  have hdomain : lower.stateDomain ×ˢ
      Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε) ∈
        𝓝 (stateTime input) :=
    (lower.stateDomain_open.prod isOpen_Ioo).mem_nhds hstateTimeMem
  have horbitAt : ContinuousAt lower.jointFlow (stateTime input) :=
    (((package.jointFlow_contDiffOn_two I M p)
      (stateTime input) hstateTimeMem).contDiffAt hdomain).continuousAt
  have horbit : ContinuousAt orbit input :=
    horbitAt.comp hstateTime
  have hvariationOperatorAt : ContinuousAt
      (fun current => lower.initialVariationAt I M p current.1 current.2)
      (stateTime input) :=
    (package.initialVariationAt_contDiffOn_one I M p
      (stateTime input) hstateTimeMem).contDiffAt hdomain |>.continuousAt
  have hvariationOperator : ContinuousAt
      (fun current =>
        lower.initialVariationAt I M p (anchor current.1) current.2) input :=
    hvariationOperatorAt.comp hstateTime
  have hvariation : ContinuousAt variation input :=
    hvariationOperator.clm_apply
      (hdirection.comp continuousAt_fst)
  have horbitMem : (orbit input).1 ∈ (extChartAt I p).target := by
    rw [show orbit input = lower.jointFlow (stateTime input) by rfl,
      lower.jointFlow_eq_selected]
    exact (lower.selected_mem_chart (stateTime input).1 hstateTimeMem.1 _).1
  have hchristoffelAt : ContinuousAt
      (Submission.GeodesicODE.christoffel I M p) (orbit input).1 :=
    (((Submission.GeodesicODE.christoffel_contDiffOn_top I M p)
      (orbit input).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).continuousAt
  have hchristoffel : ContinuousAt
      (fun current =>
        Submission.GeodesicODE.christoffel I M p (orbit current).1) input := by
    have hposition :
        ContinuousAt (fun current => (orbit current).1) input :=
      continuousAt_fst.comp horbit
    have hcomp : ContinuousAt
        (Submission.GeodesicODE.christoffel I M p ∘
          fun current => (orbit current).1) input :=
      ContinuousAt.comp
        (f := fun current => (orbit current).1)
        hchristoffelAt hposition
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hcoordinateState : ContinuousAt coordinateState input :=
    hvariation.fst.prodMk
      (hvariation.snd.add
        ((hchristoffel.clm_apply horbit.snd).clm_apply hvariation.fst))
  have hmetricAt : ContinuousAt
      (Submission.GeodesicODE.coordMetric I M p) (orbit input).1 :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (orbit input).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).continuousAt
  have hmetric : ContinuousAt
      (fun current =>
        Submission.GeodesicODE.coordMetric I M p (orbit current).1) input := by
    have hposition :
        ContinuousAt (fun current => (orbit current).1) input :=
      continuousAt_fst.comp horbit
    have hcomp : ContinuousAt
        (Submission.GeodesicODE.coordMetric I M p ∘
          fun current => (orbit current).1) input :=
      ContinuousAt.comp
        (f := fun current => (orbit current).1)
        hmetricAt hposition
    exact hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hdensity : ContinuousAt
      (fun current =>
        (2 : ℝ)⁻¹ *
          Submission.GeodesicODE.coordMetric I M p
            (orbit current).1
            (coordinateState current).1
            (coordinateState current).1) input :=
    continuousAt_const.mul
      ((hmetric.clm_apply hcoordinateState.fst)
        |>.clm_apply hcoordinateState.fst)
  have hfirst : ContinuousAt
      (fun current =>
        Submission.GeodesicODE.coordMetric I M p
          (orbit current).1
          (coordinateState current).2
          (coordinateState current).1) input :=
    (hmetric.clm_apply hcoordinateState.snd)
      |>.clm_apply hcoordinateState.fst
  have hcurvature : ContinuousAt
      (fun current =>
        coordinateCurvature (I := I) (M := M) p
          (orbit current).1 (orbit current).2
          (coordinateState current).1
          (coordinateState current).1) input :=
    coordinateCurvature_comp_continuousAt
      (I := I) (M := M) p
        (fun current => (orbit current).1)
        (fun current => (orbit current).2)
        (fun current => (coordinateState current).1)
        (fun current => (coordinateState current).1)
        input horbitMem
        horbit.fst horbit.snd hcoordinateState.fst hcoordinateState.fst
  have hsecond : ContinuousAt
      (fun current =>
        Submission.GeodesicODE.coordMetric I M p
            (orbit current).1
            (coordinateState current).2
            (coordinateState current).2 -
          Submission.GeodesicODE.coordMetric I M p
            (orbit current).1
            (coordinateCurvature (I := I) (M := M) p
              (orbit current).1 (orbit current).2
              (coordinateState current).1
              (coordinateState current).1)
            (orbit current).2) input :=
    ((hmetric.clm_apply hcoordinateState.snd)
      |>.clm_apply hcoordinateState.snd).sub
      ((hmetric.clm_apply hcurvature).clm_apply horbit.snd)
  simpa only [chartLocalFlowPathVariationEnergyDensity,
    chartLocalFlowPathVariationEnergyFirstDerivative,
    chartLocalFlowPathVariationEnergySecondDerivative,
    chartLocalFlowPathVariationCoordinateState,
    chartLocalFlowPathVariationOrbit, lower, stateTime, orbit, variation,
    coordinateState] using
      ⟨hdensity, hfirst, hsecond⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem deriv_curry_eq_fderiv_apply_time
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (anchor : (ℝ × ℝ) × ℝ → F)
    (coefficients : ℝ × ℝ) (time : ℝ)
    (hanchor : DifferentiableAt ℝ anchor (coefficients, time)) :
    deriv (fun nearby => anchor (coefficients, nearby)) time =
      fderiv ℝ anchor (coefficients, time) ((0, 0), 1) := by
  have hline :
      HasDerivAt (fun nearby => (coefficients, nearby)) ((0, 0), 1) time :=
    (hasDerivAt_const time coefficients).prodMk (hasDerivAt_id time)
  have hcomp := hanchor.hasFDerivAt.comp_hasDerivAt time hline
  simpa only [Function.comp_def] using hcomp.deriv

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem partialTimeFDeriv_contDiffAt_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (anchor : (ℝ × ℝ) × ℝ → F)
    (input : (ℝ × ℝ) × ℝ)
    (hanchor : ContDiffAt ℝ 2 anchor input) :
    ContDiffAt ℝ 1
      (fun current =>
        fderiv ℝ anchor current ((0, 0), 1)) input := by
  exact (hanchor.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (((0, 0), 1) : (ℝ × ℝ) × ℝ)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem partialTimeMFDeriv_continuousAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (anchor : (ℝ × ℝ) × ℝ → F)
    (input : (ℝ × ℝ) × ℝ)
    (hanchor :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, F) 2 anchor input) :
    ContinuousAt
      (fun current =>
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
          (fun nearby => anchor (current.1, nearby)) current.2 1)
      input := by
  let source :=
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
  let family : ((ℝ × ℝ) × ℝ) → ℝ → F :=
    fun current nearby => anchor (current.1, nearby)
  let timeMap : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun current => current.2
  let identityMap : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) := id
  let unitDirection : ((ℝ × ℝ) × ℝ) → ℝ := fun _ => 1
  have hfamily :
      ContMDiffAt (source.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) 2
        (Function.uncurry family) (input, timeMap input) := by
    have hmap :
        ContMDiffAt (source.prod 𝓘(ℝ, ℝ)) source 2
          (fun point : (((ℝ × ℝ) × ℝ) × ℝ) =>
            (point.1.1, point.2))
          (input, timeMap input) :=
      contMDiffAt_fst.fst.prodMk contMDiffAt_snd
    convert hanchor.comp (input, input.2) hmap using 1 <;> rfl
  have htime :
      ContMDiffAt source 𝓘(ℝ, ℝ) 1 timeMap input :=
    contMDiffAt_snd
  have hidentity :
      ContMDiffAt source source 1 identityMap input :=
    contMDiffAt_id
  have hunit :
      ContMDiffAt source 𝓘(ℝ, ℝ) 1 unitDirection input :=
    contMDiffAt_const
  have hderivative :=
    ContMDiffAt.mfderiv_apply
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F)) (J := source)
      family timeMap identityMap unitDirection
      hfamily htime hidentity hunit (by norm_num)
  have hcontinuous := hderivative.continuousAt
  set_option backward.isDefEq.respectTransparency false in
    rw [inTangentCoordinates_model_space] at hcontinuous
  convert hcontinuous using 1 <;> rfl

omit [CompleteSpace E] [Nonempty M] in
theorem coefficientFieldVariationVelocity_eq_fixedLocal
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (anchor : ℝ) (coefficients : ℝ × ℝ) (time parameter : ℝ)
    (stateCenter : TangentBundle I M)
    (package :
      IntrinsicLocalFlowC2Package I M stateCenter anchor)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M))) :
    let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun input => ⟨curve input.2, field input.1 input.2⟩
    let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun input =>
        globalGeodesicOrbit
          (I := I) (M := M) (statePath input) anchor
    let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
      fun input =>
        extChartAt I.tangent stateCenter (anchorState input)
    let direction :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
        (fun nearby => anchorCoordinate (coefficients, nearby)) time 1
    let radial :=
      geodesic
        (I := I) (M := M) (curve time) (field coefficients time)
    let localState :=
      chartLocalFlowVariationState
        (I := I) (M := M) stateCenter.1 radial
          package.coordinatePackage
          (anchorCoordinate (coefficients, time)) direction
    anchorState (coefficients, time) ∈ package.stateDomain →
      parameter ∈ Ioo
        (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) →
      fieldGeodesicVariationVelocity
          (I := I) (M := M) curve (field coefficients) time parameter =
        localState.position parameter := by
  dsimp only
  let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun input => ⟨curve input.2, field input.1 input.2⟩
  let evaluationState : TangentBundle I M :=
    statePath (coefficients, time)
  let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun input =>
      globalGeodesicOrbit
        (I := I) (M := M) (statePath input) anchor
  let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
    fun input =>
      extChartAt I.tangent stateCenter (anchorState input)
  let initial := anchorCoordinate (coefficients, time)
  let direction :=
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
      (fun nearby => anchorCoordinate (coefficients, nearby)) time 1
  let radial :=
    geodesic
      (I := I) (M := M) (curve time) (field coefficients time)
  let localState :=
    chartLocalFlowVariationState
      (I := I) (M := M) stateCenter.1 radial
        package.coordinatePackage initial direction
  intro hanchorMem hparameter
  have hanchorSmooth :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2 anchorState (coefficients, time) :=
    (globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) evaluationState anchor).comp
        (coefficients, time) (hstate (coefficients, time))
  have hline :
      ContMDiffAt 𝓘(ℝ, ℝ)
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 2
        (fun nearby => (coefficients, nearby)) time :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hstateLine :
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
        (fun nearby => statePath (coefficients, nearby)) time :=
    (hstate (coefficients, time)).comp time hline
  have hanchorLine :
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
        (fun nearby => anchorState (coefficients, nearby)) time :=
    hanchorSmooth.comp time hline
  have hnear : ∀ᶠ nearby in 𝓝 time,
      anchorState (coefficients, nearby) ∈ package.stateDomain :=
    hanchorLine.continuousAt.preimage_mem_nhds
      (package.stateDomain_open.mem_nhds hanchorMem)
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    hanchorMem.2
  have hstateEq (nearby : ℝ)
      (hnearby :
        anchorState (coefficients, nearby) ∈ package.stateDomain) :
      globalGeodesicOrbit
          (I := I) (M := M)
          (statePath (coefficients, nearby)) parameter =
        package.flow
          (anchorState (coefficients, nearby)) parameter :=
    package.globalGeodesicOrbit_eq_anchored_flow hnearby hparameter
  have hcoordinateGerm :
      (fun nearby =>
        extChartAt I stateCenter.1
          (fieldGeodesicVariation
            (I := I) (M := M) curve
              (field coefficients) parameter nearby)) =ᶠ[𝓝 time]
      (fun nearby =>
        (package.coordinatePackage.jointFlow
          (anchorCoordinate (coefficients, nearby), parameter)).1) := by
    filter_upwards [hnear] with nearby hnearby
    have hstateEqNearby := hstateEq nearby hnearby
    have hchart :=
      package.extChartAt_flow hnearby (time := parameter)
    rw [← hstateEqNearby] at hchart
    exact congrArg Prod.fst hchart
  have hstateAt := hstateEq time hanchorMem
  have hstateSource :
      globalGeodesicOrbit
          (I := I) (M := M) evaluationState parameter ∈
        (extChartAt I.tangent stateCenter).source := by
    rw [hstateAt]
    exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
      hanchorMem (Ioo_subset_Icc_self hparameter)
  have hstateChart :
      globalGeodesicOrbit
          (I := I) (M := M) evaluationState parameter ∈
        (chartAt (ModelProd H E) stateCenter).source := by
    simpa only [extChartAt_source] using hstateSource
  have hbaseChart :=
    (TangentBundle.mem_chart_source_iff
      (globalGeodesicOrbit
        (I := I) (M := M) evaluationState parameter)
      stateCenter).mp hstateChart
  have hsource :
      fieldGeodesicVariation
          (I := I) (M := M) curve
            (field coefficients) parameter time ∈
        (extChartAt I stateCenter.1).source := by
    simpa only [fieldGeodesicVariation, geodesic, evaluationState,
      statePath, extChartAt_source] using hbaseChart
  have hflowDerivative :
      HasFDerivAt
        (fun nearby =>
          package.coordinatePackage.jointFlow (nearby, parameter))
        (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
          I M stateCenter.1 initial parameter)
        initial :=
    package.coordinatePackage.toChartLocalFlowPackage
      |>.jointFlow_initial_hasFDerivAt
        I M stateCenter.1 initial hinitial
          (⟨parameter, hparameter⟩ : Ioo
            (anchor - package.coordinatePackage.variation.ε)
            (anchor + package.coordinatePackage.variation.ε))
  have hanchorLineSmooth :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E) 2
        (fun nearby => anchorCoordinate (coefficients, nearby)) time := by
    have hchart :
        ContMDiffAt I.tangent 𝓘(ℝ, E × E) 2
          (extChartAt I.tangent stateCenter)
          (anchorState (coefficients, time)) :=
      contMDiffAt_extChartAt'
        (by simpa only [extChartAt_source] using hanchorMem.1)
    exact hchart.comp time hanchorLine
  have hanchorLineDifferentiable :
      DifferentiableAt ℝ
        (fun nearby => anchorCoordinate (coefficients, nearby)) time :=
    hanchorLineSmooth.contDiffAt.differentiableAt (by norm_num)
  have hlineDerivative :
      HasDerivAt
        (fun nearby => anchorCoordinate (coefficients, nearby))
        direction time := by
    exact hanchorLineDifferentiable.hasDerivAt.congr_deriv
      (mfderiv_modelWithCornersSelf_apply_one
        (fun nearby => anchorCoordinate (coefficients, nearby)) time).symm
  have hcomposed :=
    hflowDerivative.comp_hasDerivAt time hlineDerivative
  have hpositionDerivative :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
      |>.comp_hasDerivAt time hcomposed
  have hpositionDerivative' :
      HasDerivAt
        (fun nearby =>
          (package.coordinatePackage.jointFlow
            (anchorCoordinate (coefficients, nearby), parameter)).1)
        (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
          I M stateCenter.1 initial parameter direction).1 time := by
    exact hpositionDerivative.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv rfl
  have hcoordinateDerivative :
      deriv
          (fun nearby =>
            extChartAt I stateCenter.1
              (fieldGeodesicVariation
                (I := I) (M := M) curve
                  (field coefficients) parameter nearby))
          time =
        (package.coordinatePackage.toChartLocalFlowPackage.initialVariationAt
          I M stateCenter.1 initial parameter direction).1 := by
    rw [hcoordinateGerm.deriv_eq, hpositionDerivative'.deriv]
  have hpositionDifferentiable :
      DifferentiableAt ℝ
        (curveCoordinate (I := I) stateCenter.1
          (fun nearby =>
            fieldGeodesicVariation
              (I := I) (M := M) curve
                (field coefficients) parameter nearby))
        time :=
    hcoordinateGerm.differentiableAt_iff.mpr
      hpositionDerivative'.differentiableAt
  have hvariationSmooth :
      ContMDiffAt 𝓘(ℝ, ℝ) I 2
        (fun nearby =>
          fieldGeodesicVariation
            (I := I) (M := M) curve
              (field coefficients) parameter nearby)
        time := by
    have hinput :
        ContMDiffAt 𝓘(ℝ, ℝ)
          (I.tangent.prod 𝓘(ℝ, ℝ)) 2
          (fun nearby =>
            (statePath (coefficients, nearby), parameter)) time :=
      hstateLine.prodMk contMDiffAt_const
    have hflow :=
      (globalGeodesicFlow_contMDiffAt_two
        (I := I) (M := M) evaluationState parameter).comp time hinput
    have hbase :=
      (Bundle.contMDiffAt_proj
        (n := 2) (TangentSpace I)).comp time hflow
    simpa only [fieldGeodesicVariation, geodesic,
      globalGeodesicFlow, statePath, Function.comp_def] using hbase
  unfold fieldGeodesicVariationVelocity
  rw [curveVelocity_eq_modelToTangent_of_continuousAt
    (I := I) stateCenter.1
      (fun nearby =>
        fieldGeodesicVariation
          (I := I) (M := M) curve
            (field coefficients) parameter nearby)
      time hvariationSmooth.continuousAt hsource
        hpositionDifferentiable]
  change
    Submission.GeodesicODE.modelToTangent I stateCenter.1
        (geodesic
          (I := I) (M := M)
            (curve time) (field coefficients time) parameter)
        (deriv
          (fun nearby =>
            extChartAt I stateCenter.1
              (fieldGeodesicVariation
                (I := I) (M := M) curve
                  (field coefficients) parameter nearby))
          time) = _
  rw [hcoordinateDerivative]
  unfold chartLocalFlowVariationState
  rfl

theorem coefficientFieldVariation_local_coordinate_data
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (anchor : ℝ) (coefficients : ℝ × ℝ) (time parameter : ℝ)
    (stateCenter : TangentBundle I M)
    (package :
      IntrinsicLocalFlowC2Package I M stateCenter anchor)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M))) :
    let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun input => ⟨curve input.2, field input.1 input.2⟩
    let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun input =>
        globalGeodesicOrbit
          (I := I) (M := M) (statePath input) anchor
    let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
      fun input =>
        extChartAt I.tangent stateCenter (anchorState input)
    let direction : (ℝ × ℝ) × ℝ → E × E :=
      fun input =>
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
          (fun nearby => anchorCoordinate (input.1, nearby)) input.2 1
    let radial :=
      geodesic
        (I := I) (M := M) (curve time) (field coefficients time)
    let variation :=
      fieldGeodesicVariationVelocity
        (I := I) (M := M) curve (field coefficients) time
    let orbit :=
      chartLocalFlowPathVariationOrbit
        (I := I) (M := M) stateCenter.1 package.coordinatePackage
          (fun nearby => anchorCoordinate (coefficients, nearby))
          (parameter, time)
    let coordinateState :=
      chartLocalFlowPathVariationCoordinateState
        (I := I) (M := M) stateCenter.1 package.coordinatePackage
          (fun nearby => anchorCoordinate (coefficients, nearby))
          (fun nearby => direction (coefficients, nearby))
          (parameter, time)
    anchorState (coefficients, time) ∈ package.stateDomain →
      parameter ∈ Ioo
        (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) →
      radial parameter ∈ (extChartAt I stateCenter.1).source ∧
        curveCoordinate (I := I) stateCenter.1 radial parameter = orbit.1 ∧
        variation parameter =
          Submission.GeodesicODE.modelToTangent I stateCenter.1
            (radial parameter) coordinateState.1 ∧
        curveVelocity (I := I) radial parameter =
          Submission.GeodesicODE.modelToTangent I stateCenter.1
            (radial parameter) orbit.2 ∧
        covariantDerivativeAlong
            (I := I) (M := M) radial variation parameter =
          Submission.GeodesicODE.modelToTangent I stateCenter.1
            (radial parameter) coordinateState.2 := by
  dsimp only
  let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun input => ⟨curve input.2, field input.1 input.2⟩
  let evaluationState : TangentBundle I M :=
    statePath (coefficients, time)
  let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun input =>
      globalGeodesicOrbit
        (I := I) (M := M) (statePath input) anchor
  let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
    fun input =>
      extChartAt I.tangent stateCenter (anchorState input)
  let direction : (ℝ × ℝ) × ℝ → E × E :=
    fun input =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
        (fun nearby => anchorCoordinate (input.1, nearby)) input.2 1
  let initial := anchorCoordinate (coefficients, time)
  let radial :=
    geodesic
      (I := I) (M := M) (curve time) (field coefficients time)
  let variation :=
    fieldGeodesicVariationVelocity
      (I := I) (M := M) curve (field coefficients) time
  let localState :=
    chartLocalFlowVariationState
      (I := I) (M := M) stateCenter.1 radial
        package.coordinatePackage initial (direction (coefficients, time))
  let times :=
    Ioo
      (anchor - package.coordinatePackage.variation.ε)
      (anchor + package.coordinatePackage.variation.ε)
  intro hanchorMem hparameter
  have hinitial : initial ∈ package.coordinatePackage.stateDomain :=
    hanchorMem.2
  have hstateEq (nearby : ℝ) (hnearby : nearby ∈ times) :
      globalGeodesicOrbit
          (I := I) (M := M) evaluationState nearby =
        package.flow (anchorState (coefficients, time)) nearby := by
    have hshift :=
      package.globalGeodesicOrbit_shift_eq_flow hanchorMem hnearby
    rw [← hshift]
    dsimp only [anchorState, evaluationState]
    rw [globalGeodesicOrbit_add]
    congr 1
    ring
  have hradial : Continuous radial :=
    geodesic_continuous
      (I := I) (M := M) (curve time) (field coefficients time)
  have hsource : ∀ nearby ∈ times,
      radial nearby ∈ (extChartAt I stateCenter.1).source := by
    intro nearby hnearby
    have hstateSource :
        globalGeodesicOrbit
            (I := I) (M := M) evaluationState nearby ∈
          (extChartAt I.tangent stateCenter).source := by
      rw [hstateEq nearby hnearby]
      exact package.toIntrinsicLocalFlowPackage.flow_mem_chartSource
        hanchorMem (Ioo_subset_Icc_self hnearby)
    have hstateChart :
        globalGeodesicOrbit
            (I := I) (M := M) evaluationState nearby ∈
          (chartAt (ModelProd H E) stateCenter).source := by
      simpa only [extChartAt_source] using hstateSource
    have hbaseChart :=
      (TangentBundle.mem_chart_source_iff
        (globalGeodesicOrbit
          (I := I) (M := M) evaluationState nearby)
        stateCenter).mp hstateChart
    simpa only [radial, geodesic, evaluationState, statePath,
      extChartAt_source] using hbaseChart
  have hcoordinate : ∀ nearby ∈ times,
      curveCoordinate (I := I) stateCenter.1 radial nearby =
        (package.coordinatePackage.jointFlow (initial, nearby)).1 := by
    intro nearby hnearby
    have hchart :=
      package.extChartAt_flow hanchorMem (time := nearby)
    rw [← hstateEq nearby hnearby] at hchart
    exact congrArg Prod.fst hchart
  have hdata :
      IsJacobiStateDataAt
        (I := I) (M := M) cov htor radial localState parameter := by
    exact chartLocalFlowVariationState_data_on
      (I := I) (M := M) cov htor hmet stateCenter.1 radial
        package.coordinatePackage initial hinitial
        (direction (coefficients, time)) hradial hsource hcoordinate
        parameter hparameter
  have heq (nearby : ℝ) (hnearby : nearby ∈ times) :
      variation nearby = localState.position nearby := by
    simpa only [statePath, anchorState, anchorCoordinate, direction,
      radial, variation, initial, localState, times] using
      coefficientFieldVariationVelocity_eq_fixedLocal
        (I := I) (M := M) curve field anchor coefficients time nearby
          stateCenter package hstate hanchorMem hnearby
  have hfieldGerm :
      variation =ᶠ[𝓝 parameter] localState.position := by
    filter_upwards [isOpen_Ioo.mem_nhds hparameter] with nearby hnearby
    exact heq nearby hnearby
  have hvariationDerivative :
      covariantDerivativeAlong
          (I := I) (M := M) radial variation parameter =
        localState.derivative parameter := by
    calc
      covariantDerivativeAlong
          (I := I) (M := M) radial variation parameter =
          covariantDerivativeAlong
            (I := I) (M := M) radial localState.position parameter :=
        covariantDerivativeAlong_congr_of_eventuallyEq
          (I := I) (M := M) radial variation localState.position
            parameter hfieldGerm
      _ = localState.derivative parameter := hdata.2.2.1
  have hradialVelocity :=
    chartLocalFlow_curveVelocity_eq_modelToTangent
      (I := I) (M := M) stateCenter.1 radial
        package.coordinatePackage.toChartLocalFlowPackage initial hinitial
        parameter hparameter hradial hsource hcoordinate
  have hvariationValue := heq parameter hparameter
  refine ⟨hsource parameter hparameter, hcoordinate parameter hparameter,
    ?_, ?_, ?_⟩
  · change variation parameter = localState.position parameter
    exact hvariationValue
  · change curveVelocity (I := I) radial parameter =
      Submission.GeodesicODE.modelToTangent I stateCenter.1
        (radial parameter)
        (package.coordinatePackage.jointFlow (initial, parameter)).2
    exact hradialVelocity
  · change covariantDerivativeAlong
        (I := I) (M := M) radial variation parameter =
      localState.derivative parameter
    exact hvariationDerivative

theorem coefficientFieldVariationEnergyData_eq_fixedLocal
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (anchor : ℝ) (coefficients : ℝ × ℝ) (time parameter : ℝ)
    (stateCenter : TangentBundle I M)
    (package :
      IntrinsicLocalFlowC2Package I M stateCenter anchor)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M))) :
    let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun input => ⟨curve input.2, field input.1 input.2⟩
    let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun input =>
        globalGeodesicOrbit
          (I := I) (M := M) (statePath input) anchor
    let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
      fun input =>
        extChartAt I.tangent stateCenter (anchorState input)
    let direction : (ℝ × ℝ) × ℝ → E × E :=
      fun input =>
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
          (fun nearby => anchorCoordinate (input.1, nearby)) input.2 1
    let input := ((coefficients, time), parameter)
    anchorState (coefficients, time) ∈ package.stateDomain →
      parameter ∈ Ioo
        (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) →
      fieldGeodesicVariationEnergyDensity
          (I := I) (M := M) curve (field coefficients) parameter time =
          chartLocalFlowPathVariationEnergyDensity
            (I := I) (M := M) stateCenter.1 package.coordinatePackage
              (fun nearby => anchorCoordinate (coefficients, nearby))
              (fun nearby => direction (coefficients, nearby))
              (input.2, input.1.2) ∧
        fieldGeodesicVariationEnergyFirstDerivative
          (I := I) (M := M) curve (field coefficients) parameter time =
          chartLocalFlowPathVariationEnergyFirstDerivative
            (I := I) (M := M) stateCenter.1 package.coordinatePackage
              (fun nearby => anchorCoordinate (coefficients, nearby))
              (fun nearby => direction (coefficients, nearby))
              (input.2, input.1.2) ∧
        fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve
            (field coefficients) parameter time =
          chartLocalFlowPathVariationEnergySecondDerivative
            (I := I) (M := M) stateCenter.1 package.coordinatePackage
              (fun nearby => anchorCoordinate (coefficients, nearby))
              (fun nearby => direction (coefficients, nearby))
              (input.2, input.1.2) := by
  dsimp only
  let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun input => ⟨curve input.2, field input.1 input.2⟩
  let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun input =>
      globalGeodesicOrbit
        (I := I) (M := M) (statePath input) anchor
  let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
    fun input =>
      extChartAt I.tangent stateCenter (anchorState input)
  let direction : (ℝ × ℝ) × ℝ → E × E :=
    fun input =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
        (fun nearby => anchorCoordinate (input.1, nearby)) input.2 1
  let radial :=
    geodesic
      (I := I) (M := M) (curve time) (field coefficients time)
  let variation :=
    fieldGeodesicVariationVelocity
      (I := I) (M := M) curve (field coefficients) time
  let orbit :=
    chartLocalFlowPathVariationOrbit
      (I := I) (M := M) stateCenter.1 package.coordinatePackage
        (fun nearby => anchorCoordinate (coefficients, nearby))
        (parameter, time)
  let coordinateState :=
    chartLocalFlowPathVariationCoordinateState
      (I := I) (M := M) stateCenter.1 package.coordinatePackage
        (fun nearby => anchorCoordinate (coefficients, nearby))
        (fun nearby => direction (coefficients, nearby))
        (parameter, time)
  intro hanchorMem hparameter
  have hvalues :=
    coefficientFieldVariation_local_coordinate_data
      (I := I) (M := M) cov htor hmet curve field anchor
        coefficients time parameter stateCenter package hstate
  have hvalues' :
      radial parameter ∈ (extChartAt I stateCenter.1).source ∧
        curveCoordinate (I := I) stateCenter.1 radial parameter = orbit.1 ∧
        variation parameter =
          Submission.GeodesicODE.modelToTangent I stateCenter.1
            (radial parameter) coordinateState.1 ∧
        curveVelocity (I := I) radial parameter =
          Submission.GeodesicODE.modelToTangent I stateCenter.1
            (radial parameter) orbit.2 ∧
        covariantDerivativeAlong
            (I := I) (M := M) radial variation parameter =
          Submission.GeodesicODE.modelToTangent I stateCenter.1
            (radial parameter) coordinateState.2 := by
    simpa only [statePath, anchorState, anchorCoordinate, direction,
      radial, variation, orbit, coordinateState] using
      hvalues hanchorMem hparameter
  rcases hvalues' with
    ⟨hsource, hposition, hvariation, hradial, hderivative⟩
  have hposition' :
      extChartAt I stateCenter.1 (radial parameter) = orbit.1 := by
    simpa only [curveCoordinate] using hposition
  refine ⟨?_, ?_, ?_⟩
  · change
      (2 : ℝ)⁻¹ * inner ℝ (variation parameter) (variation parameter) =
        (2 : ℝ)⁻¹ *
          Submission.GeodesicODE.coordMetric I M stateCenter.1 orbit.1
            coordinateState.1 coordinateState.1
    rw [hvariation,
      inner_modelToTangent_eq_coordMetric_inChart
        (I := I) (M := M) stateCenter.1 (radial parameter) hsource]
    rw [hposition']
  · change
      inner ℝ
          (covariantDerivativeAlong
            (I := I) (M := M) radial variation parameter)
          (variation parameter) =
        Submission.GeodesicODE.coordMetric I M stateCenter.1 orbit.1
          coordinateState.2 coordinateState.1
    rw [hderivative, hvariation,
      inner_modelToTangent_eq_coordMetric_inChart
        (I := I) (M := M) stateCenter.1 (radial parameter) hsource]
    rw [hposition']
  · have hcurvature :=
      coordinateCurvature_eq_curvatureAt_inChart
        (I := I) (M := M) cov htor hmet stateCenter.1
          (radial parameter) hsource orbit.2
          coordinateState.1 coordinateState.1
    change
      inner ℝ
          (covariantDerivativeAlong
            (I := I) (M := M) radial variation parameter)
          (covariantDerivativeAlong
            (I := I) (M := M) radial variation parameter) -
        inner ℝ
          (curvatureAt (I := I) cov htor (radial parameter)
            (curveVelocity (I := I) radial parameter)
            (variation parameter) (variation parameter))
          (curveVelocity (I := I) radial parameter) =
      Submission.GeodesicODE.coordMetric I M stateCenter.1 orbit.1
          coordinateState.2 coordinateState.2 -
        Submission.GeodesicODE.coordMetric I M stateCenter.1 orbit.1
          (coordinateCurvature
            (I := I) (M := M) stateCenter.1 orbit.1
              orbit.2 coordinateState.1 coordinateState.1)
          orbit.2
    rw [hderivative, hradial, hvariation, ← hcurvature,
      inner_modelToTangent_eq_coordMetric_inChart
        (I := I) (M := M) stateCenter.1 (radial parameter) hsource,
      inner_modelToTangent_eq_coordMetric_inChart
        (I := I) (M := M) stateCenter.1 (radial parameter) hsource]
    rw [hposition']

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem coefficientFieldVariationVelocityCoordinate_continuousAt
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M)))
    (input : ((ℝ × ℝ) × ℝ) × ℝ) :
    let center : (ℝ × ℝ) × ℝ := input.1
    let anchor : ℝ := input.2
    let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun point => ⟨curve point.2, field point.1 point.2⟩
    let initialState : TangentBundle I M := statePath center
    let current :=
      globalGeodesicOrbit (I := I) (M := M) initialState anchor
    let package :=
      intrinsicLocalFlowC2PackageAt
        (I := I) (M := M) current anchor
    let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
      fun point =>
        globalGeodesicOrbit
          (I := I) (M := M) (statePath point) anchor
    let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
      fun point =>
        extChartAt I.tangent current (anchorState point)
    let direction : (ℝ × ℝ) × ℝ → E × E :=
      fun point =>
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
          (fun nearby => anchorCoordinate (point.1, nearby)) point.2 1
    ContinuousAt
      (fun point =>
        (chartLocalFlowPathVariationCoordinateState
          (I := I) (M := M) current.1 package.coordinatePackage
            (fun nearby => anchorCoordinate (point.1.1, nearby))
            (fun nearby => direction (point.1.1, nearby))
            (point.2, point.1.2)).1) input := by
  dsimp only
  let center : (ℝ × ℝ) × ℝ := input.1
  let anchor : ℝ := input.2
  let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun point => ⟨curve point.2, field point.1 point.2⟩
  let initialState : TangentBundle I M := statePath center
  let current :=
    globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package :=
    intrinsicLocalFlowC2PackageAt
      (I := I) (M := M) current anchor
  let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun point =>
      globalGeodesicOrbit
        (I := I) (M := M) (statePath point) anchor
  let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
    fun point =>
      extChartAt I.tangent current (anchorState point)
  let direction : (ℝ × ℝ) × ℝ → E × E :=
    fun point =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
        (fun nearby => anchorCoordinate (point.1, nearby)) point.2 1
  have hanchorValue : anchorState center = current := rfl
  have hanchorSmooth :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2 anchorState center := by
    exact
      (globalGeodesicOrbit_fixedTime_contMDiffAt_two
        (I := I) (M := M) initialState anchor).comp center
          (hstate center)
  have hanchorCoordinate :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, E × E) 2 anchorCoordinate center := by
    have hchartAt :
        ContMDiffAt I.tangent 𝓘(ℝ, E × E) 2
          (extChartAt I.tangent current) (anchorState center) := by
      rw [hanchorValue]
      exact contMDiffAt_extChartAt
    exact hchartAt.comp center hanchorSmooth
  have hdirection : ContinuousAt direction center := by
    simpa only [direction] using
      partialTimeMFDeriv_continuousAt
        anchorCoordinate center hanchorCoordinate
  have hanchorMem :
      anchorState center ∈ package.stateDomain := by
    rw [hanchorValue]
    exact package.state₀_mem
  have hparameter :
      anchor ∈ Ioo
        (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) := by
    constructor <;>
      linarith [package.coordinatePackage.variation.ε_pos]
  have hlocal :=
    chartLocalFlowCoefficientVariationCoordinateState_continuousAt
      (I := I) (M := M) current.1
        package.coordinatePackage anchorCoordinate direction input
        hanchorCoordinate.continuousAt hdirection hanchorMem.2 hparameter
  simpa only [chartLocalFlowPathVariationCoordinateState,
    chartLocalFlowPathVariationOrbit] using hlocal.2.fst

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem PeriodicStrictShorteningConnectorLimitData.variedVelocityState_tendsto
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period data
        hperiod hstate hstatePeriodic hhalf) :
    Tendsto
      (fun index =>
        let farthest :=
          data.farthestData hperiod hstate hstatePeriodic hhalf index
        let shortening :=
          data.shortening hperiod hstate hstatePeriodic index
        (⟨shortening.varied farthest.time,
          curveVelocity (I := I) shortening.varied farthest.time⟩ :
            TangentBundle I M))
      limit.limitFilter
      (𝓝 (⟨curve limit.time,
        curveVelocity (I := I) curve limit.time⟩ : TangentBundle I M)) := by
  let coefficients : ℝ × ℝ := (0, 0)
  let fieldFamily : (ℝ × ℝ) → FieldAlong (I := I) curve := fun _ => field
  let center : (ℝ × ℝ) × ℝ := (coefficients, limit.time)
  let input : ((ℝ × ℝ) × ℝ) × ℝ := (center, 0)
  let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun point => ⟨curve point.2, fieldFamily point.1 point.2⟩
  let initialState : TangentBundle I M := statePath center
  let current :=
    globalGeodesicOrbit (I := I) (M := M) initialState 0
  let package :=
    intrinsicLocalFlowC2PackageAt (I := I) (M := M) current 0
  let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun point =>
      globalGeodesicOrbit (I := I) (M := M) (statePath point) 0
  let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
    fun point => extChartAt I.tangent current (anchorState point)
  let direction : (ℝ × ℝ) × ℝ → E × E :=
    fun point =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
        (fun nearby => anchorCoordinate (point.1, nearby)) point.2 1
  let coordinate : (((ℝ × ℝ) × ℝ) × ℝ) → E := fun point =>
    (chartLocalFlowPathVariationCoordinateState
      (I := I) (M := M) current.1 package.coordinatePackage
        (fun nearby => anchorCoordinate (point.1.1, nearby))
        (fun nearby => direction (point.1.1, nearby))
        (point.2, point.1.2)).1
  let farthest := fun index =>
    data.farthestData hperiod hstate hstatePeriodic hhalf index
  let sequenceInput : ℕ → ((ℝ × ℝ) × ℝ) × ℝ := fun index =>
    ((coefficients, (farthest index).time), data.parameter index)
  have hstateFamily :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2 statePath := by
    change ContMDiff
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      I.tangent 2
      ((fun current => (⟨curve current, field current⟩ :
        TangentBundle I M)) ∘ Prod.snd)
    exact hstate.comp contMDiff_snd
  have htime :
      Tendsto (fun index => (farthest index).time)
        limit.limitFilter (𝓝 limit.time) := by
    have hpoints := limit.points_tendsto
    rw [nhds_prod_eq] at hpoints
    simpa only [farthest] using hpoints.fst
  have hinput :
      Tendsto sequenceInput limit.limitFilter (𝓝 input) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact
      (tendsto_const_nhds.prodMk htime).prodMk limit.parameter_tendsto
  have hcoordinateContinuous : ContinuousAt coordinate input := by
    simpa only [coordinate, input, center, statePath, initialState, current,
      package, anchorState, anchorCoordinate, direction] using
      coefficientFieldVariationVelocityCoordinate_continuousAt
        (I := I) (M := M) curve fieldFamily hstateFamily input
  have hcoordinate :
      Tendsto (fun index => coordinate (sequenceInput index))
        limit.limitFilter (𝓝 (coordinate input)) :=
    hcoordinateContinuous.tendsto.comp hinput
  have hvariation :
      Tendsto
        (fun index =>
          fieldGeodesicVariation
            (I := I) (M := M) curve field
              (data.parameter index) (farthest index).time)
        limit.limitFilter (𝓝 (curve limit.time)) := by
    have hvariationContinuous :=
      (fieldGeodesicVariation_joint_contMDiff_two
        (I := I) (M := M) curve field hstate).continuous
    have hvariationInput :
        Tendsto
          (fun index => (data.parameter index, (farthest index).time))
          limit.limitFilter (𝓝 (0, limit.time)) := by
      rw [nhds_prod_eq]
      exact limit.parameter_tendsto.prodMk htime
    simpa only [Function.comp_def, fieldGeodesicVariation_zero] using
      (hvariationContinuous.tendsto (0, limit.time)).comp hvariationInput
  have hcurrent : current = initialState :=
    globalGeodesicOrbit_initial (I := I) (M := M) initialState
  have hcurrentBase : current.1 = curve limit.time := by
    rw [hcurrent]
  have hbaseSet :
      curve limit.time ∈
        (trivializationAt E (TangentSpace I) current.1).baseSet := by
    rw [hcurrentBase]
    exact mem_baseSet_trivializationAt E (TangentSpace I) (curve limit.time)
  have hreconstructed :
      Tendsto
        (fun index =>
          (⟨fieldGeodesicVariation
              (I := I) (M := M) curve field
                (data.parameter index) (farthest index).time,
            Submission.GeodesicODE.modelToTangent I current.1
              (fieldGeodesicVariation
                (I := I) (M := M) curve field
                  (data.parameter index) (farthest index).time)
              (coordinate (sequenceInput index))⟩ :
            TangentBundle I M))
        limit.limitFilter
        (𝓝 (⟨curve limit.time,
          Submission.GeodesicODE.modelToTangent I current.1
            (curve limit.time) (coordinate input)⟩ :
          TangentBundle I M)) := by
    exact
      (modelToTangent_total_continuousAt
        (I := I) (M := M) current.1 (curve limit.time)
          (coordinate input) hbaseSet).tendsto.comp
        (by
          rw [nhds_prod_eq]
          exact hvariation.prodMk hcoordinate)
  have hanchorValue : anchorState center = current := by
    rfl
  have hanchorSmooth :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2 anchorState center := by
    exact
      (globalGeodesicOrbit_fixedTime_contMDiffAt_two
        (I := I) (M := M) initialState 0).comp center
          (hstateFamily center)
  have hanchorMem : anchorState center ∈ package.stateDomain := by
    rw [hanchorValue]
    exact package.state₀_mem
  have hparameterMem :
      (0 : ℝ) ∈ Ioo
        (0 - package.coordinatePackage.variation.ε)
        (0 + package.coordinatePackage.variation.ε) := by
    constructor <;>
      linarith [package.coordinatePackage.variation.ε_pos]
  have hanchorNear :
      ∀ᶠ point in 𝓝 center, anchorState point ∈ package.stateDomain :=
    hanchorSmooth.continuousAt.preimage_mem_nhds
      (package.stateDomain_open.mem_nhds hanchorMem)
  have hparameterNear :
      ∀ᶠ parameter in 𝓝 (0 : ℝ),
        parameter ∈ Ioo
          (0 - package.coordinatePackage.variation.ε)
          (0 + package.coordinatePackage.variation.ε) :=
    isOpen_Ioo.mem_nhds hparameterMem
  have hconditions :
      ∀ᶠ index in limit.limitFilter,
        anchorState (coefficients, (farthest index).time) ∈
            package.stateDomain ∧
          data.parameter index ∈ Ioo
            (0 - package.coordinatePackage.variation.ε)
            (0 + package.coordinatePackage.variation.ε) := by
    have hanchorSequence :
        Tendsto
          (fun index => (coefficients, (farthest index).time))
          limit.limitFilter (𝓝 center) := by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk htime
    exact
      (hanchorSequence.eventually hanchorNear).and
        (limit.parameter_tendsto.eventually hparameterNear)
  have heqSequence :
      ∀ᶠ index in limit.limitFilter,
        fieldGeodesicVariationVelocity
            (I := I) (M := M) curve field
              (farthest index).time (data.parameter index) =
          Submission.GeodesicODE.modelToTangent I current.1
            (fieldGeodesicVariation
              (I := I) (M := M) curve field
                (data.parameter index) (farthest index).time)
            (coordinate (sequenceInput index)) := by
    filter_upwards [hconditions] with index hindex
    simpa only [fieldFamily, coefficients, sequenceInput, coordinate,
      center, input, statePath, initialState, current, package, anchorState,
      anchorCoordinate, direction, chartLocalFlowVariationState,
      chartLocalFlowPathVariationCoordinateState,
      chartLocalFlowPathVariationOrbit, fieldGeodesicVariation] using
      coefficientFieldVariationVelocity_eq_fixedLocal
        (I := I) (M := M) curve fieldFamily 0 coefficients
          (farthest index).time (data.parameter index)
          current package hstateFamily hindex.1 hindex.2
  have hcenterVelocity :
      curveVelocity (I := I) curve limit.time =
        Submission.GeodesicODE.modelToTangent I current.1
          (curve limit.time) (coordinate input) := by
    let nativePoint :=
      geodesic (I := I) (M := M)
        (curve limit.time) (field limit.time) 0
    let nativeVelocity : TangentSpace I nativePoint :=
      Submission.GeodesicODE.modelToTangent I current.1
        nativePoint (coordinate input)
    let targetVelocity : TangentSpace I (curve limit.time) :=
      Submission.GeodesicODE.modelToTangent I current.1
        (curve limit.time) (coordinate input)
    have hlocal :=
      coefficientFieldVariationVelocity_eq_fixedLocal
        (I := I) (M := M) curve fieldFamily 0 coefficients
          limit.time 0 current package hstateFamily hanchorMem hparameterMem
    have hgeodesicInitial : nativePoint = curve limit.time := by
      dsimp only [nativePoint]
      exact geodesic_initial
        (I := I) (M := M) (curve limit.time) (field limit.time)
    have hlocalNative :
        curveVelocity (I := I) curve limit.time ≍ nativeVelocity := by
      rw [← hgeodesicInitial]
      simpa only [fieldFamily, coefficients, input, center, coordinate,
        statePath, initialState, current, package, anchorState,
        anchorCoordinate, direction,
        chartLocalFlowVariationState,
        chartLocalFlowPathVariationCoordinateState,
        chartLocalFlowPathVariationOrbit,
        fieldGeodesicVariation, fieldGeodesicVariation_zero,
        fieldGeodesicVariationVelocity_zero, nativePoint, nativeVelocity] using
        (heq_of_eq hlocal)
    have modelToTangent_transport :
        ∀ {firstPoint lastPoint : M}
          (hpoint : firstPoint = lastPoint) (vector : E),
          Submission.GeodesicODE.modelToTangent I current.1
              firstPoint vector ≍
            Submission.GeodesicODE.modelToTangent I current.1
              lastPoint vector := by
      intro firstPoint lastPoint hpoint vector
      subst lastPoint
      rfl
    have hvelocityHeq : nativeVelocity ≍ targetVelocity := by
      dsimp only [nativeVelocity, targetVelocity]
      exact modelToTangent_transport hgeodesicInitial (coordinate input)
    have hnativeTarget :
        (⟨nativePoint, nativeVelocity⟩ : TangentBundle I M) =
          (⟨curve limit.time, targetVelocity⟩ : TangentBundle I M) :=
      Bundle.TotalSpace.ext hgeodesicInitial hvelocityHeq
    have hcurveNative :
        (⟨curve limit.time, curveVelocity (I := I) curve limit.time⟩ :
            TangentBundle I M) =
          (⟨nativePoint, nativeVelocity⟩ : TangentBundle I M) :=
      Bundle.TotalSpace.ext hgeodesicInitial.symm hlocalNative
    have hstates := hcurveNative.trans hnativeTarget
    exact eq_of_heq (Bundle.TotalSpace.mk.inj hstates).2
  have hactual :
      Tendsto
        (fun index =>
          let farthest := farthest index
          (⟨fieldGeodesicVariation
              (I := I) (M := M) curve field
                (data.parameter index) farthest.time,
            fieldGeodesicVariationVelocity
              (I := I) (M := M) curve field
                farthest.time (data.parameter index)⟩ :
            TangentBundle I M))
        limit.limitFilter
        (𝓝 (⟨curve limit.time,
          curveVelocity (I := I) curve limit.time⟩ :
            TangentBundle I M)) := by
    have hreconstructedActual :
        Tendsto
          (fun index =>
            (⟨fieldGeodesicVariation
                (I := I) (M := M) curve field
                  (data.parameter index) (farthest index).time,
              fieldGeodesicVariationVelocity
                (I := I) (M := M) curve field
                  (farthest index).time (data.parameter index)⟩ :
              TangentBundle I M))
          limit.limitFilter
          (𝓝 (⟨curve limit.time,
            Submission.GeodesicODE.modelToTangent I current.1
              (curve limit.time) (coordinate input)⟩ :
            TangentBundle I M)) := by
      exact hreconstructed.congr'
        (heqSequence.mono fun index hindex => by
          exact congrArg
            (fun velocity =>
              (⟨fieldGeodesicVariation
                  (I := I) (M := M) curve field
                    (data.parameter index) (farthest index).time,
                velocity⟩ : TangentBundle I M))
            hindex.symm)
    have htarget :
        (⟨curve limit.time,
          Submission.GeodesicODE.modelToTangent I current.1
            (curve limit.time) (coordinate input)⟩ :
            TangentBundle I M) =
          ⟨curve limit.time, curveVelocity (I := I) curve limit.time⟩ := by
      exact congrArg
        (fun velocity =>
          (⟨curve limit.time, velocity⟩ : TangentBundle I M))
        hcenterVelocity.symm
    rw [← htarget]
    exact hreconstructedActual
  refine hactual.congr' (Filter.Eventually.of_forall fun index => ?_)
  let shortening :=
    data.shortening hperiod hstate hstatePeriodic index
  let currentFarthest := farthest index
  have hvaried :=
    PeriodicStrictShorteningSequenceData.shortening_varied
      data hperiod hstate hstatePeriodic index
  exact
    (congrArg
      (fun varied : ℝ → M =>
        (⟨varied currentFarthest.time,
          curveVelocity (I := I) varied currentFarthest.time⟩ :
          TangentBundle I M))
      hvaried).symm

set_option maxHeartbeats 1000000 in
theorem PeriodicStrictShorteningConnectorLimitData.connector_inner_curveVelocity_eq_zero
    {curve : ℝ → M} {field : FieldAlong (I := I) curve}
    {period : ℝ}
    {data : PeriodicStrictShorteningSequenceData
      (I := I) (M := M) curve field period}
    {hperiod : 0 < period}
    {hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))}
    {hstatePeriodic :
      (⟨curve period, field period⟩ : TangentBundle I M) =
        (⟨curve 0, field 0⟩ : TangentBundle I M)}
    {hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M)}
    (limit : PeriodicStrictShorteningConnectorLimitData
      (I := I) (M := M) curve field period data
        hperiod hstate hstatePeriodic hhalf)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hperiodPi : period < Real.pi)
    (hvariedSmooth :
      ∀ index,
        ContMDiff 𝓘(ℝ, ℝ) I 2
          (data.shortening hperiod hstate hstatePeriodic index).varied)
    (hdistancePos :
      ∀ᶠ index in limit.limitFilter,
        0 <
          dist
            ((data.shortening hperiod hstate hstatePeriodic index).varied 0)
            ((data.shortening hperiod hstate hstatePeriodic index).varied
              (data.farthestData
                hperiod hstate hstatePeriodic hhalf index).time)) :
    inner ℝ limit.state.2
        (limit.base.symm ▸ curveVelocity (I := I) curve limit.time) =
      0 := by
  let farthest := fun index =>
    data.farthestData hperiod hstate hstatePeriodic hhalf index
  let frame : ℕ → TangentTwoFrame (I := I) (M := M) := fun index =>
    let current := farthest index
    let shortening :=
      data.shortening hperiod hstate hstatePeriodic index
    ⟨shortening.varied current.time,
      (current.connector.base ▸ current.connector.tangentState.2,
        curveVelocity (I := I) shortening.varied current.time)⟩
  let limitFrame : TangentTwoFrame (I := I) (M := M) :=
    ⟨curve limit.time,
      (limit.base ▸ limit.state.2,
        curveVelocity (I := I) curve limit.time)⟩
  have hconnector :
      Tendsto
        (fun index => (farthest index).connector.tangentState)
        limit.limitFilter (𝓝 limit.state) := by
    have hpoints := limit.points_tendsto
    rw [nhds_prod_eq] at hpoints
    simpa only [farthest] using hpoints.snd
  have hvelocity :=
    limit.variedVelocityState_tendsto
  have hfirstSource (index : ℕ) :
      (⟨(frame index).1, (frame index).2.1⟩ : TangentBundle I M) =
        (farthest index).connector.tangentState := by
    dsimp only [frame]
    let current := farthest index
    let shortening :=
      data.shortening hperiod hstate hstatePeriodic index
    change
      (⟨shortening.varied current.time,
        current.connector.base ▸ current.connector.tangentState.2⟩ :
          TangentBundle I M) =
        current.connector.tangentState
    have transport_total
        (p q : M) (hpq : p = q) (vector : TangentSpace I p) :
        (⟨q, hpq ▸ vector⟩ : TangentBundle I M) =
          (⟨p, vector⟩ : TangentBundle I M) := by
      cases hpq
      rfl
    exact
      transport_total current.connector.tangentState.1
        (shortening.varied current.time)
        current.connector.base current.connector.tangentState.2
  have hfirstTarget :
      (⟨limitFrame.1, limitFrame.2.1⟩ : TangentBundle I M) =
        limit.state := by
    dsimp only [limitFrame]
    apply Bundle.TotalSpace.ext limit.base.symm
    exact eqRec_heq limit.base limit.state.2
  have hfirst :
      Tendsto
        (fun index =>
          (⟨(frame index).1, (frame index).2.1⟩ : TangentBundle I M))
        limit.limitFilter
        (𝓝 (⟨limitFrame.1, limitFrame.2.1⟩ : TangentBundle I M)) := by
    rw [hfirstTarget]
    exact
      hconnector.congr'
        (Eventually.of_forall fun index => (hfirstSource index).symm)
  have hsecond :
      Tendsto
        (fun index =>
          (⟨(frame index).1, (frame index).2.2⟩ : TangentBundle I M))
        limit.limitFilter
        (𝓝 (⟨limitFrame.1, limitFrame.2.2⟩ : TangentBundle I M)) := by
    simpa only [frame, limitFrame] using hvelocity
  have hdiag :
      Tendsto
        ((fun current : TangentTwoFrame (I := I) (M := M) =>
          ((⟨current.1, current.2.1⟩ : TangentBundle I M),
            (⟨current.1, current.2.2⟩ : TangentBundle I M))) ∘ frame)
        limit.limitFilter
        (𝓝
          ((⟨limitFrame.1, limitFrame.2.1⟩ : TangentBundle I M),
            (⟨limitFrame.1, limitFrame.2.2⟩ : TangentBundle I M))) := by
    rw [nhds_prod_eq]
    exact hfirst.prodMk hsecond
  have hframe :
      Tendsto frame limit.limitFilter (𝓝 limitFrame) := by
    exact
      (FiberBundle.Prod.isInducing_diag E
        (fun x : M => TangentSpace I x)
        E (fun x : M => TangentSpace I x)).tendsto_nhds_iff.2 hdiag
  let pairing : TangentTwoFrame (I := I) (M := M) → ℝ :=
    fun current => inner ℝ current.2.1 current.2.2
  letI : IsContinuousRiemannianBundle E
      (fun x : M => TangentSpace I x) :=
    isContinuousRiemannianBundle_of_contMDiff
  have hpairingContinuous : Continuous pairing := by
    exact
      (tangentTwoFrame_first_continuous (I := I) (M := M)).inner_bundle
        (tangentTwoFrame_second_continuous (I := I) (M := M))
  have hpairingLimit :
      Tendsto (pairing ∘ frame) limit.limitFilter
        (𝓝 (pairing limitFrame)) :=
    (hpairingContinuous.tendsto limitFrame).comp hframe
  have hpairingZero :
      Tendsto (pairing ∘ frame) limit.limitFilter (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdistancePos] with index hindex
    dsimp only [Function.comp_apply, pairing, frame]
    exact
      (PeriodicStrictShorteningFarthestData.connector_inner_curveVelocity_eq_zero
        (data.shortening hperiod hstate hstatePeriodic index)
        (farthest index)
        cov htor hmet hpinch hperiod hperiodPi
        (hvariedSmooth index) hhalf hindex).symm
  letI : NeBot (limit.limitFilter : Filter ℕ) := limit.limitFilter.neBot
  have hzero : pairing limitFrame = 0 :=
    tendsto_nhds_unique hpairingLimit hpairingZero
  have transport_inner_one
      (p q : M) (hpq : p = q)
      (first : TangentSpace I p) (second : TangentSpace I q) :
      inner ℝ (hpq ▸ first) second =
        inner ℝ first (hpq.symm ▸ second) := by
    cases hpq
    rfl
  have htransport :=
    transport_inner_one limit.state.1 (curve limit.time) limit.base
      limit.state.2 (curveVelocity (I := I) curve limit.time)
  exact htransport ▸ hzero

set_option maxHeartbeats 2000000 in
theorem false_of_minimalCutPeriodicLoopData_of_periodicUnitNormal_same
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt : cutTimeState (I := I) (M := M) state < Real.pi / 2)
    (loop : MinimalCutPeriodicLoopData (I := I) (M := M) state)
    (normal : PeriodicUnitNormalData (I := I) (M := M) state loop)
    (hsame :
      normal.curve_periodic ▸ normal.parallel
          (2 * cutTimeState (I := I) (M := M) state) =
        normal.parallel 0) :
    False := by
  let radius := cutTimeState (I := I) (M := M) state
  let period := 2 * radius
  let curve := geodesic (I := I) (M := M) state.1 state.2
  have hradius : 0 < radius := loop.radius_pos
  have hperiod : 0 < period := mul_pos (by norm_num) hradius
  have hperiodPi : period < Real.pi := by
    dsimp only [period, radius]
    linarith
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) state.1 state.2
  have hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve :=
    geodesic_contMDiff_two (I := I) (M := M) state.1 state.2
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) state.1 state.2
  have hfieldState : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun time =>
        (⟨curve time, normal.parallel time⟩ : TangentBundle I M)) :=
    parallelFieldTangentState_contMDiff_two
      (I := I) (M := M) curve normal.parallel
        hcurveSmooth hcurve hposition normal.isParallel
  have htotalPeriodic :
      (⟨curve period, normal.parallel period⟩ : TangentBundle I M) =
        (⟨curve 0, normal.parallel 0⟩ : TangentBundle I M) := by
    have hfieldHEq :
        normal.parallel period ≍
          normal.curve_periodic ▸ normal.parallel period :=
      (eqRec_heq normal.curve_periodic (normal.parallel period)).symm
    exact Bundle.TotalSpace.ext normal.curve_periodic
      (hfieldHEq.trans (heq_of_eq hsame))
  have hhalf :
      period / 2 = globalInjectivityRadius (I := I) (M := M) := by
    rw [globalInjectivityRadius_eq_cutTimeState_of_isMinOn
      (I := I) (M := M) state hstate hminimal]
    dsimp only [period, radius]
    ring
  have hsectional :
      ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
        1 ≤ sectionalCurvature (I := I) cov htor frame := by
    intro frame
    exact
      (sectionalCurvature_quarterPinched
        (I := I) (M := M) cov htor hpinch frame).1.le
  obtain ⟨sequence⟩ :=
    periodicUnitNormal_nonempty_periodicStrictShorteningSequenceData_of_same
      (I := I) (M := M) normal hstate cov htor hmet hsectional hsame
  obtain ⟨limit⟩ :=
    sequence.nonempty_farthestConnectorLimitData
      (I := I) (M := M) hperiod hfieldState htotalPeriodic hhalf
  have htimeNorm :=
    limit.time_norm_eq_cutTime
      (I := I) (M := M) hstate loop rfl rfl
  obtain ⟨third⟩ :=
    limit.nonempty_reversedLimitConnectorData
      (I := I) (M := M) hstate loop rfl rfl
  let farthest := fun index =>
    sequence.farthestData hperiod hfieldState htotalPeriodic hhalf index
  have hconnector :
      Tendsto
        (fun index => (farthest index).connector.tangentState)
        limit.limitFilter (𝓝 limit.state) := by
    have hpoints := limit.points_tendsto
    rw [nhds_prod_eq] at hpoints
    simpa only [farthest] using hpoints.snd
  have hconnectorNorm :
      Tendsto
        (fun index => ‖(farthest index).connector.tangentState.2‖)
        limit.limitFilter (𝓝 ‖limit.state.2‖) :=
    ((tangentNorm_continuous (I := I) (M := M)).tendsto limit.state).comp
      hconnector
  have hdistancePos :
      ∀ᶠ index in limit.limitFilter,
        0 <
          dist
            ((sequence.shortening
              hperiod hfieldState htotalPeriodic index).varied 0)
            ((sequence.shortening
              hperiod hfieldState htotalPeriodic index).varied
                (farthest index).time) := by
    have heventually :
        ∀ᶠ index in limit.limitFilter,
          0 < ‖(farthest index).connector.tangentState.2‖ := by
      apply hconnectorNorm.eventually
      apply Ioi_mem_nhds
      rw [htimeNorm.2]
      exact hradius
    filter_upwards [heventually] with index hindex
    rw [(farthest index).connector.norm] at hindex
    exact hindex
  have hvariedSmooth :
      ∀ index,
        ContMDiff 𝓘(ℝ, ℝ) I 2
          (sequence.shortening
            hperiod hfieldState htotalPeriodic index).varied := by
    intro index
    rw [PeriodicStrictShorteningSequenceData.shortening_varied
      sequence hperiod hfieldState htotalPeriodic index]
    exact fieldGeodesicVariation_contMDiff_two
      (I := I) (M := M) curve normal.parallel hfieldState
        (sequence.parameter index)
  have horthRaw :=
    limit.connector_inner_curveVelocity_eq_zero
      (I := I) (M := M) cov htor hmet hpinch hperiodPi
        hvariedSmooth hdistancePos
  have hlimitBase : limit.state.1 = curve limit.time := by
    simpa only [curve] using limit.base
  have hlimitBaseProof : hlimitBase = limit.base :=
    Subsingleton.elim _ _
  have horth :
      inner ℝ (hlimitBase ▸ limit.state.2)
          (curveVelocity (I := I) curve limit.time) =
        0 := by
    have transport_inner_one
        (p q : M) (hpq : p = q)
        (first : TangentSpace I p) (second : TangentSpace I q) :
        inner ℝ (hpq ▸ first) second =
          inner ℝ first (hpq.symm ▸ second) := by
      cases hpq
      rfl
    exact
      (transport_inner_one limit.state.1 (curve limit.time) hlimitBase
        limit.state.2
        (curveVelocity (I := I) curve limit.time)).trans (by
          simpa only using horthRaw)
  have hvelocityNorm :
      ‖curveVelocity (I := I) curve limit.time‖ = 1 := by
    rw [show ‖curveVelocity (I := I) curve limit.time‖ = ‖state.2‖ by
      exact geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) state.1 state.2 limit.time]
    exact hstate
  have hconnectorNe :=
    ne_smul_of_inner_eq_zero
      (hlimitBase ▸ limit.state.2)
      (curveVelocity (I := I) curve limit.time)
      radius horth hvelocityNorm hradius
  obtain ⟨pair⟩ :=
    nonempty_minimalCutCanonicalPairData_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state hstate hminimal hcutLt
  let first : TangentSpace I state.1 := radius • state.2
  have hcurveRadiusEndpoint : curve radius = pair.endpoint := by
    simpa only [curve, radius, expMap_smul] using pair.first_endpoint
  have hcurveTimeEndpoint : curve limit.time = pair.endpoint :=
    (congrArg curve htimeNorm.1).trans hcurveRadiusEndpoint
  have hthirdEndpoint :
      expMap (I := I) (M := M) state.1 third.third = pair.endpoint :=
    third.endpoint.trans hcurveTimeEndpoint
  have hclassified :=
    equalRadiusExpMapVector_eq_first_or_second_of_minimal_cut_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch state hstate hminimal hcutLt
        pair.endpoint first pair.second third.third pair.first_norm
        pair.second_norm third.norm pair.first_endpoint pair.second_endpoint
        hthirdEndpoint pair.distinct
  let terminalState (tangent : TangentSpace I state.1) :
      TangentBundle I M :=
    ⟨geodesic (I := I) (M := M) state.1 tangent 1,
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) state.1 tangent) 1⟩
  let targetState : TangentBundle I M :=
    ⟨curve limit.time,
      radius • curveVelocity (I := I) curve limit.time⟩
  have hfirstState : terminalState first = targetState := by
    calc
      terminalState first =
          (⟨curve radius,
            radius • curveVelocity (I := I) curve radius⟩ :
              TangentBundle I M) := by
        have hscaled :=
          geodesic_scaled_tangentState_eq
            (I := I) (M := M) state.1 state.2 radius 1
        rw [one_mul] at hscaled
        simpa only [terminalState, first, curve] using hscaled
      _ = targetState := by
        exact congrArg
          (fun time =>
            (⟨curve time,
              radius • curveVelocity (I := I) curve time⟩ :
                TangentBundle I M))
          htimeNorm.1.symm
  rcases hclassified with hthirdFirst | hthirdSecond
  · have hthirdState : terminalState third.third = targetState := by
      rw [hthirdFirst]
      exact hfirstState
    have hthirdBase :
        geodesic (I := I) (M := M) state.1 third.third 1 =
          curve limit.time := by
      simpa only [curve, expMap] using third.endpoint
    have hthirdBaseProof : hthirdBase = third.endpoint :=
      Subsingleton.elim _ _
    have hterminal :
        hthirdBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 third.third) 1 =
          radius • curveVelocity (I := I) curve limit.time := by
      exact tangent_transport_eq_of_total_eq hthirdState hthirdBase
    have hthirdTerminal :
        hthirdBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 third.third) 1 =
          -(hlimitBase ▸ limit.state.2) := by
      rw [hthirdBaseProof, hlimitBaseProof]
      exact third.terminal_velocity
    have hparallel :
        -(hlimitBase ▸ limit.state.2) =
          radius • curveVelocity (I := I) curve limit.time :=
      hthirdTerminal.symm.trans hterminal
    apply hconnectorNe.2
    exact neg_eq_iff_eq_neg.mp hparallel
  · have hfirstBase :
        geodesic (I := I) (M := M) state.1 first 1 =
          pair.endpoint := by
      simpa only [terminalState, first, expMap] using pair.first_endpoint
    have hsecondBase :
        geodesic (I := I) (M := M) state.1 pair.second 1 =
          pair.endpoint := by
      simpa only [terminalState, expMap] using pair.second_endpoint
    have hfirstBaseProof : hfirstBase = pair.first_endpoint :=
      Subsingleton.elim _ _
    have hsecondBaseProof : hsecondBase = pair.second_endpoint :=
      Subsingleton.elim _ _
    have hfirstAtEndpoint :
        hfirstBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 first) 1 =
          hcurveTimeEndpoint ▸
            (radius • curveVelocity (I := I) curve limit.time) := by
      exact tangent_transport_eq_of_total_eq_to_common
        hfirstState hfirstBase hcurveTimeEndpoint
    have hopposition :=
      pair.terminal_opposition
        (I := I) (M := M) cov htor hmet hpinch state hstate hminimal hcutLt
    have hopposition' :
        hfirstBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 first) 1 =
          -(hsecondBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 pair.second) 1) := by
      rw [hfirstBaseProof, hsecondBaseProof]
      change
        ((pair.first_endpoint ▸
          curveVelocity (I := I)
            (geodesic (I := I) (M := M) state.1
              (cutTimeState (I := I) (M := M) state • state.2)) 1) :
            TangentSpace I pair.endpoint) =
          -((pair.second_endpoint ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 pair.second) 1) :
            TangentSpace I pair.endpoint)
      exact hopposition
    have hsecondAtEndpoint :
        hsecondBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 pair.second) 1 =
          hcurveTimeEndpoint ▸
            (-(radius • curveVelocity (I := I) curve limit.time)) := by
      have hsecondOpposite :
          hsecondBase ▸
              curveVelocity (I := I)
                (geodesic (I := I) (M := M) state.1 pair.second) 1 =
            -(hfirstBase ▸
              curveVelocity (I := I)
                (geodesic (I := I) (M := M) state.1 first) 1) := by
        have hneg := congrArg Neg.neg hopposition'
        simpa only [neg_neg] using hneg.symm
      have hnegativeFirstAtEndpoint :
          -(hfirstBase ▸
              curveVelocity (I := I)
                (geodesic (I := I) (M := M) state.1 first) 1) =
            -(hcurveTimeEndpoint ▸
              (radius • curveVelocity (I := I) curve limit.time)) :=
        congrArg Neg.neg hfirstAtEndpoint
      have transport_neg :
          ∀ {p q : M} (hpq : p = q)
            (vector : TangentSpace I p),
            hpq ▸ (-vector) = -(hpq ▸ vector) := by
        intro p q hpq vector
        subst q
        rfl
      have hnegativeTransport :
          -(hcurveTimeEndpoint ▸
              (radius • curveVelocity (I := I) curve limit.time)) =
            hcurveTimeEndpoint ▸
              (-(radius • curveVelocity (I := I) curve limit.time)) :=
        (transport_neg hcurveTimeEndpoint
          (radius • curveVelocity (I := I) curve limit.time)).symm
      exact
        hsecondOpposite.trans
          (hnegativeFirstAtEndpoint.trans hnegativeTransport)
    have hsecondState :
        terminalState pair.second =
          (⟨curve limit.time,
            -(radius • curveVelocity (I := I) curve limit.time)⟩ :
              TangentBundle I M) :=
      tangentState_eq_of_transport_eq_to_common
        hsecondBase hcurveTimeEndpoint hsecondAtEndpoint
    have hthirdState :
        terminalState third.third =
          (⟨curve limit.time,
            -(radius • curveVelocity (I := I) curve limit.time)⟩ :
              TangentBundle I M) := by
      rw [hthirdSecond]
      exact hsecondState
    have hthirdBase :
        geodesic (I := I) (M := M) state.1 third.third 1 =
          curve limit.time := by
      simpa only [curve, expMap] using third.endpoint
    have hthirdBaseProof : hthirdBase = third.endpoint :=
      Subsingleton.elim _ _
    have hterminal :
        hthirdBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 third.third) 1 =
          -(radius • curveVelocity (I := I) curve limit.time) := by
      exact tangent_transport_eq_of_total_eq hthirdState hthirdBase
    have hthirdTerminal :
        hthirdBase ▸
            curveVelocity (I := I)
              (geodesic (I := I) (M := M) state.1 third.third) 1 =
          -(hlimitBase ▸ limit.state.2) := by
      rw [hthirdBaseProof, hlimitBaseProof]
      exact third.terminal_velocity
    have hparallel :
        -(hlimitBase ▸ limit.state.2) =
          -(radius • curveVelocity (I := I) curve limit.time) :=
      hthirdTerminal.symm.trans hterminal
    exact hconnectorNe.1 (neg_injective hparallel)

set_option maxHeartbeats 2500000 in
theorem false_of_minimalCutPeriodicLoopData_of_finrank_two
    [SimplyConnectedSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hdim : Module.finrank ℝ E = 2)
    (state : TangentBundle I M)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hminimal : IsMinOn (cutTimeState (I := I) (M := M))
      (unitTangentStateSet (I := I) (M := M)) state)
    (hcutLt : cutTimeState (I := I) (M := M) state < Real.pi / 2)
    (loop : MinimalCutPeriodicLoopData (I := I) (M := M) state) :
    False := by
  obtain ⟨normal⟩ :=
    loop.exists_periodicUnitNormalData
      (I := I) (M := M) hstate hdim
  have hsame :=
    normal.endpoint_eq_of_simplyConnected
      (I := I) (M := M) hstate hdim
  exact
    false_of_minimalCutPeriodicLoopData_of_periodicUnitNormal_same
      (I := I) (M := M) cov htor hmet hpinch state hstate
        hminimal hcutLt loop normal hsame

theorem coefficientFieldVariationEnergyData_continuousAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M)))
    (input : ((ℝ × ℝ) × ℝ) × ℝ) :
    ContinuousAt
        (fun current =>
          fieldGeodesicVariationEnergyDensity
            (I := I) (M := M) curve
              (field current.1.1) current.2 current.1.2) input ∧
      ContinuousAt
        (fun current =>
          fieldGeodesicVariationEnergyFirstDerivative
            (I := I) (M := M) curve
              (field current.1.1) current.2 current.1.2) input ∧
      ContinuousAt
        (fun current =>
          fieldGeodesicVariationEnergySecondDerivative
            (I := I) (M := M) cov htor curve
              (field current.1.1) current.2 current.1.2) input := by
  let center : (ℝ × ℝ) × ℝ := input.1
  let anchor : ℝ := input.2
  let statePath : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun point => ⟨curve point.2, field point.1 point.2⟩
  let initialState : TangentBundle I M := statePath center
  let current :=
    globalGeodesicOrbit (I := I) (M := M) initialState anchor
  let package :=
    intrinsicLocalFlowC2PackageAt
      (I := I) (M := M) current anchor
  let anchorState : (ℝ × ℝ) × ℝ → TangentBundle I M :=
    fun point =>
      globalGeodesicOrbit
        (I := I) (M := M) (statePath point) anchor
  let anchorCoordinate : (ℝ × ℝ) × ℝ → E × E :=
    fun point =>
      extChartAt I.tangent current (anchorState point)
  let direction : (ℝ × ℝ) × ℝ → E × E :=
    fun point =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E)
        (fun nearby => anchorCoordinate (point.1, nearby)) point.2 1
  have hanchorValue : anchorState center = current := rfl
  have hanchorSmooth :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2 anchorState center := by
    exact
      (globalGeodesicOrbit_fixedTime_contMDiffAt_two
        (I := I) (M := M) initialState anchor).comp center
          (hstate center)
  have hanchorCoordinate :
      ContMDiffAt
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, E × E) 2 anchorCoordinate center := by
    have hchartAt :
        ContMDiffAt I.tangent 𝓘(ℝ, E × E) 2
          (extChartAt I.tangent current) (anchorState center) := by
      rw [hanchorValue]
      exact contMDiffAt_extChartAt
    exact hchartAt.comp center hanchorSmooth
  have hdirection : ContinuousAt direction center := by
    simpa only [direction] using
      partialTimeMFDeriv_continuousAt
        anchorCoordinate center hanchorCoordinate
  have hanchorMem :
      anchorState center ∈ package.stateDomain := by
    rw [hanchorValue]
    exact package.state₀_mem
  have hcenter :
      anchor ∈ Ioo
        (anchor - package.coordinatePackage.variation.ε)
        (anchor + package.coordinatePackage.variation.ε) := by
    constructor <;>
      linarith [package.coordinatePackage.variation.ε_pos]
  have hlocal :=
    chartLocalFlowCoefficientVariationEnergyData_continuousAt
      (I := I) (M := M) current.1
        package.coordinatePackage anchorCoordinate direction input
        hanchorCoordinate.continuousAt hdirection hanchorMem.2 hcenter
  have hanchorNear :
      ∀ᶠ point in 𝓝 center,
        anchorState point ∈ package.stateDomain :=
    hanchorSmooth.continuousAt.preimage_mem_nhds
      (package.stateDomain_open.mem_nhds hanchorMem)
  have hanchorNearFull :
      ∀ᶠ point : ((ℝ × ℝ) × ℝ) × ℝ in 𝓝 input,
        anchorState point.1 ∈ package.stateDomain :=
    (continuousAt_fst (p := input)).eventually hanchorNear
  have hparameterNear :
      ∀ᶠ parameter in 𝓝 anchor,
        parameter ∈ Ioo
          (anchor - package.coordinatePackage.variation.ε)
          (anchor + package.coordinatePackage.variation.ε) :=
    isOpen_Ioo.mem_nhds hcenter
  have hparameterNearFull :
      ∀ᶠ point : ((ℝ × ℝ) × ℝ) × ℝ in 𝓝 input,
        point.2 ∈ Ioo
          (anchor - package.coordinatePackage.variation.ε)
          (anchor + package.coordinatePackage.variation.ε) :=
    (continuousAt_snd (p := input)).eventually hparameterNear
  have heqData :
      ∀ᶠ point : ((ℝ × ℝ) × ℝ) × ℝ in 𝓝 input,
        fieldGeodesicVariationEnergyDensity
            (I := I) (M := M) curve
              (field point.1.1) point.2 point.1.2 =
            chartLocalFlowPathVariationEnergyDensity
              (I := I) (M := M) current.1 package.coordinatePackage
                (fun nearby =>
                  anchorCoordinate (point.1.1, nearby))
                (fun nearby =>
                  direction (point.1.1, nearby))
                (point.2, point.1.2) ∧
          fieldGeodesicVariationEnergyFirstDerivative
            (I := I) (M := M) curve
              (field point.1.1) point.2 point.1.2 =
            chartLocalFlowPathVariationEnergyFirstDerivative
              (I := I) (M := M) current.1 package.coordinatePackage
                (fun nearby =>
                  anchorCoordinate (point.1.1, nearby))
                (fun nearby =>
                  direction (point.1.1, nearby))
                (point.2, point.1.2) ∧
          fieldGeodesicVariationEnergySecondDerivative
            (I := I) (M := M) cov htor curve
              (field point.1.1) point.2 point.1.2 =
            chartLocalFlowPathVariationEnergySecondDerivative
              (I := I) (M := M) current.1 package.coordinatePackage
                (fun nearby =>
                  anchorCoordinate (point.1.1, nearby))
                (fun nearby =>
                  direction (point.1.1, nearby))
                (point.2, point.1.2) := by
    filter_upwards [hparameterNearFull, hanchorNearFull] with
      point hparameter hanchor
    simpa only [statePath, anchorState, anchorCoordinate,
      direction, center, anchor] using
      coefficientFieldVariationEnergyData_eq_fixedLocal
        (I := I) (M := M) cov htor hmet curve field anchor
          point.1.1 point.1.2 point.2 current package hstate
          hanchor hparameter
  refine
    ⟨hlocal.1.congr ?_,
      hlocal.2.1.congr ?_,
      hlocal.2.2.congr ?_⟩
  · exact heqData.mono fun _ hpoint => hpoint.1.symm
  · exact heqData.mono fun _ hpoint => hpoint.2.1.symm
  · exact heqData.mono fun _ hpoint => hpoint.2.2.symm

theorem coefficientFieldVariationEnergySecondDerivative_continuous
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M))) :
    Continuous
      (fun input : ((ℝ × ℝ) × ℝ) × ℝ =>
        fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve
            (field input.1.1) input.2 input.1.2) := by
  rw [continuous_iff_continuousAt]
  intro input
  exact
    (coefficientFieldVariationEnergyData_continuousAt
      (I := I) (M := M) cov htor hmet curve field hstate input).2.2

theorem coefficientFieldVariationIntegratedSecondDerivative_continuous
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (first last : ℝ)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M))) :
    Continuous
      (fun input : (ℝ × ℝ) × ℝ =>
        ∫ time in Set.uIcc first last,
          fieldGeodesicVariationEnergySecondDerivative
            (I := I) (M := M) cov htor curve
              (field input.1) input.2 time) := by
  let integrand : ((ℝ × ℝ) × ℝ) → ℝ → ℝ :=
    fun input time =>
      fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve
          (field input.1) input.2 time
  have hintegrand :
      Continuous (Function.uncurry integrand) := by
    have hbase :=
      coefficientFieldVariationEnergySecondDerivative_continuous
        (I := I) (M := M) cov htor hmet curve field hstate
    have hreorder :
        Continuous
          (fun input : (((ℝ × ℝ) × ℝ) × ℝ) =>
            ((input.1.1, input.2), input.1.2)) :=
      (continuous_fst.fst.prodMk continuous_snd).prodMk
        continuous_fst.snd
    have hcomp := hbase.comp hreorder
    convert hcomp using 1 <;> rfl
  exact
    continuous_parametric_integral_of_continuous
      hintegrand isCompact_uIcc

theorem coefficientFieldVariationIntegratedSecondDerivative_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : (ℝ × ℝ) → FieldAlong (I := I) curve)
    (first last : ℝ) (hfirstLast : first ≤ last)
    (coefficients : ℝ × ℝ)
    (hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M))) :
    (∫ time in Set.uIcc first last,
      fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve
          (field coefficients) 0 time) =
      indexForm (I := I) (M := M) cov htor curve
        first last (field coefficients) (field coefficients) := by
  have hline :
      ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
        (fun time =>
          (⟨curve time, field coefficients time⟩ :
            TangentBundle I M)) := by
    have hcoefficients :
        ContMDiff 𝓘(ℝ, ℝ)
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
          (fun _ : ℝ => coefficients) :=
      contMDiff_const
    have hinput :
        ContMDiff 𝓘(ℝ, ℝ)
          ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 2
          (fun time => (coefficients, time)) :=
      hcoefficients.prodMk contMDiff_id
    simpa only [Function.comp_def] using hstate.comp hinput
  rw [Set.uIcc_of_le hfirstLast,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hfirstLast]
  apply intervalIntegral.integral_congr
  intro time _
  exact
    fieldGeodesicVariationEnergySecondDerivative_zero
      (I := I) (M := M) cov htor hmet curve
        (field coefficients) time (hline time)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_uniform_negative_parameter_radius
    (second : (ℝ × ℝ) × ℝ → ℝ) (margin : ℝ)
    (hcontinuous : Continuous second) (hmargin : 0 < margin)
    (hzero : ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
      second (coefficients, 0) ≤ -margin) :
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
        ∀ parameter ∈ Icc (-radius) radius,
          second (coefficients, parameter) < -(margin / 2) := by
  let compactSet : Set ((ℝ × ℝ) × ℝ) :=
    Metric.sphere (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hcompact : IsCompact compactSet :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).prod isCompact_Icc
  have huniform : UniformContinuousOn second compactSet :=
    hcompact.uniformContinuousOn_of_continuous hcontinuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huniform
  obtain ⟨delta, hdelta, hcontrol⟩ :=
    huniform (margin / 2) (by positivity)
  let radius := min (delta / 2) 1
  have hradius : 0 < radius := lt_min (by positivity) zero_lt_one
  have hradiusOne : radius ≤ 1 := min_le_right _ _
  refine ⟨radius, hradius, hradiusOne, ?_⟩
  intro coefficients hcoefficients parameter hparameter
  have hparameterAbs : |parameter| ≤ radius := by
    rw [abs_le]
    exact hparameter
  have hparameterOne : parameter ∈ Icc (-1 : ℝ) 1 := by
    have hlower := hparameter.1
    have hupper := hparameter.2
    constructor
    · linarith [hradiusOne]
    · linarith [hradiusOne]
  have hzeroOne : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    norm_num
  have hdist :
      dist (coefficients, parameter) (coefficients, 0) < delta := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
      max_eq_right (abs_nonneg parameter)]
    calc
      |parameter| ≤ radius := hparameterAbs
      _ ≤ delta / 2 := min_le_left _ _
      _ < delta := by linarith
  have hclose := hcontrol (coefficients, parameter)
    ⟨hcoefficients, hparameterOne⟩ (coefficients, 0)
    ⟨hcoefficients, hzeroOne⟩ hdist
  rw [Real.dist_eq] at hclose
  have hupper :
      second (coefficients, parameter) <
        second (coefficients, 0) + margin / 2 := by
    rw [abs_lt] at hclose
    linarith
  exact lt_of_lt_of_le hupper
    (by nlinarith [hzero coefficients hcoefficients])

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem one_le_coefficient_square_sum_of_mem_unitSphere
    (coefficients : ℝ × ℝ)
    (hcoefficients :
      coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1) :
    1 ≤ coefficients.1 ^ 2 + coefficients.2 ^ 2 := by
  have hnorm : ‖coefficients‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hcoefficients
  rw [Prod.norm_def] at hnorm
  rcases max_cases ‖coefficients.1‖ ‖coefficients.2‖ with
    hfirst | hsecond
  · have hfirstNorm : ‖coefficients.1‖ = 1 := by
      linarith
    rw [Real.norm_eq_abs] at hfirstNorm
    nlinarith [sq_nonneg coefficients.2, sq_abs coefficients.1]
  · have hsecondNorm : ‖coefficients.2‖ = 1 := by
      linarith
    rw [Real.norm_eq_abs] at hsecondNorm
    nlinarith [sq_nonneg coefficients.1, sq_abs coefficients.2]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem normalize_coefficientSphere
    (radius : ℝ) (hradius : 0 < radius) (coefficients : ℝ × ℝ)
    (hcoefficients :
      coefficients ∈ Metric.sphere (0 : ℝ × ℝ) radius) :
    let unitCoefficients : ℝ × ℝ := radius⁻¹ • coefficients
    unitCoefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1 ∧
      (radius * unitCoefficients.1,
        radius * unitCoefficients.2) = coefficients := by
  let unitCoefficients : ℝ × ℝ := radius⁻¹ • coefficients
  have hnorm : ‖coefficients‖ = radius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hcoefficients
  have hunitNorm : ‖unitCoefficients‖ = 1 := by
    rw [show ‖unitCoefficients‖ = ‖radius⁻¹‖ * ‖coefficients‖ by
      exact norm_smul _ _]
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hradius, hnorm]
    field_simp
  have hunit :
      unitCoefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hunitNorm
  refine ⟨hunit, ?_⟩
  apply Prod.ext <;>
    dsimp only [unitCoefficients, Prod.smul_fst, Prod.smul_snd]
  · change radius * (radius⁻¹ * coefficients.1) = coefficients.1
    field_simp
  · change radius * (radius⁻¹ * coefficients.2) = coefficients.2
    field_simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem intervalIntegral_hasDerivAt_of_continuous_derivative
    (F F' : ℝ → ℝ → ℝ) (first last radius parameter : ℝ)
    (hparameter : parameter ∈ Ioo (-radius) radius)
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hderiv : ∀ current ∈ Icc (-radius) radius,
      ∀ time ∈ uIcc first last,
        HasDerivAt (fun value => F value time)
          (F' current time) current) :
    HasDerivAt (fun current => ∫ time in first..last, F current time)
      (∫ time in first..last, F' parameter time) parameter := by
  let compactSet : Set (ℝ × ℝ) :=
    Icc (-radius) radius ×ˢ uIcc first last
  have hcompact : IsCompact compactSet :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨rawBound, hrawBound⟩ :=
    hcompact.exists_bound_of_continuousOn hF'.continuousOn
  let bound : ℝ := max rawBound 0
  have hFSlice (current : ℝ) : Continuous (F current) := by
    have hinput : Continuous (fun time : ℝ => (current, time)) :=
      continuous_const.prodMk continuous_id
    change Continuous (fun time => Function.uncurry F (current, time))
    exact hF.comp hinput
  have hF'Slice (current : ℝ) : Continuous (F' current) := by
    have hinput : Continuous (fun time : ℝ => (current, time)) :=
      continuous_const.prodMk continuous_id
    change Continuous (fun time => Function.uncurry F' (current, time))
    exact hF'.comp hinput
  have hresult :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := first) (b := last)
      (bound := fun _ => bound)
      (s := Ioo (-radius) radius)
      (isOpen_Ioo.mem_nhds hparameter)
      (Filter.Eventually.of_forall fun current =>
        (hFSlice current).aestronglyMeasurable.restrict)
      ((hFSlice parameter).intervalIntegrable first last)
      ((hF'Slice parameter).aestronglyMeasurable.restrict)
      (by
        filter_upwards [] with time htime
        intro current hcurrent
        have hraw := hrawBound (current, time)
          ⟨Ioo_subset_Icc_self hcurrent, uIoc_subset_uIcc htime⟩
        change |F' current time| ≤ rawBound at hraw
        change |F' current time| ≤ bound
        exact hraw.trans (le_max_left _ _))
      (intervalIntegrable_const (c := bound))
      (by
        filter_upwards [] with time htime
        intro current hcurrent
        exact hderiv current (Ioo_subset_Icc_self hcurrent)
          time (uIoc_subset_uIcc htime))
  exact hresult.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem energy_lt_of_second_derivative_neg
    (energy firstDerivative secondDerivative : ℝ → ℝ)
    (window radius : ℝ) (hradius : 0 < radius)
    (hradiusWindow : radius < window)
    (henergy : ∀ parameter ∈ Ioo (-window) window,
      HasDerivAt energy (firstDerivative parameter) parameter)
    (hfirst : ∀ parameter ∈ Ioo (-window) window,
      HasDerivAt firstDerivative (secondDerivative parameter) parameter)
    (hsecond : ∀ parameter ∈ Icc (-window) window,
      secondDerivative parameter < 0)
    (hfirstZero : firstDerivative 0 = 0) :
    energy radius < energy 0 := by
  have hIccSubset : Icc 0 radius ⊆ Ioo (-window) window := by
    intro parameter hparameter
    constructor <;> linarith [hparameter.1, hparameter.2]
  have hfirstContinuous :
      ContinuousOn firstDerivative (Icc 0 radius) := by
    intro parameter hparameter
    exact (hfirst parameter
      (hIccSubset hparameter)).continuousAt.continuousWithinAt
  have hfirstStrict : StrictAntiOn firstDerivative (Icc 0 radius) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 radius) hfirstContinuous
      (fun parameter hparameter => by
        have hparameterClosed : parameter ∈ Icc 0 radius :=
          interior_subset hparameter
        have hparameterIcc : parameter ∈ Icc (-window) window :=
          Ioo_subset_Icc_self (hIccSubset hparameterClosed)
        rw [(hfirst parameter
          (hIccSubset hparameterClosed)).deriv]
        exact hsecond parameter hparameterIcc)
  have hfirstNegative :
      ∀ parameter ∈ Ioo 0 radius, firstDerivative parameter < 0 := by
    intro parameter hparameter
    have hzeroMem : 0 ∈ Icc 0 radius :=
      left_mem_Icc.mpr hradius.le
    have hparameterMem : parameter ∈ Icc 0 radius :=
      ⟨hparameter.1.le, hparameter.2.le⟩
    have hstrict :=
      hfirstStrict hzeroMem hparameterMem hparameter.1
    rwa [hfirstZero] at hstrict
  have henergyContinuous : ContinuousOn energy (Icc 0 radius) := by
    intro parameter hparameter
    exact (henergy parameter
      (hIccSubset hparameter)).continuousAt.continuousWithinAt
  have henergyStrict : StrictAntiOn energy (Icc 0 radius) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 radius) henergyContinuous
      (fun parameter hparameter => by
        have hparameterIoo : parameter ∈ Ioo 0 radius := by
          simpa only [interior_Icc, hradius.le] using hparameter
        rw [(henergy parameter
          (hIccSubset (interior_subset hparameter))).deriv]
        exact hfirstNegative parameter hparameterIoo)
  exact henergyStrict (left_mem_Icc.mpr hradius.le)
    (right_mem_Icc.mpr hradius.le) hradius

theorem exists_twoBonnetSampledEnergyDetour
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin : ℝ,
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < margin ∧
      (∀ firstCoefficient secondCoefficient,
        firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0 →
        indexForm (I := I) (M := M) cov htor
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            0 data.loopLength
            (KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              first second firstCoefficient secondCoefficient)
            (KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              first second firstCoefficient secondCoefficient) ≤
          -margin *
            (firstCoefficient ^ 2 + secondCoefficient ^ 2)) ∧
      ∀ firstCoefficient secondCoefficient,
        firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0 →
        ∀ᶠ parameter in 𝓝[≠] (0 : ℝ),
          GlobalEnergyReplacement.vertexDataEnergy
              (sampledFieldGeodesicVariationVertices
                (I := I) pairCount
                (geodesic (I := I) (M := M)
                  (data.oddTriple 0).initial.1
                  (energyCriticalOrbitUnitVelocity (I := I) data))
                (KlingenbergIndex.twoBonnetSineField
                  (I := I) 0 data.loopLength
                  (geodesic (I := I) (M := M)
                    (data.oddTriple 0).initial.1
                    (energyCriticalOrbitUnitVelocity (I := I) data))
                  first second firstCoefficient secondCoefficient)
                data.loopLength parameter) <
            GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
  let point := (data.oddTriple 0).initial.1
  let velocity := energyCriticalOrbitUnitVelocity (I := I) data
  have hlast : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  obtain ⟨first, second, margin, hfirstParallel, hsecondParallel,
      hmargin, _hsource, _hlast, hbound, hnegative⟩ :=
    KlingenbergIndex.exists_twoDimensionalNegativeIndexFamily
      (I := I) hdim cov htor hmet hpinch point velocity
        (energyCriticalOrbitUnitVelocity_norm (I := I) data) hlast hpi
  refine ⟨first, second, margin, hfirstParallel, hsecondParallel,
    hmargin, hbound, ?_⟩
  intro firstCoefficient secondCoefficient hcoefficients
  let field :=
    KlingenbergIndex.twoBonnetSineField
      (I := I) 0 data.loopLength
      (geodesic (I := I) (M := M) point velocity)
      first second firstCoefficient secondCoefficient
  obtain ⟨hstate, hfirstDerivative⟩ :=
    twoBonnetSineField_regular_and_stationary
      (I := I) (M := M) cov htor hmet point velocity hlast
        first second hfirstParallel hsecondParallel
        firstCoefficient secondCoefficient
  exact eventually_sampledVariation_energy_lt_of_indexForm_neg_unit
    (I := I) (M := M) cov htor hmet data field
      hstate hfirstDerivative
      (hnegative firstCoefficient secondCoefficient hcoefficients)

theorem exists_twoBonnet_uniform_negative_second_derivative
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin parameterRadius : ℝ,
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < margin ∧
      0 < parameterRadius ∧
      parameterRadius ≤ 1 ∧
      ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
        ∀ parameter ∈ Icc (-parameterRadius) parameterRadius,
          (∫ time in Set.uIcc 0 data.loopLength,
            fieldGeodesicVariationEnergySecondDerivative
              (I := I) (M := M) cov htor
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              (KlingenbergIndex.twoBonnetSineField
                (I := I) 0 data.loopLength
                (geodesic (I := I) (M := M)
                  (data.oddTriple 0).initial.1
                  (energyCriticalOrbitUnitVelocity (I := I) data))
                first second coefficients.1 coefficients.2)
              parameter time) <
            -(margin / 2) := by
  let point := (data.oddTriple 0).initial.1
  let velocity := energyCriticalOrbitUnitVelocity (I := I) data
  let curve := geodesic (I := I) (M := M) point velocity
  have hlast : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  obtain ⟨first, second, margin, hfirstParallel, hsecondParallel,
      hmargin, hbound, _hdecrease⟩ :=
    exists_twoBonnetSampledEnergyDetour
      (I := I) (M := M) hdim cov htor hmet hpinch data hpi
  let field : (ℝ × ℝ) → FieldAlong (I := I) curve :=
    fun coefficients =>
      KlingenbergIndex.twoBonnetSineField
        (I := I) 0 data.loopLength curve first second
          coefficients.1 coefficients.2
  have hstate :
      ContMDiff
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        I.tangent 2
        (fun input : (ℝ × ℝ) × ℝ =>
          (⟨curve input.2, field input.1 input.2⟩ :
            TangentBundle I M)) := by
    simpa only [field, curve, point, velocity,
      KlingenbergIndex.twoBonnetSineField_eq_linearCombination] using
      twoBonnetSineField_joint_tangentState_contMDiff_two
        (I := I) (M := M) point velocity hlast first second
          hfirstParallel hsecondParallel
  let secondDerivative : (ℝ × ℝ) × ℝ → ℝ :=
    fun input =>
      ∫ time in Set.uIcc 0 data.loopLength,
        fieldGeodesicVariationEnergySecondDerivative
          (I := I) (M := M) cov htor curve
            (field input.1) input.2 time
  have hcontinuous : Continuous secondDerivative := by
    exact
      coefficientFieldVariationIntegratedSecondDerivative_continuous
        (I := I) (M := M) cov htor hmet curve field
          0 data.loopLength hstate
  have hzero :
      ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
        secondDerivative (coefficients, 0) ≤ -margin := by
    intro coefficients hcoefficients
    have hcoefficientSquare :
        1 ≤ coefficients.1 ^ 2 + coefficients.2 ^ 2 :=
      one_le_coefficient_square_sum_of_mem_unitSphere
        coefficients hcoefficients
    have hcoefficientsNe :
        coefficients.1 ≠ 0 ∨ coefficients.2 ≠ 0 := by
      by_cases hfirst : coefficients.1 = 0
      · right
        intro hsecond
        have hcoefficientsZero : coefficients = (0, 0) :=
          Prod.ext hfirst hsecond
        rw [hcoefficientsZero] at hcoefficients
        norm_num [Metric.mem_sphere] at hcoefficients
      · exact Or.inl hfirst
    calc
      secondDerivative (coefficients, 0) =
          indexForm (I := I) (M := M) cov htor curve
            0 data.loopLength (field coefficients)
              (field coefficients) := by
        exact
          coefficientFieldVariationIntegratedSecondDerivative_zero
            (I := I) (M := M) cov htor hmet curve field
              0 data.loopLength hlast.le coefficients hstate
      _ ≤ -margin *
          (coefficients.1 ^ 2 + coefficients.2 ^ 2) := by
        exact hbound coefficients.1 coefficients.2 hcoefficientsNe
      _ ≤ -margin := by
        nlinarith
  obtain ⟨parameterRadius, hparameterRadius,
      hparameterRadiusOne, huniform⟩ :=
    exists_uniform_negative_parameter_radius
      secondDerivative margin hcontinuous hmargin hzero
  refine ⟨first, second, margin, parameterRadius,
    hfirstParallel, hsecondParallel, hmargin,
    hparameterRadius, hparameterRadiusOne, ?_⟩
  intro coefficients hcoefficients parameter hparameter
  simpa only [secondDerivative, field, curve, point, velocity] using
    huniform coefficients hcoefficients parameter hparameter

theorem exists_twoBonnet_uniform_energy_decrease
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ parameterRadius : ℝ,
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < parameterRadius ∧
      ∀ detourRadius, 0 < detourRadius → detourRadius < parameterRadius →
      ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
        fieldGeodesicVariationEnergy
            (I := I) (M := M)
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            (KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              first second coefficients.1 coefficients.2)
            0 data.loopLength detourRadius <
          fieldGeodesicVariationEnergy
            (I := I) (M := M)
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            (KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              first second coefficients.1 coefficients.2)
            0 data.loopLength 0 := by
  obtain ⟨first, second, margin, parameterRadius,
      hfirstParallel, hsecondParallel, hmargin,
      hparameterRadius, _hparameterRadiusOne, hsecondNegative⟩ :=
    exists_twoBonnet_uniform_negative_second_derivative
      (I := I) (M := M) hdim cov htor hmet hpinch data hpi
  refine ⟨first, second, parameterRadius,
    hfirstParallel, hsecondParallel, hparameterRadius, ?_⟩
  intro detourRadius hdetourRadius hdetourWindow
  intro coefficients hcoefficients
  let point := (data.oddTriple 0).initial.1
  let velocity := energyCriticalOrbitUnitVelocity (I := I) data
  let curve := geodesic (I := I) (M := M) point velocity
  let field :=
    KlingenbergIndex.twoBonnetSineField
      (I := I) 0 data.loopLength curve first second
        coefficients.1 coefficients.2
  have hlast : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  obtain ⟨hstate, hstationary⟩ :=
    twoBonnetSineField_regular_and_stationary
      (I := I) (M := M) cov htor hmet point velocity hlast
        first second hfirstParallel hsecondParallel
        coefficients.1 coefficients.2
  let density : ℝ → ℝ → ℝ :=
    fun parameter time =>
      fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field parameter time
  let firstDerivative : ℝ → ℝ → ℝ :=
    fun parameter time =>
      fieldGeodesicVariationEnergyFirstDerivative
        (I := I) (M := M) curve field parameter time
  let secondDerivative : ℝ → ℝ → ℝ :=
    fun parameter time =>
      fieldGeodesicVariationEnergySecondDerivative
        (I := I) (M := M) cov htor curve field parameter time
  let energy : ℝ → ℝ :=
    fieldGeodesicVariationEnergy
      (I := I) (M := M) curve field 0 data.loopLength
  let integratedFirst : ℝ → ℝ :=
    fun parameter =>
      ∫ time in 0..data.loopLength, firstDerivative parameter time
  let integratedSecond : ℝ → ℝ :=
    fun parameter =>
      ∫ time in 0..data.loopLength, secondDerivative parameter time
  have hcontinuousData :=
    fieldGeodesicVariationEnergyData_continuous
      (I := I) (M := M) cov htor hmet curve field hstate
  have henergyDerivative :
      ∀ parameter ∈ Ioo (-parameterRadius) parameterRadius,
        HasDerivAt energy (integratedFirst parameter) parameter := by
    intro parameter hparameter
    change HasDerivAt
      (fun current =>
        ∫ time in 0..data.loopLength, density current time)
      (∫ time in 0..data.loopLength,
        firstDerivative parameter time) parameter
    apply intervalIntegral_hasDerivAt_of_continuous_derivative
      density firstDerivative 0 data.loopLength parameterRadius parameter
        hparameter
    · exact hcontinuousData.1
    · exact hcontinuousData.2.1
    · intro current _ time _
      exact fieldGeodesicVariationEnergyDensity_hasDerivAt
        (I := I) (M := M) cov htor hmet curve field
          time current hstate.contMDiffAt
  have hfirstDerivative :
      ∀ parameter ∈ Ioo (-parameterRadius) parameterRadius,
        HasDerivAt integratedFirst (integratedSecond parameter) parameter := by
    intro parameter hparameter
    apply intervalIntegral_hasDerivAt_of_continuous_derivative
      firstDerivative secondDerivative
        0 data.loopLength parameterRadius parameter hparameter
    · exact hcontinuousData.2.1
    · exact hcontinuousData.2.2
    · intro current _ time _
      exact fieldGeodesicVariationEnergyFirstDerivative_hasDerivAt
        (I := I) (M := M) cov htor hmet curve field
          time current hstate.contMDiffAt
  have hintegratedSecondNegative :
      ∀ parameter ∈ Icc (-parameterRadius) parameterRadius,
        integratedSecond parameter < 0 := by
    intro parameter hparameter
    have hnegative :=
      hsecondNegative coefficients hcoefficients parameter hparameter
    have hsetInterval :
        (∫ time in Set.uIcc 0 data.loopLength,
          secondDerivative parameter time) =
          integratedSecond parameter := by
      rw [Set.uIcc_of_le hlast.le,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hlast.le]
    rw [hsetInterval] at hnegative
    exact hnegative.trans (by nlinarith [hmargin])
  have hintegratedFirstZero : integratedFirst 0 = 0 := by
    have hzeroWindow :
        (0 : ℝ) ∈ Ioo (-parameterRadius) parameterRadius := by
      constructor <;> linarith
    exact (henergyDerivative 0 hzeroWindow).unique hstationary
  simpa only [energy, field, curve, point, velocity] using
    energy_lt_of_second_derivative_neg
      energy integratedFirst integratedSecond
        parameterRadius detourRadius hdetourRadius hdetourWindow
        henergyDerivative hfirstDerivative
        hintegratedSecondNegative hintegratedFirstZero

noncomputable def twoBonnetSampledVariationDisk
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (coefficients : ℝ × ℝ) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  let curve :=
    geodesic (I := I) (M := M)
      (data.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data)
  let field : FieldAlong (I := I) curve := fun time =>
    coefficients.1 •
        bonnetSineField (I := I) 0 data.loopLength curve first time +
      coefficients.2 •
        bonnetSineField (I := I) 0 data.loopLength curve second time
  sampledFieldGeodesicVariationVertices
    (I := I) pairCount curve field data.loopLength 1

omit [CompleteSpace E] [Nonempty M] in
theorem twoBonnetSampledVariationDisk_radial
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (coefficients : ℝ × ℝ) (parameter : ℝ) :
    twoBonnetSampledVariationDisk
        (I := I) data first second
        (parameter * coefficients.1, parameter * coefficients.2) =
      sampledFieldGeodesicVariationVertices
        (I := I) pairCount
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data))
        (KlingenbergIndex.twoBonnetSineField
          (I := I) 0 data.loopLength
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first second coefficients.1 coefficients.2)
        data.loopLength parameter := by
  let curve :=
    geodesic (I := I) (M := M)
      (data.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data)
  apply Prod.ext <;> funext index
  · unfold twoBonnetSampledVariationDisk
      sampledFieldGeodesicVariationVertices fieldGeodesicVariation
    change geodesic (I := I) (M := M)
        (curve
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index : ℝ)))
        _ 1 =
      geodesic (I := I) (M := M)
        (curve
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount index : ℝ)))
        _ parameter
    have hfield :
        parameter •
            KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength curve first second
                coefficients.1 coefficients.2
              (data.loopLength *
                (Submission.SphereTheorem.FillingSampling.evenTime
                  pairCount index : ℝ)) =
          (parameter * coefficients.1) •
              bonnetSineField
                (I := I) 0 data.loopLength curve first
                (data.loopLength *
                  (Submission.SphereTheorem.FillingSampling.evenTime
                    pairCount index : ℝ)) +
            (parameter * coefficients.2) •
              bonnetSineField
                (I := I) 0 data.loopLength curve second
                (data.loopLength *
                  (Submission.SphereTheorem.FillingSampling.evenTime
                    pairCount index : ℝ)) := by
      rw [KlingenbergIndex.twoBonnetSineField_eq_linearCombination]
      module
    dsimp only [Prod.fst, Prod.snd]
    rw [← hfield, geodesic_scale]
    simp only [one_mul]
    rfl
  · unfold twoBonnetSampledVariationDisk
      sampledFieldGeodesicVariationVertices fieldGeodesicVariation
    change geodesic (I := I) (M := M)
        (curve
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.oddTime
              pairCount index : ℝ)))
        _ 1 =
      geodesic (I := I) (M := M)
        (curve
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.oddTime
              pairCount index : ℝ)))
        _ parameter
    have hfield :
        parameter •
            KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength curve first second
                coefficients.1 coefficients.2
              (data.loopLength *
                (Submission.SphereTheorem.FillingSampling.oddTime
                  pairCount index : ℝ)) =
          (parameter * coefficients.1) •
              bonnetSineField
                (I := I) 0 data.loopLength curve first
                (data.loopLength *
                  (Submission.SphereTheorem.FillingSampling.oddTime
                    pairCount index : ℝ)) +
            (parameter * coefficients.2) •
              bonnetSineField
                (I := I) 0 data.loopLength curve second
                (data.loopLength *
                  (Submission.SphereTheorem.FillingSampling.oddTime
                    pairCount index : ℝ)) := by
      rw [KlingenbergIndex.twoBonnetSineField_eq_linearCombination]
      module
    dsimp only [Prod.fst, Prod.snd]
    rw [← hfield, geodesic_scale]
    simp only [one_mul]
    rfl

omit [CompleteSpace E] [Nonempty M] in
theorem twoBonnetSampledVariationDisk_zero
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    twoBonnetSampledVariationDisk
        (I := I) data first second (0, 0) = data.vertices := by
  calc
    twoBonnetSampledVariationDisk
        (I := I) data first second (0, 0) =
        sampledFieldGeodesicVariationVertices
          (I := I) pairCount
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          (KlingenbergIndex.twoBonnetSineField
            (I := I) 0 data.loopLength
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            first second 1 0)
          data.loopLength 0 := by
      simpa only [zero_mul, Prod.fst, Prod.snd] using
        twoBonnetSampledVariationDisk_radial
          (I := I) data first second (1, 0) 0
    _ = data.vertices :=
      sampledVariation_zero_eq_energyCritical_vertices_unit
        (I := I) (M := M) data
          (KlingenbergIndex.twoBonnetSineField
            (I := I) 0 data.loopLength
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            first second 1 0)

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_twoBonnetSampledVariationDisk
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    Continuous
      (twoBonnetSampledVariationDisk (I := I) data first second) := by
  let curve :=
    geodesic (I := I) (M := M)
      (data.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data)
  apply Continuous.prodMk
  · apply continuous_pi
    intro index
    let time :=
      data.loopLength *
        (Submission.SphereTheorem.FillingSampling.evenTime
          pairCount index : ℝ)
    let firstVector :=
      bonnetSineField (I := I) 0 data.loopLength curve first time
    let secondVector :=
      bonnetSineField (I := I) 0 data.loopLength curve second time
    have htangent : Continuous
        (fun coefficients : ℝ × ℝ =>
          coefficients.1 • firstVector + coefficients.2 • secondVector) :=
      (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)
    apply continuous_iff_continuousAt.mpr
    intro coefficients
    have horbit :=
      (geodesic_fixedTime_contMDiffAt_two
        (I := I) (M := M) (curve time)
        (coefficients.1 • firstVector +
          coefficients.2 • secondVector) 1).continuousAt
    change ContinuousAt
      ((fun tangent =>
          geodesic (I := I) (M := M) (curve time) tangent 1) ∘
        (fun current : ℝ × ℝ =>
          current.1 • firstVector + current.2 • secondVector))
      coefficients
    exact ContinuousAt.comp (x := coefficients)
      horbit htangent.continuousAt
  · apply continuous_pi
    intro index
    let time :=
      data.loopLength *
        (Submission.SphereTheorem.FillingSampling.oddTime
          pairCount index : ℝ)
    let firstVector :=
      bonnetSineField (I := I) 0 data.loopLength curve first time
    let secondVector :=
      bonnetSineField (I := I) 0 data.loopLength curve second time
    have htangent : Continuous
        (fun coefficients : ℝ × ℝ =>
          coefficients.1 • firstVector + coefficients.2 • secondVector) :=
      (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)
    apply continuous_iff_continuousAt.mpr
    intro coefficients
    have horbit :=
      (geodesic_fixedTime_contMDiffAt_two
        (I := I) (M := M) (curve time)
        (coefficients.1 • firstVector +
          coefficients.2 • secondVector) 1).continuousAt
    change ContinuousAt
      ((fun tangent =>
          geodesic (I := I) (M := M) (curve time) tangent 1) ∘
        (fun current : ℝ × ℝ =>
          current.1 • firstVector + current.2 • secondVector))
      coefficients
    exact ContinuousAt.comp (x := coefficients)
      horbit htangent.continuousAt

omit [CompleteSpace E] [Nonempty M] in
theorem twoBonnetSampledVariationDisk_based
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (coefficients : ℝ × ℝ) :
    AlternatingBasedBrokenLoop.IsBasedVertexData base
      (twoBonnetSampledVariationDisk
        (I := I) data first second coefficients) := by
  let curve :=
    geodesic (I := I) (M := M)
      (data.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data)
  let field : FieldAlong (I := I) curve := fun time =>
    coefficients.1 •
        bonnetSineField (I := I) 0 data.loopLength curve first time +
      coefficients.2 •
        bonnetSineField (I := I) 0 data.loopLength curve second time
  have hloopLength : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  have hzeroSample :=
    sampledVariation_zero_eq_energyCritical_vertices_unit
      (I := I) (M := M) data field
  have hcurveSource : curve 0 = base := by
    have hsource := congrArg
      (fun vertices =>
        vertices.1 (0 : Fin (pairCount + 2))) hzeroSample
    change fieldGeodesicVariation
        (I := I) (M := M) curve field 0
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount 0 : ℝ)) =
      data.vertices.1 0 at hsource
    rw [Submission.SphereTheorem.FillingSampling.evenTime_zero,
      Set.Icc.coe_zero, mul_zero,
      fieldGeodesicVariation_zero] at hsource
    exact hsource.trans data.based.1
  have hcurveTarget : curve data.loopLength = base := by
    have htarget := congrArg
      (fun vertices =>
        vertices.1 (Fin.last (pairCount + 1))) hzeroSample
    change fieldGeodesicVariation
        (I := I) (M := M) curve field 0
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount (Fin.last (pairCount + 1)) : ℝ)) =
      data.vertices.1 (Fin.last (pairCount + 1)) at htarget
    rw [Submission.SphereTheorem.FillingSampling.evenTime_last,
      Set.Icc.coe_one, mul_one,
      fieldGeodesicVariation_zero] at htarget
    exact htarget.trans data.based.2
  have hfieldSource : field 0 = 0 := by
    dsimp only [field]
    rw [bonnetSineField_source (I := I) 0 data.loopLength curve first,
      bonnetSineField_source (I := I) 0 data.loopLength curve second]
    simp
  have hfieldTarget : field data.loopLength = 0 := by
    dsimp only [field]
    rw [bonnetSineField_last (I := I) hloopLength curve first,
      bonnetSineField_last (I := I) hloopLength curve second]
    simp
  constructor
  · unfold twoBonnetSampledVariationDisk
      sampledFieldGeodesicVariationVertices
    change fieldGeodesicVariation
        (I := I) (M := M) curve field 1
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount 0 : ℝ)) = base
    rw [Submission.SphereTheorem.FillingSampling.evenTime_zero,
      Set.Icc.coe_zero, mul_zero,
      fieldGeodesicVariation_fixed_of_field_eq_zero
        (I := I) curve field 0 hfieldSource]
    exact hcurveSource
  · unfold twoBonnetSampledVariationDisk
      sampledFieldGeodesicVariationVertices
    change fieldGeodesicVariation
        (I := I) (M := M) curve field 1
          (data.loopLength *
            (Submission.SphereTheorem.FillingSampling.evenTime
              pairCount (Fin.last (pairCount + 1)) : ℝ)) = base
    rw [Submission.SphereTheorem.FillingSampling.evenTime_last,
      Set.Icc.coe_one, mul_one,
      fieldGeodesicVariation_fixed_of_field_eq_zero
        (I := I) curve field data.loopLength hfieldTarget]
    exact hcurveTarget

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_twoBonnetSampledVariationDisk_energy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (hdisk : Continuous
      (twoBonnetSampledVariationDisk (I := I) data first second)) :
    Continuous (fun coefficients =>
      GlobalEnergyReplacement.vertexDataEnergy
        (twoBonnetSampledVariationDisk
          (I := I) data first second coefficients)) :=
  (GlobalEnergyReplacement.continuous_vertexDataEnergy
    (M := M) (pairCount + 1)).comp hdisk

theorem exists_continuous_twoBonnetSampledVariationDisk
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin : ℝ,
      Continuous
          (twoBonnetSampledVariationDisk
            (I := I) data first second) ∧
      twoBonnetSampledVariationDisk
          (I := I) data first second (0, 0) = data.vertices ∧
      0 < margin ∧
      (∀ firstCoefficient secondCoefficient,
        firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0 →
        indexForm (I := I) (M := M) cov htor
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            0 data.loopLength
            (KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              first second firstCoefficient secondCoefficient)
            (KlingenbergIndex.twoBonnetSineField
              (I := I) 0 data.loopLength
              (geodesic (I := I) (M := M)
                (data.oddTriple 0).initial.1
                (energyCriticalOrbitUnitVelocity (I := I) data))
              first second firstCoefficient secondCoefficient) ≤
          -margin *
            (firstCoefficient ^ 2 + secondCoefficient ^ 2)) ∧
      ∀ firstCoefficient secondCoefficient,
        firstCoefficient ≠ 0 ∨ secondCoefficient ≠ 0 →
        ∀ᶠ parameter in 𝓝[≠] (0 : ℝ),
          GlobalEnergyReplacement.vertexDataEnergy
              (twoBonnetSampledVariationDisk
                (I := I) data first second
                  (parameter * firstCoefficient,
                    parameter * secondCoefficient)) <
            GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
  obtain ⟨first, second, margin, _hfirstParallel, _hsecondParallel,
      hmargin, hbound, hdecrease⟩ :=
    exists_twoBonnetSampledEnergyDetour
      (I := I) (M := M) hdim cov htor hmet hpinch data hpi
  refine ⟨first, second, margin,
    continuous_twoBonnetSampledVariationDisk
      (I := I) (M := M) data first second,
    twoBonnetSampledVariationDisk_zero
      (I := I) (M := M) data first second,
    hmargin, hbound, ?_⟩
  intro firstCoefficient secondCoefficient hcoefficients
  filter_upwards
      [hdecrease firstCoefficient secondCoefficient hcoefficients]
      with parameter hparameter
  rw [twoBonnetSampledVariationDisk_radial
    (I := I) (M := M) data first second
      (firstCoefficient, secondCoefficient) parameter]
  exact hparameter

structure StrictLowerDiskBoundary
    {X : Type*} [TopologicalSpace X]
    (energy : X → ℝ) (center : X) where
  disk : ℝ × ℝ → X
  radius : ℝ
  radius_pos : 0 < radius
  continuous_disk : Continuous disk
  disk_zero : disk (0, 0) = center
  boundary_lt : ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) radius,
    energy (disk coefficients) < energy center

namespace StrictLowerDiskBoundary

variable {X : Type*} [TopologicalSpace X]
  {energy : X → ℝ} {center : X}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem boundary_isPathConnected
    (boundary : StrictLowerDiskBoundary energy center) :
    IsPathConnected
    (boundary.disk '' Metric.sphere (0 : ℝ × ℝ) boundary.radius) := by
  apply IsPathConnected.image
    (isPathConnected_sphere
      (E := ℝ × ℝ) (by
        rw [← Module.finrank_eq_rank ℝ (ℝ × ℝ)]
        norm_num [Module.finrank_prod, Module.finrank_self])
      0 boundary.radius_pos.le)
  exact boundary.continuous_disk

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem boundary_subset_strictLower
    (boundary : StrictLowerDiskBoundary energy center) :
    boundary.disk '' Metric.sphere (0 : ℝ × ℝ) boundary.radius ⊆
      {point | energy point < energy center} := by
  rintro point ⟨coefficients, hcoefficients, rfl⟩
  exact boundary.boundary_lt coefficients hcoefficients

end StrictLowerDiskBoundary

structure StrictLowerDiskWindow
    {X : Type*} [TopologicalSpace X]
    (energy : X → ℝ) (center : X) where
  disk : ℝ × ℝ → X
  window : ℝ
  window_pos : 0 < window
  continuous_disk : Continuous disk
  disk_zero : disk (0, 0) = center
  boundary_lt :
    ∀ radius, 0 < radius → radius < window →
      ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) radius,
        energy (disk coefficients) < energy center

namespace StrictLowerDiskWindow

variable {X : Type*} [TopologicalSpace X]
  {energy : X → ℝ} {center : X}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def boundary
    (detour : StrictLowerDiskWindow energy center)
    (radius : ℝ) (hradius : 0 < radius) (hradiusWindow : radius < detour.window) :
    StrictLowerDiskBoundary energy center where
  disk := detour.disk
  radius := radius
  radius_pos := hradius
  continuous_disk := detour.continuous_disk
  disk_zero := detour.disk_zero
  boundary_lt := detour.boundary_lt radius hradius hradiusWindow

end StrictLowerDiskWindow

structure BufferedStrictLowerDiskWindow
    {X : Type*} [PseudoMetricSpace X]
    (compactSet : Set X) (energy : X → ℝ) (center : X)
    extends StrictLowerDiskWindow energy center where
  eventually_mem :
    ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ), disk coefficients ∈ compactSet

namespace BufferedStrictLowerDiskWindow

variable {X : Type*} [PseudoMetricSpace X]
  {compactSet : Set X} {energy : X → ℝ} {center : X}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_boundary_subset_neighborhood
    (detour : BufferedStrictLowerDiskWindow compactSet energy center)
    {neighborhood : Set X} (hneighborhood : neighborhood ∈ 𝓝 center) :
    ∃ radius > 0, radius < detour.window ∧
      detour.disk '' Metric.sphere (0 : ℝ × ℝ) radius ⊆
        neighborhood ∩ compactSet ∩ {point | energy point < energy center} := by
  have hnear :
      ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
        detour.disk coefficients ∈ neighborhood := by
    apply detour.continuous_disk.continuousAt
    change neighborhood ∈ 𝓝 (detour.disk (0, 0))
    rw [detour.disk_zero]
    exact hneighborhood
  have hgood :
      {coefficients : ℝ × ℝ |
        detour.disk coefficients ∈ neighborhood ∧
          detour.disk coefficients ∈ compactSet} ∈
        𝓝 (0 : ℝ × ℝ) := by
    exact hnear.and detour.eventually_mem
  obtain ⟨rawRadius, hrawRadius, hball⟩ :=
    Metric.mem_nhds_iff.mp hgood
  let radius := min rawRadius detour.window / 2
  have hminPositive : 0 < min rawRadius detour.window :=
    lt_min hrawRadius detour.window_pos
  have hradius : 0 < radius := div_pos hminPositive (by norm_num)
  have hradiusRaw : radius < rawRadius := by
    dsimp only [radius]
    have hminLe : min rawRadius detour.window ≤ rawRadius := min_le_left _ _
    linarith
  have hradiusWindow : radius < detour.window := by
    dsimp only [radius]
    have hminLe : min rawRadius detour.window ≤ detour.window := min_le_right _ _
    linarith
  refine ⟨radius, hradius, hradiusWindow, ?_⟩
  rintro point ⟨coefficients, hcoefficients, rfl⟩
  have hdistance : dist coefficients 0 = radius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hcoefficients
  have hcoefficientsBall :
      coefficients ∈ Metric.ball (0 : ℝ × ℝ) rawRadius := by
    simpa only [Metric.mem_ball, dist_zero_right, hdistance] using hradiusRaw
  obtain ⟨hneighborhoodMem, hcompactMem⟩ := hball hcoefficientsBall
  exact ⟨⟨hneighborhoodMem, hcompactMem⟩,
    detour.boundary_lt radius hradius hradiusWindow
      coefficients hcoefficients⟩

end BufferedStrictLowerDiskWindow

theorem exists_twoBonnetStrictLowerDiskWindow
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ detour :
        StrictLowerDiskWindow
        (fun vertices :
            AlternatingBasedBrokenLoop.VertexData
              (M := M) (pairCount + 1) =>
          GlobalEnergyReplacement.vertexDataEnergy vertices)
        data.vertices,
        detour.disk =
          twoBonnetSampledVariationDisk (I := I) data first second := by
  obtain ⟨first, second, parameterRadius,
      hfirstParallel, hsecondParallel, hparameterRadius, hdecrease⟩ :=
    exists_twoBonnet_uniform_energy_decrease
      (I := I) (M := M) hdim cov htor hmet hpinch data hpi
  refine ⟨first, second, {
    disk := twoBonnetSampledVariationDisk
      (I := I) data first second
    window := parameterRadius
    window_pos := hparameterRadius
    continuous_disk :=
      continuous_twoBonnetSampledVariationDisk
        (I := I) (M := M) data first second
    disk_zero :=
      twoBonnetSampledVariationDisk_zero
        (I := I) (M := M) data first second
    boundary_lt := ?_ }, rfl⟩
  intro detourRadius hdetourRadius hdetourWindow
  intro coefficients hcoefficients
  let unitCoefficients : ℝ × ℝ :=
    detourRadius⁻¹ • coefficients
  obtain ⟨hunit, hscale⟩ :=
    normalize_coefficientSphere
      detourRadius hdetourRadius coefficients hcoefficients
  let point := (data.oddTriple 0).initial.1
  let velocity := energyCriticalOrbitUnitVelocity (I := I) data
  let curve := geodesic (I := I) (M := M) point velocity
  let field :=
    KlingenbergIndex.twoBonnetSineField
      (I := I) 0 data.loopLength curve first second
        unitCoefficients.1 unitCoefficients.2
  have hlast : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  obtain ⟨hstate, _hstationary⟩ :=
    twoBonnetSineField_regular_and_stationary
      (I := I) (M := M) cov htor hmet point velocity hlast
        first second hfirstParallel hsecondParallel
        unitCoefficients.1 unitCoefficients.2
  have hcontinuousDecrease :
      fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field
          0 data.loopLength detourRadius <
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field
          0 data.loopLength 0 := by
    simpa only [curve, field, point, velocity] using
      hdecrease detourRadius hdetourRadius hdetourWindow
        unitCoefficients hunit
  have hdisk :
      twoBonnetSampledVariationDisk
          (I := I) data first second coefficients =
        sampledFieldGeodesicVariationVertices
          (I := I) pairCount curve field
            data.loopLength detourRadius := by
    have hradial :=
      twoBonnetSampledVariationDisk_radial
        (I := I) (M := M) data first second
          unitCoefficients detourRadius
    rw [hscale] at hradial
    simpa only [curve, field, point, velocity] using hradial
  have hmajorization :=
    sampledVariation_energy_le
      (I := I) (M := M) pairCount curve field hstate
        hlast detourRadius
  have hcenter :=
    sampledVariation_energy_zero_eq_unit
      (I := I) (M := M) cov htor hmet data field hstate
  have hsampleZero :=
    sampledVariation_zero_eq_energyCritical_vertices_unit
      (I := I) (M := M) data field
  calc
    GlobalEnergyReplacement.vertexDataEnergy
        (twoBonnetSampledVariationDisk
          (I := I) data first second coefficients) =
        GlobalEnergyReplacement.vertexDataEnergy
          (sampledFieldGeodesicVariationVertices
            (I := I) pairCount curve field
              data.loopLength detourRadius) := by
      rw [hdisk]
    _ ≤ data.loopLength *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field
            0 data.loopLength detourRadius :=
      hmajorization
    _ < data.loopLength *
        fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field
            0 data.loopLength 0 :=
      mul_lt_mul_of_pos_left hcontinuousDecrease hlast
    _ =
        GlobalEnergyReplacement.vertexDataEnergy
          (sampledFieldGeodesicVariationVertices
            (I := I) pairCount curve field data.loopLength 0) := by
      simpa only [curve, point, velocity] using hcenter.symm
    _ = GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
      rw [hsampleZero]

theorem nonempty_twoBonnetStrictLowerDiskBoundary
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched (I := I) (M := M) cov)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (hpi : Real.pi ≤ data.loopLength) :
    Nonempty
      (StrictLowerDiskBoundary
        (fun vertices :
            AlternatingBasedBrokenLoop.VertexData
              (M := M) (pairCount + 1) =>
          GlobalEnergyReplacement.vertexDataEnergy vertices)
        data.vertices) := by
  obtain ⟨_first, _second, detour, _hdisk⟩ :=
    exists_twoBonnetStrictLowerDiskWindow
      (I := I) (M := M) hdim cov htor hmet hpinch data hpi
  let radius := detour.window / 2
  have hradius : 0 < radius := div_pos detour.window_pos (by norm_num)
  have hradiusWindow : radius < detour.window := by
    dsimp only [radius]
    linarith [detour.window_pos]
  exact ⟨detour.boundary radius hradius hradiusWindow⟩

omit [Nonempty M] in
theorem eventually_expMapEndpointCoordinateEnergy_eq_logDistance_sq
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent))
    (htangent : ‖tangent‖ < globalInjectivityRadius (I := I) (M := M)) :
    ∀ᶠ coordinate in 𝓝
        (LongHomotopy.expMapEndpointTargetCoordinate
          (I := I) (M := M) p tangent),
      LongHomotopy.expMapEndpointCoordinateEnergy
          (I := I) (M := M) p tangent hinjective coordinate =
        dist (LongHomotopy.expMapEndpointCoordinateLogState
            (I := I) (M := M) p tangent hinjective coordinate).1
          (expMap (I := I) (M := M)
            (LongHomotopy.expMapEndpointCoordinateLogState
              (I := I) (M := M) p tangent hinjective coordinate).1
            (LongHomotopy.expMapEndpointCoordinateLogState
              (I := I) (M := M) p tangent hinjective coordinate).2) ^ 2 := by
  let logState := LongHomotopy.expMapEndpointCoordinateLogState
    (I := I) (M := M) p tangent hinjective
  let center := LongHomotopy.expMapEndpointTargetCoordinate
    (I := I) (M := M) p tangent
  have hlogContinuous : ContinuousAt logState center :=
    (LongHomotopy.expMapEndpointCoordinateLogState_contMDiffAt
      (I := I) (M := M) p tangent hinjective).continuousAt
  have hnormContinuous :
      ContinuousAt (fun coordinate => ‖(logState coordinate).2‖) center :=
    (tangentNorm_continuous (I := I) (M := M)).continuousAt.comp
      hlogContinuous
  have hcenterState :
      logState center = (⟨p, tangent⟩ : TangentBundle I M) :=
    LongHomotopy.expMapEndpointCoordinateLogState_center
      (I := I) (M := M) p tangent hinjective
  have hnormEventually :
      ∀ᶠ coordinate in 𝓝 center,
        ‖(logState coordinate).2‖ <
          globalInjectivityRadius (I := I) (M := M) := by
    apply hnormContinuous.eventually_lt continuousAt_const
    rw [hcenterState]
    exact htangent
  filter_upwards [hnormEventually] with coordinate hcoordinate
  have hminimizing :=
    isMinimizingExpMapVector_of_norm_lt_globalInjectivityRadius
      (I := I) (M := M) (logState coordinate).1
        (logState coordinate).2 hcoordinate
  unfold LongHomotopy.expMapEndpointCoordinateEnergy tangentEnergy
  change inner ℝ (logState coordinate).2 (logState coordinate).2 = _
  rw [real_inner_self_eq_norm_sq]
  unfold IsMinimizingExpMapVector at hminimizing
  rw [hminimizing]

omit [Nonempty M] in
theorem eventually_expMapEndpointCoordinateEnergy_eq_decodedDistance_sq
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent))
    (htangent : ‖tangent‖ < globalInjectivityRadius (I := I) (M := M)) :
    ∀ᶠ coordinate in 𝓝
        (LongHomotopy.expMapEndpointTargetCoordinate
          (I := I) (M := M) p tangent),
      LongHomotopy.expMapEndpointCoordinateEnergy
          (I := I) (M := M) p tangent hinjective coordinate =
        dist
          (LongHomotopy.expMapEndpointDecodedPair
            (I := I) (M := M) p tangent coordinate).1
          (LongHomotopy.expMapEndpointDecodedPair
            (I := I) (M := M) p tangent coordinate).2 ^ 2 := by
  filter_upwards [
    eventually_expMapEndpointCoordinateEnergy_eq_logDistance_sq
      (I := I) (M := M) p tangent hinjective htangent,
    LongHomotopy.eventually_expMapEndpointCoordinateLogState_endpoints_eq_decoded
      (I := I) (M := M) p tangent hinjective] with coordinate henergy hendpoints
  rw [← congrArg Prod.fst hendpoints, ← congrArg Prod.snd hendpoints]
  exact henergy

namespace CriticalOrbitCoordinateEnergy

open PolygonHomotopy.FillingSampling

noncomputable abbrev EdgeIndex (count : ℕ) := Sum (Fin count) (Fin count)

noncomputable abbrev VertexIndex (count : ℕ) := Sum (Fin (count + 1)) (Fin count)

noncomputable abbrev BasedCoordinate (pairCount : ℕ) :=
  (Fin pairCount → E) × (Fin (pairCount + 1) → E)

noncomputable def source {count : ℕ} :
    EdgeIndex count → VertexIndex count
  | Sum.inl index => Sum.inl index.castSucc
  | Sum.inr index => Sum.inr index

noncomputable def target {count : ℕ} :
    EdgeIndex count → VertexIndex count
  | Sum.inl index => Sum.inr index
  | Sum.inr index => Sum.inl index.succ

noncomputable def point
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    VertexIndex (pairCount + 1) → M
  | Sum.inl index => data.replaced.1 index
  | Sum.inr index => data.replaced.2 index

noncomputable def basedCenterCoordinates
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    BasedCoordinate (E := E) pairCount :=
  (fun index =>
      extChartAt I (data.replaced.1 index.castSucc.succ)
        (data.replaced.1 index.castSucc.succ),
    fun index =>
      extChartAt I (data.replaced.2 index) (data.replaced.2 index))

noncomputable def extendBasedCoordinates
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : BasedCoordinate (E := E) pairCount) :
    VertexIndex (pairCount + 1) → E
  | Sum.inl index =>
      Fin.cases
        (extChartAt I (data.replaced.1 0) (data.replaced.1 0))
        (Fin.lastCases
          (extChartAt I
            (data.replaced.1 (Fin.last (pairCount + 1)))
            (data.replaced.1 (Fin.last (pairCount + 1))))
          (fun interior => coordinates.1 interior))
        index
  | Sum.inr index => coordinates.2 index

omit [CompleteSpace E] [Nonempty M] in
theorem extendBasedCoordinates_center
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    extendBasedCoordinates data (basedCenterCoordinates data) =
      FiniteEdgeCoordinateEnergy.centerCoordinates
        (I := I) (point data) := by
  funext vertex
  cases vertex with
  | inl index =>
      refine Fin.cases ?_
        (Fin.lastCases ?_ fun interior => ?_) index
      · simp [extendBasedCoordinates,
          FiniteEdgeCoordinateEnergy.centerCoordinates, point]
      · simp only [extendBasedCoordinates, Fin.cases_succ,
          Fin.lastCases_last,
          FiniteEdgeCoordinateEnergy.centerCoordinates, point]
        rw [show (Fin.last pairCount).succ =
          Fin.last (pairCount + 1) by rfl]
      · simp [extendBasedCoordinates, basedCenterCoordinates,
          FiniteEdgeCoordinateEnergy.centerCoordinates, point]
  | inr index =>
      rfl

omit [CompleteSpace E] [Nonempty M] in
theorem extendBasedCoordinates_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : BasedCoordinate (E := E) pairCount) :
    ContDiffAt ℝ ∞ (extendBasedCoordinates data) coordinates := by
  apply contDiffAt_pi.mpr
  intro vertex
  cases vertex with
  | inl index =>
      refine Fin.cases ?_
        (Fin.lastCases ?_ fun interior => ?_) index
      · simp only [extendBasedCoordinates, Fin.cases_zero]
        fun_prop
      · simp only [extendBasedCoordinates, Fin.cases_succ,
          Fin.lastCases_last]
        fun_prop
      · simp only [extendBasedCoordinates, Fin.cases_succ,
          Fin.lastCases_castSucc]
        fun_prop
  | inr index =>
      simp only [extendBasedCoordinates]
      fun_prop

noncomputable def leftTangent
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    TangentSpace I (data.replaced.1 index.castSucc) := by
  rw [← (data.oddTriple index).base_eq]
  exact (1 / 2 : ℝ) • (data.oddTriple index).initial.2

omit [CompleteSpace E] [Nonempty M] in
theorem leftTangent_endpoint
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    expMap (I := I) (M := M)
      (data.replaced.1 index.castSucc) (leftTangent data index) =
      data.replaced.2 index := by
  rw [← (data.oddTriple index).base_eq]
  change expMap (I := I) (M := M) _
      ((1 / 2 : ℝ) • (data.oddTriple index).initial.2) = _
  rw [expMap_smul]
  exact (data.oddTriple index).midpoint_eq

noncomputable def rightState
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) : TangentBundle I M :=
  globalGeodesicOrbit (I := I) (M := M)
    (data.oddTriple index).initial (1 / 2)

noncomputable def rightTangent
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    TangentSpace I (data.replaced.2 index) := by
  rw [← (data.oddTriple index).midpoint_eq]
  exact (1 / 2 : ℝ) • (rightState data index).2

omit [CompleteSpace E] [Nonempty M] in
theorem rightTangent_endpoint
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    expMap (I := I) (M := M)
      (data.replaced.2 index) (rightTangent data index) =
      data.replaced.1 index.succ := by
  rw [← (data.oddTriple index).midpoint_eq]
  change expMap (I := I) (M := M) (rightState data index).1
      ((1 / 2 : ℝ) • (rightState data index).2) = _
  rw [expMap_smul]
  change (globalGeodesicOrbit (I := I) (M := M)
    (rightState data index) (1 / 2)).1 = _
  rw [show rightState data index =
      globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple index).initial (1 / 2) by rfl]
  rw [globalGeodesicOrbit_add]
  norm_num
  exact (data.oddTriple index).endpoint_eq

omit [CompleteSpace E] [Nonempty M] in
theorem leftTangent_norm
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    ‖leftTangent data index‖ = data.edgeLength := by
  rw [← (data.oddTriple index).base_eq]
  change ‖(1 / 2 : ℝ) • (data.oddTriple index).initial.2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    (data.oddTriple index).norm_eq]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem rightTangent_norm
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    ‖rightTangent data index‖ = data.edgeLength := by
  rw [← (data.oddTriple index).midpoint_eq]
  change ‖(1 / 2 : ℝ) • (rightState data index).2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  rw [show rightState data index =
      globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple index).initial (1 / 2) by rfl]
  rw [globalGeodesicOrbit_snd_norm_eq_initial,
    (data.oddTriple index).norm_eq]
  ring

noncomputable def tangent
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    (edge : EdgeIndex (pairCount + 1)) →
      TangentSpace I (point data (source edge))
  | Sum.inl index => leftTangent data index
  | Sum.inr index => rightTangent data index

noncomputable def geometricData
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    FiniteEdgeCoordinateEnergy.GeometricData
      (I := I) source target (point data) where
  tangent := tangent data
  endpoint := by
    intro edge
    cases edge with
    | inl index => exact leftTangent_endpoint data index
    | inr index => exact rightTangent_endpoint data index
  tangentMap_injective := by
    intro edge
    apply LongHomotopy.expMapTangentMap_injective_of_norm_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
    cases edge with
    | inl index =>
        change ‖leftTangent data index‖ < Real.pi / 2
        rw [leftTangent_norm data index]
        exact data.edgeLength_le_radius.trans_lt hradiusPi
    | inr index =>
        change ‖rightTangent data index‖ < Real.pi / 2
        rw [rightTangent_norm data index]
        exact data.edgeLength_le_radius.trans_lt hradiusPi

omit [CompleteSpace E] [Nonempty M] in
theorem tangent_norm
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (edge : EdgeIndex (pairCount + 1)) :
    ‖tangent data edge‖ = data.edgeLength := by
  cases edge with
  | inl index =>
      change ‖leftTangent data index‖ = data.edgeLength
      exact leftTangent_norm data index
  | inr index =>
      change ‖rightTangent data index‖ = data.edgeLength
      exact rightTangent_norm data index

noncomputable def coordinateEnergy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    (VertexIndex (pairCount + 1) → E) → ℝ := fun coordinates =>
  ((pairCount + 1 : ℕ) : ℝ) *
    FiniteEdgeCoordinateEnergy.geometricValue
      (geometricData data cov htor hmet hpinch hradiusPi) coordinates

noncomputable def decodedPoint
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : VertexIndex (pairCount + 1) → E)
    (vertex : VertexIndex (pairCount + 1)) : M :=
  (extChartAt I (point data vertex)).symm (coordinates vertex)

noncomputable def decodedEdgeValue
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : VertexIndex (pairCount + 1) → E) : ℝ :=
  ∑ edge : EdgeIndex (pairCount + 1),
    dist (decodedPoint data coordinates (source edge))
      (decodedPoint data coordinates (target edge)) ^ 2

noncomputable def decodedVertices
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : VertexIndex (pairCount + 1) → E) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  (fun index => decodedPoint data coordinates (Sum.inl index),
    fun index => decodedPoint data coordinates (Sum.inr index))

omit [CompleteSpace E] [Nonempty M] in
theorem decodedVertices_center
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    decodedVertices data
        (FiniteEdgeCoordinateEnergy.centerCoordinates
          (I := I) (point data)) =
      data.replaced := by
  apply Prod.ext
  · funext index
    simp [decodedVertices, decodedPoint,
      FiniteEdgeCoordinateEnergy.centerCoordinates, point]
  · funext index
    simp [decodedVertices, decodedPoint,
      FiniteEdgeCoordinateEnergy.centerCoordinates, point]

noncomputable def basedDecodedVertices
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : BasedCoordinate (E := E) pairCount) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  decodedVertices data (extendBasedCoordinates data coordinates)

noncomputable def basedEncodeVertices
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (vertices :
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1)) :
    BasedCoordinate (E := E) pairCount :=
  (fun index =>
      extChartAt I (data.replaced.1 index.castSucc.succ)
        (vertices.1 index.castSucc.succ),
    fun index =>
      extChartAt I (data.replaced.2 index) (vertices.2 index))

omit [CompleteSpace E] [Nonempty M] in
theorem basedEncodeVertices_replaced
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    basedEncodeVertices data data.replaced =
      basedCenterCoordinates data := by
  rfl

theorem basedEncodeVertices_continuousAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    ContinuousAt (basedEncodeVertices data) data.replaced := by
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro index
    exact ContinuousAt.comp
      (x := data.replaced)
      (f := fun vertices :
          AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) =>
        vertices.1 index.castSucc.succ)
      (g := extChartAt I (data.replaced.1 index.castSucc.succ))
      (continuousAt_extChartAt'
        (mem_extChartAt_source
          (data.replaced.1 index.castSucc.succ)))
      (((continuous_apply index.castSucc.succ).comp
        continuous_fst).continuousAt)
  · apply continuousAt_pi.mpr
    intro index
    exact ContinuousAt.comp
      (x := data.replaced)
      (f := fun vertices :
          AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) =>
        vertices.2 index)
      (g := extChartAt I (data.replaced.2 index))
      (continuousAt_extChartAt'
        (mem_extChartAt_source (data.replaced.2 index)))
      (((continuous_apply index).comp continuous_snd).continuousAt)

omit [CompleteSpace E] [Nonempty M] in
theorem replaced_eq_vertices
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    data.replaced = data.vertices := by
  exact data.critical.1.replaceOddVertices_eq
    (I := I) radius edgeBound hradius hglobal data.two_edgeBound_le
      data.fine

omit [CompleteSpace E] [Nonempty M] in
theorem basedDecodedVertices_center
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    basedDecodedVertices data (basedCenterCoordinates data) =
      data.replaced := by
  unfold basedDecodedVertices
  rw [extendBasedCoordinates_center data, decodedVertices_center data]

omit [CompleteSpace E] [Nonempty M] in
theorem basedDecodedVertices_based
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : BasedCoordinate (E := E) pairCount) :
    AlternatingBasedBrokenLoop.IsBasedVertexData base
      (basedDecodedVertices data coordinates) := by
  have hreplacedBased :
      AlternatingBasedBrokenLoop.IsBasedVertexData base data.replaced := by
    rw [replaced_eq_vertices data]
    exact data.based
  constructor
  · unfold basedDecodedVertices decodedVertices decodedPoint
    simp only [extendBasedCoordinates, Fin.cases_zero]
    calc
      (extChartAt I (data.replaced.1 0)).symm
          (extChartAt I (data.replaced.1 0) (data.replaced.1 0)) =
          data.replaced.1 0 :=
        (extChartAt I (data.replaced.1 0)).left_inv
          (mem_extChartAt_source (data.replaced.1 0))
      _ = base := hreplacedBased.1
  · change decodedPoint data (extendBasedCoordinates data coordinates)
      (Sum.inl (Fin.last (pairCount + 1))) = base
    have hpoint :
        point data (Sum.inl (Fin.last (pairCount + 1))) =
          data.replaced.1 (Fin.last (pairCount + 1)) := rfl
    have hcoordinate :
        extendBasedCoordinates data coordinates
            (Sum.inl (Fin.last (pairCount + 1))) =
          extChartAt I
            (data.replaced.1 (Fin.last (pairCount + 1)))
            (data.replaced.1 (Fin.last (pairCount + 1))) := by
      have hindex :
          Fin.last (pairCount + 1) = (Fin.last pairCount).succ := by
        apply Fin.ext
        rfl
      have hterminal :
          extendBasedCoordinates data coordinates
              (Sum.inl (Fin.last pairCount).succ) =
            extChartAt I
              (data.replaced.1 (Fin.last (pairCount + 1)))
              (data.replaced.1 (Fin.last (pairCount + 1))) := by
        simp only [extendBasedCoordinates, Fin.cases_succ,
          Fin.lastCases_last]
      calc
        extendBasedCoordinates data coordinates
            (Sum.inl (Fin.last (pairCount + 1))) =
            extendBasedCoordinates data coordinates
              (Sum.inl (Fin.last pairCount).succ) :=
          congrArg
            (fun index =>
              extendBasedCoordinates data coordinates (Sum.inl index))
            hindex
        _ = extChartAt I
              (data.replaced.1 (Fin.last (pairCount + 1)))
              (data.replaced.1 (Fin.last (pairCount + 1))) :=
          hterminal
    unfold decodedPoint
    rw [hpoint, hcoordinate]
    calc
      (extChartAt I
          (data.replaced.1 (Fin.last (pairCount + 1)))).symm
            (extChartAt I
              (data.replaced.1 (Fin.last (pairCount + 1)))
              (data.replaced.1 (Fin.last (pairCount + 1)))) =
          data.replaced.1 (Fin.last (pairCount + 1)) :=
        (extChartAt I
          (data.replaced.1 (Fin.last (pairCount + 1)))).left_inv
            (mem_extChartAt_source
              (data.replaced.1 (Fin.last (pairCount + 1))))
      _ = base := hreplacedBased.2

theorem basedDecodedVertices_continuousAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    ContinuousAt (basedDecodedVertices data)
      (basedCenterCoordinates data) := by
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro index
    refine Fin.cases ?_
      (Fin.lastCases ?_ fun interior => ?_) index
    · simp only [basedDecodedVertices, decodedVertices, decodedPoint]
      simp only [extendBasedCoordinates, Fin.cases_zero]
      fun_prop
    · simp only [basedDecodedVertices, decodedVertices, decodedPoint]
      simp only [extendBasedCoordinates, Fin.cases_succ,
        Fin.lastCases_last]
      fun_prop
    · simp only [basedDecodedVertices, decodedVertices, decodedPoint]
      simp only [extendBasedCoordinates, Fin.cases_succ,
        Fin.lastCases_castSucc]
      have hprojection : ContinuousAt
          (fun coordinates : BasedCoordinate (E := E) pairCount =>
            coordinates.1 interior)
          (basedCenterCoordinates data) :=
        (((continuous_apply interior).comp continuous_fst).continuousAt)
      have hcenter :
          (basedCenterCoordinates data).1 interior =
            extChartAt I (data.replaced.1 interior.castSucc.succ)
              (data.replaced.1 interior.castSucc.succ) := rfl
      have houter : ContinuousAt
          (extChartAt I
            (data.replaced.1 interior.castSucc.succ)).symm
          ((basedCenterCoordinates data).1 interior) := by
        rw [hcenter]
        exact continuousAt_extChartAt_symm
          (data.replaced.1 interior.castSucc.succ)
      exact ContinuousAt.comp
        (f := fun coordinates : BasedCoordinate (E := E) pairCount =>
          coordinates.1 interior)
        (g := (extChartAt I
          (data.replaced.1 interior.castSucc.succ)).symm)
        houter hprojection
  · apply continuousAt_pi.mpr
    intro index
    simp only [basedDecodedVertices, decodedVertices, decodedPoint]
    simp only [extendBasedCoordinates]
    have hprojection : ContinuousAt
        (fun coordinates : BasedCoordinate (E := E) pairCount =>
          coordinates.2 index)
        (basedCenterCoordinates data) :=
      (((continuous_apply index).comp continuous_snd).continuousAt)
    have hcenter :
        (basedCenterCoordinates data).2 index =
          extChartAt I (data.replaced.2 index)
            (data.replaced.2 index) := rfl
    have houter : ContinuousAt
        (extChartAt I (data.replaced.2 index)).symm
        ((basedCenterCoordinates data).2 index) := by
      rw [hcenter]
      exact continuousAt_extChartAt_symm (data.replaced.2 index)
    exact ContinuousAt.comp
      (f := fun coordinates : BasedCoordinate (E := E) pairCount =>
        coordinates.2 index)
      (g := (extChartAt I (data.replaced.2 index)).symm)
      houter hprojection

noncomputable def basedCoordinateTargetSet
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    Set (BasedCoordinate (E := E) pairCount) :=
  {coordinates |
    (∀ index : Fin pairCount,
      coordinates.1 index ∈
        (extChartAt I
          (data.replaced.1 index.castSucc.succ)).target) ∧
    (∀ index : Fin (pairCount + 1),
      coordinates.2 index ∈
        (extChartAt I (data.replaced.2 index)).target)}

theorem basedDecodedVertices_continuousOn
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    ContinuousOn (basedDecodedVertices data)
      (basedCoordinateTargetSet data) := by
  apply ContinuousOn.prodMk
  · exact continuousOn_pi.2 fun index => by
      refine Fin.cases ?_
        (Fin.lastCases ?_ fun interior => ?_) index
      · simp only [basedDecodedVertices, decodedVertices, decodedPoint,
          extendBasedCoordinates, Fin.cases_zero]
        exact continuousOn_const
      · simp only [basedDecodedVertices, decodedVertices, decodedPoint,
          extendBasedCoordinates, Fin.cases_succ, Fin.lastCases_last]
        exact continuousOn_const
      · simp only [basedDecodedVertices, decodedVertices, decodedPoint,
          extendBasedCoordinates, Fin.cases_succ, Fin.lastCases_castSucc]
        exact
          (continuousOn_extChartAt_symm
            (data.replaced.1 interior.castSucc.succ)).comp
            (((continuous_apply interior).comp continuous_fst).continuousOn)
            (fun coordinates
              (hcoordinates : coordinates ∈ basedCoordinateTargetSet data) =>
                hcoordinates.1 interior)
  · exact continuousOn_pi.2 fun index => by
      simp only [basedDecodedVertices, decodedVertices, decodedPoint,
        extendBasedCoordinates]
      exact
        (continuousOn_extChartAt_symm (data.replaced.2 index)).comp
          (((continuous_apply index).comp continuous_snd).continuousOn)
          (fun coordinates
            (hcoordinates : coordinates ∈ basedCoordinateTargetSet data) =>
              hcoordinates.2 index)

omit [CompleteSpace E] [Nonempty M] in
theorem basedCoordinateTargetSet_mem_nhds
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    basedCoordinateTargetSet data ∈
      𝓝 (basedCenterCoordinates data) := by
  have heven :
      ∀ᶠ coordinates in 𝓝 (basedCenterCoordinates data),
        ∀ index : Fin pairCount,
          coordinates.1 index ∈
            (extChartAt I
              (data.replaced.1 index.castSucc.succ)).target := by
    apply Filter.eventually_all.mpr
    intro index
    exact
      (((continuous_apply index).comp continuous_fst).continuousAt)
        ((isOpen_extChartAt_target
          (data.replaced.1 index.castSucc.succ)).mem_nhds
            (mem_extChartAt_target
              (data.replaced.1 index.castSucc.succ)))
  have hodd :
      ∀ᶠ coordinates in 𝓝 (basedCenterCoordinates data),
        ∀ index : Fin (pairCount + 1),
          coordinates.2 index ∈
            (extChartAt I (data.replaced.2 index)).target := by
    apply Filter.eventually_all.mpr
    intro index
    exact
      (((continuous_apply index).comp continuous_snd).continuousAt)
        ((isOpen_extChartAt_target
          (data.replaced.2 index)).mem_nhds
            (mem_extChartAt_target (data.replaced.2 index)))
  filter_upwards [heven, hodd] with coordinates heven' hodd'
  exact ⟨heven', hodd'⟩

omit [CompleteSpace E] [Nonempty M] in
theorem basedEncodeVertices_basedDecodedVertices_of_mem_target
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    {coordinates : BasedCoordinate (E := E) pairCount}
    (hcoordinates : coordinates ∈ basedCoordinateTargetSet data) :
    basedEncodeVertices data (basedDecodedVertices data coordinates) =
      coordinates := by
  apply Prod.ext
  · funext index
    simp only [basedEncodeVertices, basedDecodedVertices, decodedVertices,
      decodedPoint, extendBasedCoordinates, point, Fin.cases_succ,
      Fin.lastCases_castSucc]
    exact
      (extChartAt I
        (data.replaced.1 index.castSucc.succ)).right_inv
          (hcoordinates.1 index)
  · funext index
    simp only [basedEncodeVertices, basedDecodedVertices, decodedVertices,
      decodedPoint, extendBasedCoordinates, point]
    exact
      (extChartAt I (data.replaced.2 index)).right_inv
        (hcoordinates.2 index)

omit [CompleteSpace E] [Nonempty M] in
theorem eventually_basedEncodeVertices_basedDecodedVertices
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    ∀ᶠ coordinates in 𝓝 (basedCenterCoordinates data),
      basedEncodeVertices data (basedDecodedVertices data coordinates) =
        coordinates := by
  have heven :
      ∀ᶠ coordinates in 𝓝 (basedCenterCoordinates data),
        ∀ index : Fin pairCount,
          coordinates.1 index ∈
            (extChartAt I
              (data.replaced.1 index.castSucc.succ)).target := by
    apply Filter.eventually_all.mpr
    intro index
    have hprojection : Tendsto
        (fun coordinates : BasedCoordinate (E := E) pairCount =>
          coordinates.1 index)
        (𝓝 (basedCenterCoordinates data))
        (𝓝 ((basedCenterCoordinates data).1 index)) :=
      (((continuous_apply index).comp continuous_fst).continuousAt)
    have hcenter :
        (basedCenterCoordinates data).1 index =
          extChartAt I (data.replaced.1 index.castSucc.succ)
            (data.replaced.1 index.castSucc.succ) := rfl
    have htarget :
        (extChartAt I
          (data.replaced.1 index.castSucc.succ)).target ∈
        𝓝 ((basedCenterCoordinates data).1 index) := by
      rw [hcenter]
      exact (isOpen_extChartAt_target
        (data.replaced.1 index.castSucc.succ)).mem_nhds
          (mem_extChartAt_target
            (data.replaced.1 index.castSucc.succ))
    exact hprojection htarget
  have hodd :
      ∀ᶠ coordinates in 𝓝 (basedCenterCoordinates data),
        ∀ index : Fin (pairCount + 1),
          coordinates.2 index ∈
            (extChartAt I (data.replaced.2 index)).target := by
    apply Filter.eventually_all.mpr
    intro index
    have hprojection : Tendsto
        (fun coordinates : BasedCoordinate (E := E) pairCount =>
          coordinates.2 index)
        (𝓝 (basedCenterCoordinates data))
        (𝓝 ((basedCenterCoordinates data).2 index)) :=
      (((continuous_apply index).comp continuous_snd).continuousAt)
    have hcenter :
        (basedCenterCoordinates data).2 index =
          extChartAt I (data.replaced.2 index)
            (data.replaced.2 index) := rfl
    have htarget :
        (extChartAt I (data.replaced.2 index)).target ∈
        𝓝 ((basedCenterCoordinates data).2 index) := by
      rw [hcenter]
      exact (isOpen_extChartAt_target
        (data.replaced.2 index)).mem_nhds
          (mem_extChartAt_target (data.replaced.2 index))
    exact hprojection htarget
  filter_upwards [heven, hodd] with coordinates heven' hodd'
  apply Prod.ext
  · funext index
    simp only [basedEncodeVertices, basedDecodedVertices, decodedVertices,
      decodedPoint, extendBasedCoordinates, point, Fin.cases_succ,
      Fin.lastCases_castSucc]
    exact
      (extChartAt I
        (data.replaced.1 index.castSucc.succ)).right_inv
          (heven' index)
  · funext index
    simp only [basedEncodeVertices, basedDecodedVertices, decodedVertices,
      decodedPoint, extendBasedCoordinates, point]
    exact
      (extChartAt I (data.replaced.2 index)).right_inv
        (hodd' index)

omit [CompleteSpace E] [Nonempty M] in
theorem eventually_basedDecodedVertices_basedEncodeVertices
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    ∀ᶠ vertices in 𝓝 data.replaced,
      AlternatingBasedBrokenLoop.IsBasedVertexData base vertices →
        basedDecodedVertices data (basedEncodeVertices data vertices) =
          vertices := by
  have heven :
      ∀ᶠ vertices in 𝓝 data.replaced,
        ∀ index : Fin pairCount,
          vertices.1 index.castSucc.succ ∈
            (extChartAt I
              (data.replaced.1 index.castSucc.succ)).source := by
    apply Filter.eventually_all.mpr
    intro index
    have hprojection : Tendsto
        (fun vertices :
          AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) =>
            vertices.1 index.castSucc.succ)
        (𝓝 data.replaced)
        (𝓝 (data.replaced.1 index.castSucc.succ)) :=
      (((continuous_apply index.castSucc.succ).comp continuous_fst).continuousAt)
    exact hprojection
      (extChartAt_source_mem_nhds
        (I := I) (data.replaced.1 index.castSucc.succ))
  have hodd :
      ∀ᶠ vertices in 𝓝 data.replaced,
        ∀ index : Fin (pairCount + 1),
          vertices.2 index ∈
            (extChartAt I (data.replaced.2 index)).source := by
    apply Filter.eventually_all.mpr
    intro index
    have hprojection : Tendsto
        (fun vertices :
          AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) =>
            vertices.2 index)
        (𝓝 data.replaced)
        (𝓝 (data.replaced.2 index)) :=
      (((continuous_apply index).comp continuous_snd).continuousAt)
    exact hprojection
      (extChartAt_source_mem_nhds (I := I) (data.replaced.2 index))
  filter_upwards [heven, hodd] with vertices heven' hodd'
  intro hbased
  have hdecodedBased :=
    basedDecodedVertices_based data (basedEncodeVertices data vertices)
  apply Prod.ext
  · funext index
    refine Fin.cases ?_ (Fin.lastCases ?_ fun interior => ?_) index
    · exact hdecodedBased.1.trans hbased.1.symm
    · have hlast :
          (Fin.last pairCount).succ = Fin.last (pairCount + 1) := rfl
      rw [hlast]
      exact hdecodedBased.2.trans hbased.2.symm
    · simp only [basedEncodeVertices, basedDecodedVertices, decodedVertices,
        decodedPoint, extendBasedCoordinates, point, Fin.cases_succ,
        Fin.lastCases_castSucc]
      exact
        (extChartAt I
          (data.replaced.1 interior.castSucc.succ)).left_inv
            (heven' interior)
  · funext index
    simp only [basedEncodeVertices, basedDecodedVertices, decodedVertices,
      decodedPoint, extendBasedCoordinates, point]
    exact
      (extChartAt I (data.replaced.2 index)).left_inv
        (hodd' index)

noncomputable def basedDecodedEnergy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : BasedCoordinate (E := E) pairCount) : ℝ :=
  GlobalEnergyReplacement.vertexDataEnergy
    (basedDecodedVertices data coordinates)

omit [CompleteSpace E] [Nonempty M] in
theorem basedDecodedEnergy_center
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    basedDecodedEnergy data (basedCenterCoordinates data) =
      GlobalEnergyReplacement.vertexDataEnergy data.replaced := by
  unfold basedDecodedEnergy
  rw [basedDecodedVertices_center data]

omit [CompleteSpace E] [Nonempty M] in
theorem decodedEdgeValue_eq_vertexDataSquaredLength
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (coordinates : VertexIndex (pairCount + 1) → E) :
    decodedEdgeValue data coordinates =
      GlobalEnergyReplacement.vertexDataSquaredLength
        (decodedVertices data coordinates) := by
  unfold decodedEdgeValue GlobalEnergyReplacement.vertexDataSquaredLength
  rw [Fintype.sum_sum_type]
  simp only [source, target, decodedVertices]
  rw [← Finset.sum_add_distrib]

omit [Nonempty M] in
theorem eventually_geometricValue_eq_decodedEdgeValue
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ∀ᶠ coordinates in 𝓝
        (FiniteEdgeCoordinateEnergy.centerCoordinates
          (I := I) (point data)),
      FiniteEdgeCoordinateEnergy.geometricValue
          (geometricData data cov htor hmet hpinch hradiusPi) coordinates =
        decodedEdgeValue data coordinates := by
  let geometric :=
    geometricData data cov htor hmet hpinch hradiusPi
  let center :=
    FiniteEdgeCoordinateEnergy.centerCoordinates
      (I := I) (point data)
  change ∀ᶠ coordinates in 𝓝 center,
    FiniteEdgeCoordinateEnergy.geometricValue geometric coordinates =
      decodedEdgeValue data coordinates
  have hedge : ∀ edge : EdgeIndex (pairCount + 1),
      ∀ᶠ coordinates in 𝓝 center,
        FiniteEdgeCoordinateEnergy.geometricEdgeEnergy geometric edge
            (coordinates (source edge), coordinates (target edge)) =
          dist (decodedPoint data coordinates (source edge))
            (decodedPoint data coordinates (target edge)) ^ 2 := by
    intro edge
    have htangent :
        ‖geometric.tangent edge‖ <
          globalInjectivityRadius (I := I) (M := M) := by
      change ‖tangent data edge‖ <
        globalInjectivityRadius (I := I) (M := M)
      rw [tangent_norm data edge]
      exact data.edgeLength_le_radius.trans_lt hglobal
    have hlocal :=
      eventually_expMapEndpointCoordinateEnergy_eq_decodedDistance_sq
        (I := I) (M := M)
        (point data (source edge)) (geometric.tangent edge)
        (geometric.tangentMap_injective edge) htangent
    rw [FiniteEdgeCoordinateEnergy.targetCoordinate_eq_centerPair
      geometric edge] at hlocal
    have hprojection : ContinuousAt
        (fun coordinates : VertexIndex (pairCount + 1) → E =>
          (coordinates (source edge), coordinates (target edge))) center := by
      fun_prop
    filter_upwards [hprojection.tendsto.eventually hlocal] with coordinates
      hcoordinate
    change
      FiniteEdgeCoordinateEnergy.geometricEdgeEnergy geometric edge
          (coordinates (source edge), coordinates (target edge)) =
        dist
          (LongHomotopy.expMapEndpointDecodedPair
            (I := I) (M := M)
            (point data (source edge)) (geometric.tangent edge)
            (coordinates (source edge), coordinates (target edge))).1
          (LongHomotopy.expMapEndpointDecodedPair
            (I := I) (M := M)
            (point data (source edge)) (geometric.tangent edge)
            (coordinates (source edge), coordinates (target edge))).2 ^ 2
      at hcoordinate
    change
      FiniteEdgeCoordinateEnergy.geometricEdgeEnergy geometric edge
          (coordinates (source edge), coordinates (target edge)) =
        dist
          ((extChartAt I (point data (source edge))).symm
            (coordinates (source edge)))
          ((extChartAt I (point data (target edge))).symm
            (coordinates (target edge))) ^ 2
    have hendpoint :
        LongHomotopy.expMapEndpointValue
            (I := I) (M := M)
            (point data (source edge)) (geometric.tangent edge) =
          point data (target edge) := by
      exact geometric.endpoint edge
    unfold LongHomotopy.expMapEndpointDecodedPair at hcoordinate
    dsimp only [Prod.fst, Prod.snd] at hcoordinate
    rw [hendpoint] at hcoordinate
    exact hcoordinate
  have hall :
      ∀ᶠ coordinates in 𝓝 center,
        ∀ edge : EdgeIndex (pairCount + 1),
          FiniteEdgeCoordinateEnergy.geometricEdgeEnergy geometric edge
              (coordinates (source edge), coordinates (target edge)) =
            dist (decodedPoint data coordinates (source edge))
              (decodedPoint data coordinates (target edge)) ^ 2 :=
    Filter.eventually_all.mpr hedge
  filter_upwards [hall] with coordinates hcoordinates
  unfold FiniteEdgeCoordinateEnergy.geometricValue
    FiniteEdgeCoordinateEnergy.value decodedEdgeValue
  apply Finset.sum_congr rfl
  intro edge _
  exact hcoordinates edge

theorem eventually_coordinateEnergy_eq_decodedVertexDataEnergy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ∀ᶠ coordinates in 𝓝
        (FiniteEdgeCoordinateEnergy.centerCoordinates
          (I := I) (point data)),
      coordinateEnergy data cov htor hmet hpinch hradiusPi coordinates =
        GlobalEnergyReplacement.vertexDataEnergy
          (decodedVertices data coordinates) := by
  filter_upwards [
    eventually_geometricValue_eq_decodedEdgeValue
      data cov htor hmet hpinch hradiusPi] with coordinates hcoordinates
  unfold coordinateEnergy GlobalEnergyReplacement.vertexDataEnergy
  rw [hcoordinates, decodedEdgeValue_eq_vertexDataSquaredLength]

omit [Nonempty M] in
theorem geometricValue_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ContDiffAt ℝ 2
      (FiniteEdgeCoordinateEnergy.geometricValue
        (geometricData data cov htor hmet hpinch hradiusPi))
      (FiniteEdgeCoordinateEnergy.centerCoordinates
        (I := I) (point data)) :=
  FiniteEdgeCoordinateEnergy.geometric_contDiffAt
    (geometricData data cov htor hmet hpinch hradiusPi)

omit [Nonempty M] in
theorem coordinateEnergy_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ContDiffAt ℝ 2
      (coordinateEnergy data cov htor hmet hpinch hradiusPi)
      (FiniteEdgeCoordinateEnergy.centerCoordinates
        (I := I) (point data)) := by
  unfold coordinateEnergy
  exact contDiffAt_const.mul
    (geometricValue_contDiffAt data cov htor hmet hpinch hradiusPi)

noncomputable def basedCoordinateEnergy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    BasedCoordinate (E := E) pairCount → ℝ :=
  fun coordinates =>
    coordinateEnergy data cov htor hmet hpinch hradiusPi
      (extendBasedCoordinates data coordinates)

omit [Nonempty M] in
theorem basedCoordinateEnergy_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ContDiffAt ℝ 2
      (basedCoordinateEnergy data cov htor hmet hpinch hradiusPi)
      (basedCenterCoordinates data) := by
  have houter :=
    coordinateEnergy_contDiffAt
      data cov htor hmet hpinch hradiusPi
  rw [← extendBasedCoordinates_center data] at houter
  have hinner : ContDiffAt ℝ 2
      (extendBasedCoordinates data) (basedCenterCoordinates data) :=
    (extendBasedCoordinates_contDiffAt data
      (basedCenterCoordinates data)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  unfold basedCoordinateEnergy
  exact houter.comp (basedCenterCoordinates data) hinner

omit [CompleteSpace E] [Nonempty M] in
theorem replaced_isOddEnergyCritical
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    GlobalEnergyReplacement.IsOddEnergyCritical data.replaced := by
  intro index
  have hleft :
      dist (data.replaced.1 index.castSucc)
          (data.replaced.2 index) = data.edgeLength := by
    simpa only [EnergyCriticalOrbitData.replaced,
      EnergyCriticalOrbitData.edgeLength] using
      data.critical.replaced_left_edge_eq_first
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine index
  have hright :
      dist (data.replaced.2 index)
          (data.replaced.1 index.succ) = data.edgeLength := by
    simpa only [EnergyCriticalOrbitData.replaced,
      EnergyCriticalOrbitData.edgeLength] using
      data.critical.replaced_right_edge_eq_first
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine index
  rw [data.cycleCritical.1 index, hleft, hright]
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem replaced_isEvenEnergyCritical
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    GlobalEnergyReplacement.IsEvenEnergyCritical data.replaced := by
  intro index
  have hfirst :
      dist (data.replaced.2 index.castSucc)
          (data.replaced.1 index.castSucc.succ) = data.edgeLength := by
    simpa only [EnergyCriticalOrbitData.replaced,
      EnergyCriticalOrbitData.edgeLength] using
      data.critical.replaced_right_edge_eq_first
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine index.castSucc
  have hlast :
      dist (data.replaced.1 index.castSucc.succ)
          (data.replaced.2 index.succ) = data.edgeLength := by
    rw [← hfirst]
    simpa only [EnergyCriticalOrbitData.replaced] using
      (data.critical.replaced_even_edge_equal
        radius hradius hglobal index).symm
  have hdistance := data.cycleCritical.2 index
  change
    dist (data.replaced.2 index.castSucc) (data.replaced.2 index.succ) =
      dist (data.replaced.2 index.castSucc)
          (data.replaced.1 index.castSucc.succ) +
        dist (data.replaced.1 index.castSucc.succ)
          (data.replaced.2 index.succ) at hdistance
  rw [hdistance, hfirst, hlast]
  ring

theorem eventually_basedCoordinateEnergy_eq_basedDecodedEnergy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    basedCoordinateEnergy data cov htor hmet hpinch hradiusPi =ᶠ[
        𝓝 (basedCenterCoordinates data)]
      basedDecodedEnergy data := by
  have hmap :
      Tendsto (extendBasedCoordinates data)
        (𝓝 (basedCenterCoordinates data))
        (𝓝 (FiniteEdgeCoordinateEnergy.centerCoordinates
          (I := I) (point data))) := by
    rw [← extendBasedCoordinates_center data]
    exact (extendBasedCoordinates_contDiffAt data
      (basedCenterCoordinates data)).continuousAt
  filter_upwards [hmap.eventually
    (eventually_coordinateEnergy_eq_decodedVertexDataEnergy
      data cov htor hmet hpinch hradiusPi)] with coordinates hcoordinates
  exact hcoordinates

theorem basedDecodedEnergy_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ContDiffAt ℝ 2 (basedDecodedEnergy data)
      (basedCenterCoordinates data) :=
  (basedCoordinateEnergy_contDiffAt
    data cov htor hmet hpinch hradiusPi).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm
        (eventually_basedCoordinateEnergy_eq_basedDecodedEnergy
          data cov htor hmet hpinch hradiusPi))

omit [CompleteSpace E] [Nonempty M] in
theorem basedDecodedEnergy_isGlobalMin_left
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    IsLocalMin
      (fun current =>
        basedDecodedEnergy data
          (current, (basedCenterCoordinates data).2))
      (basedCenterCoordinates data).1 :=
  Filter.Eventually.of_forall fun current => by
    change
      basedDecodedEnergy data (basedCenterCoordinates data) ≤
        basedDecodedEnergy data
          (current, (basedCenterCoordinates data).2)
    rw [basedDecodedEnergy_center data]
    apply
      GlobalEnergyReplacement.IsEvenEnergyCritical.vertexDataEnergy_le_of_odd_endpoints_eq
        (replaced_isEvenEnergyCritical data)
    · apply funext
      intro index
      change
        decodedPoint data
            (extendBasedCoordinates data
              (current, (basedCenterCoordinates data).2))
            (Sum.inr index) =
          data.replaced.2 index
      have hcoordinate :
          extendBasedCoordinates data
              (current, (basedCenterCoordinates data).2) (Sum.inr index) =
            extendBasedCoordinates data (basedCenterCoordinates data)
              (Sum.inr index) := rfl
      have hcenter := congrArg (fun vertices => vertices.2 index)
        (basedDecodedVertices_center data)
      change
        decodedPoint data
            (extendBasedCoordinates data (basedCenterCoordinates data))
            (Sum.inr index) =
          data.replaced.2 index at hcenter
      unfold decodedPoint
      rw [hcoordinate]
      unfold decodedPoint at hcenter
      exact hcenter
    · change
        decodedPoint data
            (extendBasedCoordinates data
              (current, (basedCenterCoordinates data).2))
            (Sum.inl 0) =
          data.replaced.1 0
      have hcoordinate :
          extendBasedCoordinates data
              (current, (basedCenterCoordinates data).2) (Sum.inl 0) =
            extendBasedCoordinates data (basedCenterCoordinates data)
              (Sum.inl 0) := rfl
      have hcenter := congrArg (fun vertices => vertices.1 0)
        (basedDecodedVertices_center data)
      change
        decodedPoint data
            (extendBasedCoordinates data (basedCenterCoordinates data))
            (Sum.inl 0) =
          data.replaced.1 0 at hcenter
      unfold decodedPoint
      rw [hcoordinate]
      unfold decodedPoint at hcenter
      exact hcenter
    · change
        decodedPoint data
            (extendBasedCoordinates data
              (current, (basedCenterCoordinates data).2))
            (Sum.inl (Fin.last (pairCount + 1))) =
          data.replaced.1 (Fin.last (pairCount + 1))
      have hcoordinate :
          extendBasedCoordinates data
              (current, (basedCenterCoordinates data).2)
              (Sum.inl (Fin.last (pairCount + 1))) =
            extendBasedCoordinates data (basedCenterCoordinates data)
              (Sum.inl (Fin.last (pairCount + 1))) := by
        rw [← show (Fin.last pairCount).succ =
          Fin.last (pairCount + 1) by rfl]
        simp only [extendBasedCoordinates, Fin.cases_succ,
          Fin.lastCases_last]
      have hcenter := congrArg
        (fun vertices => vertices.1 (Fin.last (pairCount + 1)))
        (basedDecodedVertices_center data)
      change
        decodedPoint data
            (extendBasedCoordinates data (basedCenterCoordinates data))
            (Sum.inl (Fin.last (pairCount + 1))) =
          data.replaced.1 (Fin.last (pairCount + 1)) at hcenter
      unfold decodedPoint
      rw [hcoordinate]
      unfold decodedPoint at hcenter
      exact hcenter

omit [CompleteSpace E] [Nonempty M] in
theorem basedDecodedEnergy_isGlobalMin_right
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal) :
    IsLocalMin
      (fun current =>
        basedDecodedEnergy data
          ((basedCenterCoordinates data).1, current))
      (basedCenterCoordinates data).2 :=
  Filter.Eventually.of_forall fun current => by
    change
      basedDecodedEnergy data (basedCenterCoordinates data) ≤
        basedDecodedEnergy data
          ((basedCenterCoordinates data).1, current)
    rw [basedDecodedEnergy_center data]
    apply GlobalEnergyReplacement.IsOddEnergyCritical.vertexDataEnergy_le_of_even_eq
      (replaced_isOddEnergyCritical data)
    apply funext
    intro index
    change
      decodedPoint data
          (extendBasedCoordinates data
            ((basedCenterCoordinates data).1, current))
          (Sum.inl index) =
        data.replaced.1 index
    have hcoordinate :
        extendBasedCoordinates data
            ((basedCenterCoordinates data).1, current) (Sum.inl index) =
          extendBasedCoordinates data (basedCenterCoordinates data)
            (Sum.inl index) := by
      cases index using Fin.cases with
      | zero => rfl
      | succ index =>
          refine Fin.lastCases ?_ (fun interior => ?_) index
          · rfl
          · rfl
    have hcenter := congrArg (fun vertices => vertices.1 index)
      (basedDecodedVertices_center data)
    change
      decodedPoint data
          (extendBasedCoordinates data (basedCenterCoordinates data))
          (Sum.inl index) =
        data.replaced.1 index at hcenter
    unfold decodedPoint
    rw [hcoordinate]
    unfold decodedPoint at hcenter
    exact hcenter

theorem basedCoordinateEnergy_fderiv_eq_zero
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    fderiv ℝ
        (basedCoordinateEnergy data cov htor hmet hpinch hradiusPi)
        (basedCenterCoordinates data) = 0 := by
  have hdecodedDifferentiable :
      DifferentiableAt ℝ (basedDecodedEnergy data)
        (basedCenterCoordinates data) :=
    (basedDecodedEnergy_contDiffAt
      data cov htor hmet hpinch hradiusPi).differentiableAt
        (by norm_num)
  have hdecodedZero :
      fderiv ℝ (basedDecodedEnergy data)
          (basedCenterCoordinates data) = 0 :=
    fderiv_eq_zero_of_prod_isLocalMin
      hdecodedDifferentiable
      (basedDecodedEnergy_isGlobalMin_left data)
      (basedDecodedEnergy_isGlobalMin_right data)
  exact
    (eventually_basedCoordinateEnergy_eq_basedDecodedEnergy
      data cov htor hmet hpinch hradiusPi).fderiv_eq.trans hdecodedZero

noncomputable def basedTwoBonnetSampledVariationDisk
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (coefficients : ℝ × ℝ) :
    BasedCoordinate (E := E) pairCount :=
  basedEncodeVertices data
    (twoBonnetSampledVariationDisk
      (I := I) data first second coefficients)

omit [CompleteSpace E] [Nonempty M] in
theorem basedTwoBonnetSampledVariationDisk_zero
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    basedTwoBonnetSampledVariationDisk
        (I := I) data first second (0, 0) =
      basedCenterCoordinates data := by
  unfold basedTwoBonnetSampledVariationDisk
  rw [twoBonnetSampledVariationDisk_zero
    (I := I) (M := M) data first second]
  rw [← replaced_eq_vertices data]
  exact basedEncodeVertices_replaced data

theorem basedTwoBonnetSampledVariationDisk_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    ContDiffAt ℝ 2
      (basedTwoBonnetSampledVariationDisk
        (I := I) data first second) (0, 0) := by
  let curve := geodesic (I := I) (M := M)
    (data.oddTriple 0).initial.1
    (energyCriticalOrbitUnitVelocity (I := I) data)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro index
    let time := data.loopLength *
      (Submission.SphereTheorem.FillingSampling.evenTime
        pairCount index.castSucc.succ : ℝ)
    let firstVector :=
      bonnetSineField (I := I) 0 data.loopLength curve first time
    let secondVector :=
      bonnetSineField (I := I) 0 data.loopLength curve second time
    let tangentMap : ℝ × ℝ → TangentSpace I (curve time) :=
      fun coefficients =>
        coefficients.1 • firstVector + coefficients.2 • secondVector
    have htangent : ContDiffAt ℝ 2 tangentMap (0, 0) := by
      dsimp only [tangentMap]
      fun_prop
    have hvariation :
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
          (fun coefficients =>
            geodesic (I := I) (M := M)
              (curve time) (tangentMap coefficients) 1) (0, 0) := by
      have htangentManifold :
          ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
            𝓘(ℝ, TangentSpace I (curve time)) 2
            tangentMap (0, 0) := by
        have h := htangent.contMDiffAt
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
        exact h
      exact
        (geodesic_fixedTime_contMDiffAt_two
          (I := I) (M := M) (curve time) (tangentMap (0, 0)) 1).comp
            (0, 0) htangentManifold
    have hzero :
        geodesic (I := I) (M := M)
            (curve time) (tangentMap (0, 0)) 1 =
          data.replaced.1 index.castSucc.succ := by
      have hz := congrArg
        (fun vertices => vertices.1 index.castSucc.succ)
        (twoBonnetSampledVariationDisk_zero
          (I := I) (M := M) data first second)
      rw [← replaced_eq_vertices data] at hz
      simpa [twoBonnetSampledVariationDisk,
        sampledFieldGeodesicVariationVertices,
        fieldGeodesicVariation, curve, time, tangentMap,
        firstVector, secondVector] using hz
    have hchart := contMDiffAt_extChartAt
      (I := I) (x := data.replaced.1 index.castSucc.succ) (n := 2)
    rw [← hzero] at hchart
    have hcomp := hchart.comp (0, 0) hvariation
    have hfunction :
        (fun coefficients : ℝ × ℝ =>
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second coefficients).1 index) =
          ((extChartAt I (geodesic (I := I) (M := M)
              (curve time) (tangentMap (0, 0)) 1)) ∘
            fun coefficients =>
              geodesic (I := I) (M := M)
                (curve time) (tangentMap coefficients) 1) := by
      funext coefficients
      simp only [basedTwoBonnetSampledVariationDisk,
        basedEncodeVertices, twoBonnetSampledVariationDisk,
        sampledFieldGeodesicVariationVertices,
        fieldGeodesicVariation, Function.comp_apply]
      rw [hzero]
    have hsmooth : ContDiffAt ℝ 2
        ((extChartAt I (geodesic (I := I) (M := M)
            (curve time) (tangentMap (0, 0)) 1)) ∘
          fun coefficients =>
            geodesic (I := I) (M := M)
              (curve time) (tangentMap coefficients) 1) (0, 0) := by
      have h := hcomp
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiffAt
    exact hfunction.symm ▸ hsmooth
  · apply contDiffAt_pi.mpr
    intro index
    let time := data.loopLength *
      (Submission.SphereTheorem.FillingSampling.oddTime
        pairCount index : ℝ)
    let firstVector :=
      bonnetSineField (I := I) 0 data.loopLength curve first time
    let secondVector :=
      bonnetSineField (I := I) 0 data.loopLength curve second time
    let tangentMap : ℝ × ℝ → TangentSpace I (curve time) :=
      fun coefficients =>
        coefficients.1 • firstVector + coefficients.2 • secondVector
    have htangent : ContDiffAt ℝ 2 tangentMap (0, 0) := by
      dsimp only [tangentMap]
      fun_prop
    have hvariation :
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
          (fun coefficients =>
            geodesic (I := I) (M := M)
              (curve time) (tangentMap coefficients) 1) (0, 0) := by
      have htangentManifold :
          ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
            𝓘(ℝ, TangentSpace I (curve time)) 2
            tangentMap (0, 0) := by
        have h := htangent.contMDiffAt
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
        exact h
      exact
        (geodesic_fixedTime_contMDiffAt_two
          (I := I) (M := M) (curve time) (tangentMap (0, 0)) 1).comp
            (0, 0) htangentManifold
    have hzero :
        geodesic (I := I) (M := M)
            (curve time) (tangentMap (0, 0)) 1 =
          data.replaced.2 index := by
      have hz := congrArg (fun vertices => vertices.2 index)
        (twoBonnetSampledVariationDisk_zero
          (I := I) (M := M) data first second)
      rw [← replaced_eq_vertices data] at hz
      simpa [twoBonnetSampledVariationDisk,
        sampledFieldGeodesicVariationVertices,
        fieldGeodesicVariation, curve, time, tangentMap,
        firstVector, secondVector] using hz
    have hchart := contMDiffAt_extChartAt
      (I := I) (x := data.replaced.2 index) (n := 2)
    rw [← hzero] at hchart
    have hcomp := hchart.comp (0, 0) hvariation
    have hfunction :
        (fun coefficients : ℝ × ℝ =>
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second coefficients).2 index) =
          ((extChartAt I (geodesic (I := I) (M := M)
              (curve time) (tangentMap (0, 0)) 1)) ∘
            fun coefficients =>
              geodesic (I := I) (M := M)
                (curve time) (tangentMap coefficients) 1) := by
      funext coefficients
      simp only [basedTwoBonnetSampledVariationDisk,
        basedEncodeVertices, twoBonnetSampledVariationDisk,
        sampledFieldGeodesicVariationVertices,
        fieldGeodesicVariation, Function.comp_apply]
      rw [hzero]
    have hsmooth : ContDiffAt ℝ 2
        ((extChartAt I (geodesic (I := I) (M := M)
            (curve time) (tangentMap (0, 0)) 1)) ∘
          fun coefficients =>
            geodesic (I := I) (M := M)
              (curve time) (tangentMap coefficients) 1) (0, 0) := by
      have h := hcomp
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiffAt
    exact hfunction.symm ▸ hsmooth

theorem eventually_basedDecodedVertices_basedTwoBonnetSampledVariationDisk
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
      basedDecodedVertices data
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second coefficients) =
        twoBonnetSampledVariationDisk
          (I := I) data first second coefficients := by
  let disk :=
    twoBonnetSampledVariationDisk (I := I) data first second
  have hdisk : Continuous disk :=
    continuous_twoBonnetSampledVariationDisk
      (I := I) (M := M) data first second
  have hcenter : disk 0 = data.replaced := by
    calc
      disk 0 = data.vertices :=
        twoBonnetSampledVariationDisk_zero
          (I := I) (M := M) data first second
      _ = data.replaced := (replaced_eq_vertices data).symm
  have heven : ∀ index : Fin pairCount,
      ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
        (disk coefficients).1 index.castSucc.succ ∈
          (extChartAt I (data.replaced.1 index.castSucc.succ)).source := by
    intro index
    have hcontinuous : ContinuousAt
        (fun coefficients =>
          (disk coefficients).1 index.castSucc.succ) 0 :=
      (((continuous_apply index.castSucc.succ).comp continuous_fst).comp
        hdisk).continuousAt
    apply hcontinuous
    change
      (extChartAt I (data.replaced.1 index.castSucc.succ)).source ∈
        𝓝 ((disk 0).1 index.castSucc.succ)
    rw [congrArg
      (fun vertices => vertices.1 index.castSucc.succ) hcenter]
    exact extChartAt_source_mem_nhds
      (I := I) (data.replaced.1 index.castSucc.succ)
  have hodd : ∀ index : Fin (pairCount + 1),
      ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
        (disk coefficients).2 index ∈
          (extChartAt I (data.replaced.2 index)).source := by
    intro index
    have hcontinuous : ContinuousAt
        (fun coefficients => (disk coefficients).2 index) 0 :=
      (((continuous_apply index).comp continuous_snd).comp hdisk).continuousAt
    apply hcontinuous
    change
      (extChartAt I (data.replaced.2 index)).source ∈
        𝓝 ((disk 0).2 index)
    rw [congrArg (fun vertices => vertices.2 index) hcenter]
    exact extChartAt_source_mem_nhds
      (I := I) (data.replaced.2 index)
  have hevenAll :
      ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
        ∀ index : Fin pairCount,
          (disk coefficients).1 index.castSucc.succ ∈
            (extChartAt I
              (data.replaced.1 index.castSucc.succ)).source :=
    Filter.eventually_all.mpr heven
  have hoddAll :
      ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
        ∀ index : Fin (pairCount + 1),
          (disk coefficients).2 index ∈
            (extChartAt I (data.replaced.2 index)).source :=
    Filter.eventually_all.mpr hodd
  filter_upwards [hevenAll, hoddAll] with coefficients
      hevenSource hoddSource
  have hdiskBased :=
    twoBonnetSampledVariationDisk_based
      (I := I) (M := M) data first second coefficients
  have hreplacedBased :
      AlternatingBasedBrokenLoop.IsBasedVertexData base data.replaced := by
    rw [replaced_eq_vertices data]
    exact data.based
  apply Prod.ext
  · funext index
    refine Fin.cases ?_
      (Fin.lastCases ?_ fun interior => ?_) index
    · unfold basedDecodedVertices decodedVertices decodedPoint
      simp only [extendBasedCoordinates, Fin.cases_zero]
      calc
        (extChartAt I (data.replaced.1 0)).symm
            (extChartAt I (data.replaced.1 0) (data.replaced.1 0)) =
            data.replaced.1 0 :=
          (extChartAt I (data.replaced.1 0)).left_inv
            (mem_extChartAt_source (data.replaced.1 0))
        _ = base := hreplacedBased.1
        _ = (disk coefficients).1 0 := hdiskBased.1.symm
    · unfold basedDecodedVertices decodedVertices decodedPoint
      simp only [extendBasedCoordinates, Fin.cases_succ,
        Fin.lastCases_last]
      have hlast :
          (Fin.last pairCount).succ = Fin.last (pairCount + 1) := rfl
      rw [hlast]
      calc
        (extChartAt I
            (data.replaced.1 (Fin.last (pairCount + 1)))).symm
              (extChartAt I
                (data.replaced.1 (Fin.last (pairCount + 1)))
                (data.replaced.1 (Fin.last (pairCount + 1)))) =
            data.replaced.1 (Fin.last (pairCount + 1)) :=
          (extChartAt I
            (data.replaced.1 (Fin.last (pairCount + 1)))).left_inv
              (mem_extChartAt_source
                (data.replaced.1 (Fin.last (pairCount + 1))))
        _ = base := hreplacedBased.2
        _ = (disk coefficients).1 (Fin.last (pairCount + 1)) :=
          hdiskBased.2.symm
    · unfold basedDecodedVertices decodedVertices decodedPoint
      simp only [extendBasedCoordinates, Fin.cases_succ,
        Fin.lastCases_castSucc, basedTwoBonnetSampledVariationDisk,
        basedEncodeVertices]
      exact
        (extChartAt I
          (data.replaced.1 interior.castSucc.succ)).left_inv
            (hevenSource interior)
  · funext index
    unfold basedDecodedVertices decodedVertices decodedPoint
    simp only [extendBasedCoordinates,
      basedTwoBonnetSampledVariationDisk, basedEncodeVertices]
    exact
      (extChartAt I (data.replaced.2 index)).left_inv
        (hoddSource index)

theorem eventually_basedCoordinateEnergy_comp_twoBonnet_eq_sampledEnergy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data))) :
    (fun coefficients =>
      basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
        (basedTwoBonnetSampledVariationDisk
          (I := I) data first second coefficients)) =ᶠ[
        𝓝 (0 : ℝ × ℝ)]
      (fun coefficients =>
        GlobalEnergyReplacement.vertexDataEnergy
          (twoBonnetSampledVariationDisk
            (I := I) data first second coefficients)) := by
  have htendsto :
      Tendsto
        (basedTwoBonnetSampledVariationDisk
          (I := I) data first second)
        (𝓝 (0 : ℝ × ℝ))
        (𝓝 (basedCenterCoordinates data)) := by
    have hcontinuous :=
      (basedTwoBonnetSampledVariationDisk_contDiffAt
        (I := I) data first second).continuousAt
    rw [← basedTwoBonnetSampledVariationDisk_zero
      (I := I) data first second]
    exact hcontinuous
  have hcoordinate := htendsto.eventually
    (eventually_basedCoordinateEnergy_eq_basedDecodedEnergy
      data cov htor hmet hpinch hradiusPi)
  filter_upwards [hcoordinate,
    eventually_basedDecodedVertices_basedTwoBonnetSampledVariationDisk
      (I := I) data first second] with coefficients henergy hdecode
  calc
    basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
        (basedTwoBonnetSampledVariationDisk
          (I := I) data first second coefficients) =
        basedDecodedEnergy data
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second coefficients) := henergy
    _ = GlobalEnergyReplacement.vertexDataEnergy
          (basedDecodedVertices data
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second coefficients)) := rfl
    _ = GlobalEnergyReplacement.vertexDataEnergy
          (twoBonnetSampledVariationDisk
            (I := I) data first second coefficients) :=
      congrArg GlobalEnergyReplacement.vertexDataEnergy hdecode

theorem basedTwoBonnetRay_secondDeriv_le_indexForm
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (hfirstParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)) first)
    (hsecondParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)) second)
    (coefficients : ℝ × ℝ) :
    let curve :=
      geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)
    let field :=
      KlingenbergIndex.twoBonnetSineField
        (I := I) 0 data.loopLength curve first second
          coefficients.1 coefficients.2
    let ray : ℝ → ℝ := fun parameter =>
      basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
        (basedTwoBonnetSampledVariationDisk
          (I := I) data first second
            (parameter * coefficients.1, parameter * coefficients.2))
    deriv (deriv ray) 0 ≤
      data.loopLength *
        indexForm (I := I) (M := M) cov htor
          curve 0 data.loopLength field field := by
  let curve :=
    geodesic (I := I) (M := M)
      (data.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data)
  let field :=
    KlingenbergIndex.twoBonnetSineField
      (I := I) 0 data.loopLength curve first second
        coefficients.1 coefficients.2
  let coefficientLine : ℝ → ℝ × ℝ := fun parameter =>
    (parameter * coefficients.1, parameter * coefficients.2)
  let encoded : ℝ → BasedCoordinate (E := E) pairCount := fun parameter =>
    basedTwoBonnetSampledVariationDisk
      (I := I) data first second (coefficientLine parameter)
  let ray : ℝ → ℝ := fun parameter =>
    basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
      (encoded parameter)
  let continuousEnergy :=
    fieldGeodesicVariationEnergy
      (I := I) (M := M) curve field 0 data.loopLength
  let major : ℝ → ℝ := fun parameter =>
    data.loopLength * continuousEnergy parameter
  have hlength : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  obtain ⟨hstate, _hstationary⟩ :=
    twoBonnetSineField_regular_and_stationary
      (I := I) (M := M) cov htor hmet
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)
        hlength first second hfirstParallel hsecondParallel
        coefficients.1 coefficients.2
  have hcoefficientLine : ContDiffAt ℝ 2 coefficientLine 0 := by
    dsimp only [coefficientLine]
    fun_prop
  have hcoefficientLineZero : coefficientLine 0 = (0, 0) := by
    simp only [coefficientLine, zero_mul]
  have hencodedZero :
      encoded 0 = basedCenterCoordinates data := by
    dsimp only [encoded, coefficientLine]
    simpa only [zero_mul] using
      basedTwoBonnetSampledVariationDisk_zero
        (I := I) data first second
  have hencoded : ContDiffAt ℝ 2 encoded 0 := by
    have houter :=
      basedTwoBonnetSampledVariationDisk_contDiffAt
        (I := I) data first second
    rw [← hcoefficientLineZero] at houter
    have hraw := houter.comp 0 hcoefficientLine
    simpa only [encoded, Function.comp_def] using hraw
  have hray : ContDiffAt ℝ 2 ray 0 := by
    have houter :=
      basedCoordinateEnergy_contDiffAt
        data cov htor hmet hpinch hradiusPi
    rw [← hencodedZero] at houter
    exact houter.comp 0 hencoded
  have hcontinuousSecond :
      HasSecondDerivAt continuousEnergy
        (indexForm (I := I) (M := M) cov htor
          curve 0 data.loopLength field field) 0 := by
    exact fieldGeodesicVariationEnergy_hasSecondDerivAt_of_contMDiff
      (I := I) (M := M) cov htor hmet
        curve field 0 data.loopLength hstate
  obtain ⟨domination⟩ :=
    nonempty_fieldGeodesicVariationDomination_of_contMDiff
      (I := I) (M := M) cov htor hmet
        curve field 0 data.loopLength hstate
  have hcontinuousDifferentiable :
      ∀ᶠ parameter in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ continuousEnergy parameter := by
    simpa only [continuousEnergy] using
      domination.eventually_energy_differentiableAt
        (I := I) (M := M) cov htor curve field 0 data.loopLength
  have hmajorSecond :
      HasSecondDerivAt major
        (data.loopLength *
          indexForm (I := I) (M := M) cov htor
            curve 0 data.loopLength field field) 0 := by
    exact
      Submission.SphereTheorem.MorseDetour.HasSecondDerivAt.const_mul
        hcontinuousSecond hcontinuousDifferentiable
  have hmajorDifferentiable :
      ∀ᶠ parameter in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ major parameter := by
    filter_upwards [hcontinuousDifferentiable] with parameter hparameter
    exact (differentiableAt_const (c := data.loopLength)).mul hparameter
  have hcoefficientLineTendsto :
      Tendsto coefficientLine (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    have hraw := hcoefficientLine.continuousAt
    change Tendsto coefficientLine (𝓝 (0 : ℝ)) (𝓝 ((0, 0) : ℝ × ℝ))
    rw [← hcoefficientLineZero]
    exact hraw
  have hcoordinate :=
    (eventually_basedCoordinateEnergy_comp_twoBonnet_eq_sampledEnergy
      data cov htor hmet hpinch hradiusPi first second).comp_tendsto
        hcoefficientLineTendsto
  have hle :
      ∀ᶠ parameter in 𝓝 (0 : ℝ), ray parameter ≤ major parameter := by
    filter_upwards [hcoordinate] with parameter hparameter
    have hradial :=
      twoBonnetSampledVariationDisk_radial
        (I := I) (M := M) data first second coefficients parameter
    calc
      ray parameter =
          GlobalEnergyReplacement.vertexDataEnergy
            (twoBonnetSampledVariationDisk
              (I := I) data first second (coefficientLine parameter)) := by
        simpa only [ray, encoded, Function.comp_apply] using hparameter
      _ =
          GlobalEnergyReplacement.vertexDataEnergy
            (sampledFieldGeodesicVariationVertices
              (I := I) pairCount curve field
                data.loopLength parameter) := by
        simpa only [coefficientLine, curve, field] using
          congrArg GlobalEnergyReplacement.vertexDataEnergy hradial
      _ ≤ major parameter := by
        simpa only [major, continuousEnergy] using
          sampledVariation_energy_le
            (I := I) (M := M) pairCount curve field hstate
              hlength parameter
  have hcontact : ray 0 = major 0 := by
    have hcoordinateZero :=
      (eventually_basedCoordinateEnergy_comp_twoBonnet_eq_sampledEnergy
        data cov htor hmet hpinch hradiusPi first second).self_of_nhds
    change
      basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second (0, 0)) =
        GlobalEnergyReplacement.vertexDataEnergy
          (twoBonnetSampledVariationDisk
            (I := I) data first second (0, 0)) at hcoordinateZero
    have hradial :=
      twoBonnetSampledVariationDisk_radial
        (I := I) (M := M) data first second coefficients 0
    calc
      ray 0 =
          GlobalEnergyReplacement.vertexDataEnergy
            (twoBonnetSampledVariationDisk
              (I := I) data first second (0, 0)) := by
        simpa only [ray, encoded, coefficientLine, zero_mul] using
          hcoordinateZero
      _ =
          GlobalEnergyReplacement.vertexDataEnergy
            (sampledFieldGeodesicVariationVertices
              (I := I) pairCount curve field data.loopLength 0) := by
        simpa only [zero_mul, curve, field] using
          congrArg GlobalEnergyReplacement.vertexDataEnergy hradial
      _ = major 0 := by
        simpa only [major, continuousEnergy] using
          sampledVariation_energy_zero_eq_unit
            (I := I) (M := M) cov htor hmet data field hstate
  exact secondDeriv_le_of_eventually_le
    hray hmajorSecond hmajorDifferentiable hle hcontact

theorem basedTwoBonnetRay_secondDeriv_neg
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data)))
    (hfirstParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)) first)
    (hsecondParallel :
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)) second)
    {margin : ℝ} (hmargin : 0 < margin)
    (coefficients : ℝ × ℝ)
    (hcoefficients : coefficients.1 ≠ 0 ∨ coefficients.2 ≠ 0)
    (hindex :
      indexForm (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          0 data.loopLength
          (KlingenbergIndex.twoBonnetSineField
            (I := I) 0 data.loopLength
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            first second coefficients.1 coefficients.2)
          (KlingenbergIndex.twoBonnetSineField
            (I := I) 0 data.loopLength
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            first second coefficients.1 coefficients.2) ≤
        -margin * (coefficients.1 ^ 2 + coefficients.2 ^ 2)) :
    deriv
        (deriv
          (fun parameter =>
            basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
              (basedTwoBonnetSampledVariationDisk
                (I := I) data first second
                  (parameter * coefficients.1,
                    parameter * coefficients.2))))
        0 < 0 := by
  have hupper :=
    basedTwoBonnetRay_secondDeriv_le_indexForm
      data cov htor hmet hpinch hradiusPi first second
        hfirstParallel hsecondParallel coefficients
  have hlength : 0 < data.loopLength := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
    exact mul_pos
      (by
        unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
        positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  have hcoefficientSquare :
      0 < coefficients.1 ^ 2 + coefficients.2 ^ 2 := by
    rcases hcoefficients with hfirst | hsecond
    · nlinarith [sq_pos_of_ne_zero hfirst, sq_nonneg coefficients.2]
    · nlinarith [sq_nonneg coefficients.1, sq_pos_of_ne_zero hsecond]
  have hindexNegative :
      indexForm (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          0 data.loopLength
          (KlingenbergIndex.twoBonnetSineField
            (I := I) 0 data.loopLength
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            first second coefficients.1 coefficients.2)
          (KlingenbergIndex.twoBonnetSineField
            (I := I) 0 data.loopLength
            (geodesic (I := I) (M := M)
              (data.oddTriple 0).initial.1
              (energyCriticalOrbitUnitVelocity (I := I) data))
            first second coefficients.1 coefficients.2) < 0 :=
    hindex.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hmargin)
      hcoefficientSquare)
  exact hupper.trans_lt (mul_neg_of_pos_of_neg hlength hindexNegative)

theorem exists_basedTwoBonnet_negativePlane
    (hdim : 3 ≤ Module.finrank ℝ E)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin : ℝ,
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < margin ∧
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter =>
                basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
                  (basedTwoBonnetSampledVariationDisk
                    (I := I) data first second
                      (parameter * coefficients.1,
                        parameter * coefficients.2))))
            0 < 0 := by
  obtain ⟨first, second, margin, hfirstParallel, hsecondParallel,
      hmargin, hindex, _hdecrease⟩ :=
    exists_twoBonnetSampledEnergyDetour
      (I := I) (M := M) hdim cov htor hmet hpinch data hpi
  refine ⟨first, second, margin, hfirstParallel, hsecondParallel,
    hmargin, ?_⟩
  intro coefficients hcoefficients
  have hcoefficientDisjunction :
      coefficients.1 ≠ 0 ∨ coefficients.2 ≠ 0 := by
    by_cases hfirst : coefficients.1 = 0
    · right
      intro hsecond
      apply hcoefficients
      exact Prod.ext hfirst hsecond
    · exact Or.inl hfirst
  exact basedTwoBonnetRay_secondDeriv_neg
    data cov htor hmet hpinch hradiusPi first second
      hfirstParallel hsecondParallel hmargin coefficients
      hcoefficientDisjunction
      (hindex coefficients.1 coefficients.2 hcoefficientDisjunction)

theorem exists_basedTwoBonnet_negativePlaneEmbedding
    (hdim : 3 ≤ Module.finrank ℝ E)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin : ℝ,
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < margin ∧
      Function.Injective
        (fderiv ℝ
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second) (0, 0)) ∧
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter =>
                basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
                  (basedTwoBonnetSampledVariationDisk
                    (I := I) data first second
                      (parameter * coefficients.1,
                        parameter * coefficients.2))))
            0 < 0 := by
  obtain ⟨first, second, margin, hfirstParallel, hsecondParallel,
      hmargin, hnegative⟩ :=
    exists_basedTwoBonnet_negativePlane
      (I := I) (M := M) hdim data cov htor hmet hpinch
        hradiusPi hpi
  have hinjective :
      Function.Injective
        (fderiv ℝ
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second) (0, 0)) := by
    exact
      Submission.SphereTheorem.injective_fderiv_of_stationary_strictNegativeRays
        (basedCoordinateEnergy_contDiffAt
          data cov htor hmet hpinch hradiusPi)
        (basedCoordinateEnergy_fderiv_eq_zero
          data cov htor hmet hpinch hradiusPi)
        (basedTwoBonnetSampledVariationDisk_contDiffAt
          (I := I) data first second)
        (basedTwoBonnetSampledVariationDisk_zero
          (I := I) data first second)
        hnegative
  exact ⟨first, second, margin, hfirstParallel, hsecondParallel,
    hmargin, hinjective, hnegative⟩

theorem exists_basedTwoBonnet_negativePlaneSplit
    (hdim : 3 ≤ Module.finrank ℝ E)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin : ℝ,
      ∃ split : InjectivePlaneSplit
          (BasedCoordinate (E := E) pairCount)
          (fderiv ℝ
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second) (0, 0)),
      IsLocalDiffeomorphAt
          𝓘(ℝ, (ℝ × ℝ) × split.complement)
          𝓘(ℝ, BasedCoordinate (E := E) pairCount) 2
          (split.chartMap
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second)) 0 ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < margin ∧
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter =>
                basedCoordinateEnergy data cov htor hmet hpinch hradiusPi
                  (basedTwoBonnetSampledVariationDisk
                    (I := I) data first second
                      (parameter * coefficients.1,
                        parameter * coefficients.2))))
            0 < 0 := by
  obtain ⟨first, second, margin, hfirstParallel, hsecondParallel,
      hmargin, hinjective, hnegative⟩ :=
    exists_basedTwoBonnet_negativePlaneEmbedding
      (I := I) (M := M) hdim data cov htor hmet hpinch
        hradiusPi hpi
  obtain ⟨split⟩ :=
    exists_injectivePlaneSplit
      (fderiv ℝ
        (basedTwoBonnetSampledVariationDisk
          (I := I) data first second) (0, 0))
      hinjective
  have hlocal :
      IsLocalDiffeomorphAt
          𝓘(ℝ, (ℝ × ℝ) × split.complement)
          𝓘(ℝ, BasedCoordinate (E := E) pairCount) 2
          (split.chartMap
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second)) 0 := by
    apply split.chartMap_localDiffeomorphAt
      (basedTwoBonnetSampledVariationDisk
        (I := I) data first second)
      (basedTwoBonnetSampledVariationDisk_contDiffAt
        (I := I) data first second)
    rfl
  exact ⟨first, second, margin, split, hlocal,
    hfirstParallel, hsecondParallel, hmargin, hnegative⟩

theorem exists_basedTwoBonnet_straightenedEnergy
    (hdim : 3 ≤ Module.finrank ℝ E)
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (hpi : Real.pi ≤ data.loopLength) :
    ∃ first second : FieldAlong (I := I)
        (geodesic (I := I) (M := M)
          (data.oddTriple 0).initial.1
          (energyCriticalOrbitUnitVelocity (I := I) data)),
      ∃ margin : ℝ,
      ∃ split : InjectivePlaneSplit
          (BasedCoordinate (E := E) pairCount)
          (fderiv ℝ
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second) (0, 0)),
      IsLocalDiffeomorphAt
          𝓘(ℝ, (ℝ × ℝ) × split.complement)
          𝓘(ℝ, BasedCoordinate (E := E) pairCount) 2
          (split.chartMap
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second)) 0 ∧
      StraightenedTwoPlaneEnergy split.complement
          (split.chartEnergy
            (basedTwoBonnetSampledVariationDisk
              (I := I) data first second)
            (basedCoordinateEnergy
              data cov htor hmet hpinch hradiusPi)) ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          first ∧
      IsParallelAlong (I := I) (M := M)
          (geodesic (I := I) (M := M)
            (data.oddTriple 0).initial.1
            (energyCriticalOrbitUnitVelocity (I := I) data))
          second ∧
      0 < margin := by
  obtain ⟨first, second, margin, split, hlocal,
      hfirstParallel, hsecondParallel, hmargin, hnegative⟩ :=
    exists_basedTwoBonnet_negativePlaneSplit
      (I := I) (M := M) hdim data cov htor hmet hpinch
        hradiusPi hpi
  have hstraightened :
      StraightenedTwoPlaneEnergy split.complement
        (split.chartEnergy
          (basedTwoBonnetSampledVariationDisk
            (I := I) data first second)
          (basedCoordinateEnergy
            data cov htor hmet hpinch hradiusPi)) :=
    split.straightenedTwoPlaneEnergy
      (basedTwoBonnetSampledVariationDisk
        (I := I) data first second)
      (basedCoordinateEnergy data cov htor hmet hpinch hradiusPi)
      (basedTwoBonnetSampledVariationDisk_contDiffAt
        (I := I) data first second)
      (basedTwoBonnetSampledVariationDisk_zero
        (I := I) data first second)
      (basedCoordinateEnergy_contDiffAt
        data cov htor hmet hpinch hradiusPi)
      (basedCoordinateEnergy_fderiv_eq_zero
        data cov htor hmet hpinch hradiusPi)
      hnegative
  exact ⟨first, second, margin, split, hlocal, hstraightened,
    hfirstParallel, hsecondParallel, hmargin⟩

theorem decodedVertexDataEnergy_contDiffAt
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    ContDiffAt ℝ 2
      (fun coordinates =>
        GlobalEnergyReplacement.vertexDataEnergy
          (decodedVertices data coordinates))
      (FiniteEdgeCoordinateEnergy.centerCoordinates
        (I := I) (point data)) := by
  exact
    (coordinateEnergy_contDiffAt
      data cov htor hmet hpinch hradiusPi).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm
        (eventually_coordinateEnergy_eq_decodedVertexDataEnergy
          data cov htor hmet hpinch hradiusPi))

theorem coordinateEnergy_center
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data : EnergyCriticalOrbitData
      (I := I) base pairCount radius edgeBound hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    coordinateEnergy data cov htor hmet hpinch hradiusPi
        (FiniteEdgeCoordinateEnergy.centerCoordinates
          (I := I) (point data)) =
      2 * ((pairCount + 1 : ℕ) : ℝ) ^ 2 * data.edgeLength ^ 2 := by
  unfold coordinateEnergy
  rw [FiniteEdgeCoordinateEnergy.geometricValue_center]
  change
    ((pairCount + 1 : ℕ) : ℝ) *
        ∑ edge : EdgeIndex (pairCount + 1),
          ‖tangent data edge‖ ^ 2 =
      2 * ((pairCount + 1 : ℕ) : ℝ) ^ 2 * data.edgeLength ^ 2
  simp_rw [tangent_norm data]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end CriticalOrbitCoordinateEnergy

structure DisconnectedCriticalOrbitData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal) where
  orbit :
    PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData
      (I := I) (curve 0) source.sampled.pairCount
        radius (radius / 2) hradius hglobal
  energy_eq_level :
    GlobalEnergyReplacement.vertexDataEnergy orbit.vertices =
      sInf (Set.range source.bufferedFamily.width)
  level_lower :
    Real.pi ^ 2 / 2 ≤ sInf (Set.range source.bufferedFamily.width)
  not_link :
    ¬AbstractMountainPass.OneParameterFamily.StrictLowerLinkConnectedAt
      (GlobalReplacement.fineBasedVertexData
        (M := M) (source.sampled.pairCount + 1)
          (curve 0) (radius / 2))
      (GlobalEnergyReplacement.vertexDataEnergy (M := M))
      (sInf (Set.range source.bufferedFamily.width)) orbit.vertices

set_option maxHeartbeats 1000000 in
theorem nonempty_disconnectedCriticalOrbitData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hlength : length < Real.pi) :
    Nonempty (DisconnectedCriticalOrbitData (I := I) source) := by
  obtain ⟨vertices, hvertices, hcritical, henergy, hnotLink⟩ :=
    source.exists_buffered_disconnected_critical
      cov htor hmet hpinch hlength
  have hlevelLower :=
    source.buffered_level_lower cov htor hmet hpinch
  have henergyPos :
      0 < GlobalEnergyReplacement.vertexDataEnergy vertices := by
    rw [henergy]
    nlinarith [Real.pi_pos]
  exact ⟨{
    orbit := {
      vertices := vertices
      based := hvertices.1
      fine := hvertices.2
      two_edgeBound_le := by linarith
      critical := hcritical
      energy_pos := henergyPos }
    energy_eq_level := henergy
    level_lower := hlevelLower
    not_link := hnotLink }⟩

namespace DisconnectedCriticalOrbitData

omit [CompleteSpace E] [Nonempty M] in
theorem false_of_twoPlaneMorseNormalForm
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {disk :
      ℝ × ℝ →
        AlternatingBasedBrokenLoop.VertexData
          (M := M) (source.sampled.pairCount + 1)}
    (normalForm :
      AbstractMountainPass.OneParameterFamily.TwoPlaneMorseNormalForm
        (W := W)
        (GlobalReplacement.fineBasedVertexData
          (M := M) (source.sampled.pairCount + 1)
            (curve 0) (radius / 2))
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        (sInf (Set.range source.bufferedFamily.width))
        data.orbit.vertices disk)
    (hdisk : Continuous disk) :
    False := by
  apply data.not_link
  exact
    (normalForm.strictLowerDiskAccessAt.connected hdisk)

omit [CompleteSpace E] [Nonempty M] in
theorem pi_le_loopLength
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source) :
    Real.pi ≤ data.orbit.loopLength := by
  apply data.orbit.pi_le_loopLength_of_energy
  rw [data.energy_eq_level]
  exact data.level_lower

omit [CompleteSpace E] [Nonempty M] in
theorem edgeLength_le_quarter
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source) :
    data.orbit.edgeLength ≤ radius / 4 := by
  have henergyBound :
      GlobalEnergyReplacement.vertexDataEnergy data.orbit.vertices ≤
        2 * ((source.sampled.pairCount + 1 : ℕ) : ℝ) ^ 2 *
          (radius / 4) ^ 2 := by
    rw [data.energy_eq_level]
    exact source.buffered_level_le_quarter_bound
  rw [← data.orbit.loopLength_sq_div_two_eq_energy] at henergyBound
  have hcount :
      0 < ((source.sampled.pairCount + 1 : ℕ) : ℝ) := by
    positivity
  have hfactor :
      0 < 2 * ((source.sampled.pairCount + 1 : ℕ) : ℝ) ^ 2 := by
    positivity
  have hsquare :
      data.orbit.edgeLength ^ 2 ≤ (radius / 4) ^ 2 := by
    unfold PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.loopLength
      PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.period
      at henergyBound
    have hnormalized :
        2 * ((source.sampled.pairCount + 1 : ℕ) : ℝ) ^ 2 *
              data.orbit.edgeLength ^ 2 ≤
          2 * ((source.sampled.pairCount + 1 : ℕ) : ℝ) ^ 2 *
              (radius / 4) ^ 2 := by
      convert henergyBound using 1 <;> push_cast <;> ring
    exact le_of_mul_le_mul_left
      (by simpa only [mul_assoc] using hnormalized) hfactor
  exact (sq_le_sq₀ data.orbit.edgeLength_pos.le
    (by positivity : 0 ≤ radius / 4)).1 hsquare

theorem eventually_basedDecodedVertices_mem_bufferedFine
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source) :
    ∀ᶠ coordinates in
        𝓝 (CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit),
      CriticalOrbitCoordinateEnergy.basedDecodedVertices
          data.orbit coordinates ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (source.sampled.pairCount + 1)
            (curve 0) (radius / 2) := by
  let decode :=
    CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
  let center :=
    CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit
  have hdecode : ContinuousAt decode center := by
    exact
      CriticalOrbitCoordinateEnergy.basedDecodedVertices_continuousAt
        data.orbit
  have hcenter : decode center = data.orbit.vertices := by
    dsimp only [decode, center]
    rw [CriticalOrbitCoordinateEnergy.basedDecodedVertices_center,
      CriticalOrbitCoordinateEnergy.replaced_eq_vertices]
  have hedgeStrict : data.orbit.edgeLength < radius / 2 :=
    data.edgeLength_le_quarter.trans_lt (by linarith [hradius])
  have hreplace :
      GlobalReplacement.replaceOddVertices
          (I := I) radius hradius hglobal data.orbit.vertices =
        data.orbit.vertices :=
    data.orbit.critical.1.replaceOddVertices_eq
      (I := I) radius (radius / 2) hradius hglobal
        data.orbit.two_edgeBound_le data.orbit.fine
  have hcenterEdges :
      ∀ index : Fin (source.sampled.pairCount + 1),
        dist (data.orbit.vertices.1 index.castSucc)
            (data.orbit.vertices.2 index) < radius / 2 ∧
          dist (data.orbit.vertices.2 index)
            (data.orbit.vertices.1 index.succ) < radius / 2 := by
    intro index
    have hleft :=
      GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_left_edge_eq_first
        (I := I) radius (radius / 2) hradius hglobal
          data.orbit.two_edgeBound_le data.orbit.fine
            data.orbit.critical index
    have hright :=
      GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_right_edge_eq_first
        (I := I) radius (radius / 2) hradius hglobal
          data.orbit.two_edgeBound_le data.orbit.fine
            data.orbit.critical index
    rw [hreplace] at hleft hright
    have hreplaceEven :
        data.orbit.replaced.1 0 = data.orbit.vertices.1 0 := by
      simpa only [
        PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.replaced] using
        congrArg (fun vertices => vertices.1 0) hreplace
    have hreplaceOdd :
        data.orbit.replaced.2 0 = data.orbit.vertices.2 0 := by
      simpa only [
        PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.replaced] using
        congrArg (fun vertices => vertices.2 0) hreplace
    have hfirstEdge :
        dist (data.orbit.vertices.1 0) (data.orbit.vertices.2 0) =
          data.orbit.edgeLength := by
      change
        dist (data.orbit.vertices.1 0) (data.orbit.vertices.2 0) =
          dist (data.orbit.replaced.1 0) (data.orbit.replaced.2 0)
      exact congrArg₂ dist hreplaceEven.symm hreplaceOdd.symm
    exact ⟨(hleft.trans hfirstEdge).trans_lt hedgeStrict,
      (hright.trans hfirstEdge).trans_lt hedgeStrict⟩
  have hfine :
      ∀ᶠ coordinates in 𝓝 center,
        GlobalReplacement.IsFineVertexData (radius / 2)
          (decode coordinates) := by
    apply Filter.eventually_all.mpr
    intro index
    let leftDistance : CriticalOrbitCoordinateEnergy.BasedCoordinate
        (E := E) source.sampled.pairCount → ℝ := fun coordinates =>
      dist ((decode coordinates).1 index.castSucc)
        ((decode coordinates).2 index)
    let rightDistance : CriticalOrbitCoordinateEnergy.BasedCoordinate
        (E := E) source.sampled.pairCount → ℝ := fun coordinates =>
      dist ((decode coordinates).2 index)
        ((decode coordinates).1 index.succ)
    have hevenLeft : ContinuousAt
        (fun coordinates =>
          (decode coordinates).1 index.castSucc) center :=
      ContinuousAt.comp
        (f := decode)
        (g := fun vertices => vertices.1 index.castSucc)
        (((continuous_apply index.castSucc).comp continuous_fst).continuousAt)
        hdecode
    have hodd : ContinuousAt
        (fun coordinates => (decode coordinates).2 index) center :=
      ContinuousAt.comp
        (f := decode)
        (g := fun vertices => vertices.2 index)
        (((continuous_apply index).comp continuous_snd).continuousAt)
        hdecode
    have hevenRight : ContinuousAt
        (fun coordinates => (decode coordinates).1 index.succ) center :=
      ContinuousAt.comp
        (f := decode)
        (g := fun vertices => vertices.1 index.succ)
        (((continuous_apply index.succ).comp continuous_fst).continuousAt)
        hdecode
    have hleftContinuous : ContinuousAt leftDistance center := by
      exact ContinuousAt.comp
        (f := fun coordinates =>
          ((decode coordinates).1 index.castSucc,
            (decode coordinates).2 index))
        (g := fun points : M × M => dist points.1 points.2)
        continuous_dist.continuousAt
        (hevenLeft.prodMk hodd)
    have hrightContinuous : ContinuousAt rightDistance center := by
      exact ContinuousAt.comp
        (f := fun coordinates =>
          ((decode coordinates).2 index,
            (decode coordinates).1 index.succ))
        (g := fun points : M × M => dist points.1 points.2)
        continuous_dist.continuousAt
        (hodd.prodMk hevenRight)
    have hleft :
        ∀ᶠ coordinates in 𝓝 center,
          leftDistance coordinates < radius / 2 := by
      apply hleftContinuous.eventually_lt continuousAt_const
      simpa only [leftDistance, hcenter] using (hcenterEdges index).1
    have hright :
        ∀ᶠ coordinates in 𝓝 center,
          rightDistance coordinates < radius / 2 := by
      apply hrightContinuous.eventually_lt continuousAt_const
      simpa only [rightDistance, hcenter] using (hcenterEdges index).2
    filter_upwards [hleft, hright] with coordinates hleft' hright'
    exact ⟨hleft'.le, hright'.le⟩
  filter_upwards [hfine] with coordinates hcoordinates
  exact ⟨
    CriticalOrbitCoordinateEnergy.basedDecodedVertices_based
      data.orbit coordinates,
    hcoordinates⟩

noncomputable def basedBufferedFineCoordinateSet
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source) :
    Set (CriticalOrbitCoordinateEnergy.BasedCoordinate
      (E := E) source.sampled.pairCount) :=
  {coordinates |
    CriticalOrbitCoordinateEnergy.basedDecodedVertices
        data.orbit coordinates ∈
      GlobalReplacement.fineBasedVertexData
        (M := M) (source.sampled.pairCount + 1)
          (curve 0) (radius / 2)}

structure BasedCoordinateMorseNormalFormData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) where
  first : FieldAlong (I := I)
    (geodesic (I := I) (M := M)
      (data.orbit.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data.orbit))
  second : FieldAlong (I := I)
    (geodesic (I := I) (M := M)
      (data.orbit.oddTriple 0).initial.1
      (energyCriticalOrbitUnitVelocity (I := I) data.orbit))
  margin : ℝ
  split : InjectivePlaneSplit
    (CriticalOrbitCoordinateEnergy.BasedCoordinate
      (E := E) source.sampled.pairCount)
    (fderiv ℝ
      (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
        (I := I) data.orbit first second) (0, 0))
  hlocal :
    IsLocalDiffeomorphAt
      𝓘(ℝ, (ℝ × ℝ) × split.complement)
      𝓘(ℝ, CriticalOrbitCoordinateEnergy.BasedCoordinate
        (E := E) source.sampled.pairCount) 2
      (split.chartMap
        (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
          (I := I) data.orbit first second)) 0
  straight :
    StraightenedTwoPlaneEnergy split.complement
      (split.chartEnergy
        (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
          (I := I) data.orbit first second)
        (CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
          data.orbit cov htor hmet hpinch hradiusPi))
  chart :
    TwoPlaneCompositeChart split
      (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
        (I := I) data.orbit first second) straight hlocal
  normalForm :
    AbstractMountainPass.OneParameterFamily.TwoPlaneMorseNormalForm
      (W := split.complement)
      (basedBufferedFineCoordinateSet (E := E) data)
      (CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
        data.orbit cov htor hmet hpinch hradiusPi)
      (sInf (Set.range source.bufferedFamily.width))
      (CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit)
      (fun coefficients => chart.decode (coefficients, 0))

set_option maxHeartbeats 1000000 in
theorem nonempty_basedCoordinateMorseNormalFormData
    (hdim : 3 ≤ Module.finrank ℝ E)
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2) :
    Nonempty
      (BasedCoordinateMorseNormalFormData
        data cov htor hmet hpinch hradiusPi) := by
  obtain ⟨first, second, margin, split, hlocal, straight,
      _hfirstParallel, _hsecondParallel, _hmargin⟩ :=
    CriticalOrbitCoordinateEnergy.exists_basedTwoBonnet_straightenedEnergy
      (I := I) (M := M) hdim data.orbit cov htor hmet hpinch
        hradiusPi data.pi_le_loopLength
  obtain ⟨chart⟩ :=
    straight.exists_compositeChart split
      (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
        (I := I) data.orbit first second) hlocal
  have hchartCenter :
      split.chartMap
          (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
            (I := I) data.orbit first second) 0 =
        CriticalOrbitCoordinateEnergy.basedCenterCoordinates
          data.orbit := by
    have hzero :
        split.split.symm (0 : (ℝ × ℝ) × split.complement) = 0 :=
      map_zero split.split.symm
    calc
      split.chartMap
          (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
            (I := I) data.orbit first second) 0 =
          CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
              (I := I) data.orbit first second 0 +
            split.split.symm 0 := rfl
      _ =
          CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
              (I := I) data.orbit first second 0 + 0 :=
        congrArg
          (fun value =>
            CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
              (I := I) data.orbit first second 0 + value)
          hzero
      _ =
          CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
            (I := I) data.orbit first second 0 :=
        add_zero _
      _ =
          CriticalOrbitCoordinateEnergy.basedCenterCoordinates
            data.orbit :=
        CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk_zero
          (I := I) data.orbit first second
  have hcompactSet :
      basedBufferedFineCoordinateSet (E := E) data ∈
        𝓝 (split.chartMap
          (CriticalOrbitCoordinateEnergy.basedTwoBonnetSampledVariationDisk
            (I := I) data.orbit first second) 0) := by
    rw [hchartCenter]
    exact data.eventually_basedDecodedVertices_mem_bufferedFine
  obtain ⟨normalForm⟩ :=
    AbstractMountainPass.OneParameterFamily.TwoPlaneCompositeChart.toMorseNormalForm
      chart hcompactSet
  have hcoordinateEnergy :
      CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
          data.orbit cov htor hmet hpinch hradiusPi
          (CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit) =
        sInf (Set.range source.bufferedFamily.width) := by
    calc
      CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
          data.orbit cov htor hmet hpinch hradiusPi
          (CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit) =
          CriticalOrbitCoordinateEnergy.basedDecodedEnergy data.orbit
            (CriticalOrbitCoordinateEnergy.basedCenterCoordinates
              data.orbit) :=
        (CriticalOrbitCoordinateEnergy.eventually_basedCoordinateEnergy_eq_basedDecodedEnergy
          data.orbit cov htor hmet hpinch hradiusPi).eq_of_nhds
      _ =
          GlobalEnergyReplacement.vertexDataEnergy data.orbit.replaced :=
        CriticalOrbitCoordinateEnergy.basedDecodedEnergy_center data.orbit
      _ =
          GlobalEnergyReplacement.vertexDataEnergy data.orbit.vertices := by
        rw [CriticalOrbitCoordinateEnergy.replaced_eq_vertices]
      _ = sInf (Set.range source.bufferedFamily.width) :=
        data.energy_eq_level
  have hnormalForm :
      AbstractMountainPass.OneParameterFamily.TwoPlaneMorseNormalForm
        (W := split.complement)
        (basedBufferedFineCoordinateSet (E := E) data)
        (CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
          data.orbit cov htor hmet hpinch hradiusPi)
        (sInf (Set.range source.bufferedFamily.width))
        (CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit)
        (fun coefficients => chart.decode (coefficients, 0)) := by
    simpa only [hchartCenter, hcoordinateEnergy] using normalForm
  exact ⟨{
    first := first
    second := second
    margin := margin
    split := split
    hlocal := hlocal
    straight := straight
    chart := chart
    normalForm := hnormalForm }⟩

noncomputable abbrev BufferedFineLoop
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source) :=
  {vertices //
    vertices ∈ GlobalReplacement.fineBasedVertexData
      (M := M) (source.sampled.pairCount + 1)
        (curve 0) (radius / 2)}

structure BufferedFineMorseNormalFormData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (coordinate :
      BasedCoordinateMorseNormalFormData
        data cov htor hmet hpinch hradiusPi) where
  disk : ℝ × ℝ → BufferedFineLoop data
  continuous_disk : Continuous disk
  normalForm :
    AbstractMountainPass.OneParameterFamily.TwoPlaneMorseNormalForm
      (W := coordinate.split.complement)
      (Set.univ : Set (BufferedFineLoop data))
      (fun loop : BufferedFineLoop data =>
        GlobalEnergyReplacement.vertexDataEnergy loop.1)
      (sInf (Set.range source.bufferedFamily.width))
      ⟨data.orbit.vertices, ⟨data.orbit.based, data.orbit.fine⟩⟩
      disk

set_option maxHeartbeats 1000000 in
theorem nonempty_bufferedFineMorseNormalFormData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (coordinate :
      BasedCoordinateMorseNormalFormData
        data cov htor hmet hpinch hradiusPi) :
    Nonempty
      (BufferedFineMorseNormalFormData
        data cov htor hmet hpinch hradiusPi coordinate) := by
  let center :=
    CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit
  let inverseSet :
      Set (CriticalOrbitCoordinateEnergy.BasedCoordinate
        (E := E) source.sampled.pairCount) :=
    {value |
      CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
          (CriticalOrbitCoordinateEnergy.basedDecodedVertices
            data.orbit value) = value}
  let energySet :
      Set (CriticalOrbitCoordinateEnergy.BasedCoordinate
        (E := E) source.sampled.pairCount) :=
    {value |
      CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
          data.orbit cov htor hmet hpinch hradiusPi value =
        CriticalOrbitCoordinateEnergy.basedDecodedEnergy data.orbit value}
  let goodSet :=
    CriticalOrbitCoordinateEnergy.basedCoordinateTargetSet data.orbit ∩
      inverseSet ∩ energySet
  have hgoodSet : goodSet ∈ 𝓝 center := by
    apply inter_mem
    · apply inter_mem
      · exact
          CriticalOrbitCoordinateEnergy.basedCoordinateTargetSet_mem_nhds
            data.orbit
      · exact
          CriticalOrbitCoordinateEnergy.eventually_basedEncodeVertices_basedDecodedVertices
            data.orbit
    · exact
        CriticalOrbitCoordinateEnergy.eventually_basedCoordinateEnergy_eq_basedDecodedEnergy
          data.orbit cov htor hmet hpinch hradiusPi
  have hdecodeGood :
      coordinate.normalForm.decode ⁻¹' goodSet ∈
        𝓝 (0 : (ℝ × ℝ) × coordinate.split.complement) := by
    apply coordinate.normalForm.continuous_decode_at
    rw [coordinate.normalForm.decode_zero]
    exact hgoodSet
  rw [Metric.mem_nhds_iff] at hdecodeGood
  obtain ⟨epsilon, hepsilon, hepsilonSubset⟩ := hdecodeGood
  let restrictedRadius :=
    min (coordinate.normalForm.coordinateRadius / 2) (epsilon / 2)
  have hrestrictedRadius : 0 < restrictedRadius := by
    dsimp only [restrictedRadius]
    exact lt_min
      (half_pos coordinate.normalForm.coordinateRadius_pos)
      (half_pos hepsilon)
  have hrestrictedRadius_le :
      restrictedRadius ≤ coordinate.normalForm.coordinateRadius := by
    dsimp only [restrictedRadius]
    exact (min_le_left _ _).trans (half_le_self
      coordinate.normalForm.coordinateRadius_pos.le)
  let restricted :=
    coordinate.normalForm.restrictRadius
      restrictedRadius hrestrictedRadius hrestrictedRadius_le
  have hdecodeGoodOnBall :
      ∀ value ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × coordinate.split.complement) restrictedRadius,
        coordinate.normalForm.decode value ∈ goodSet := by
    intro value hvalue
    apply hepsilonSubset
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hvalue
    exact hvalue.trans_lt ((min_le_right _ _).trans_lt
      (half_lt_self hepsilon))
  let clamp :
      ((ℝ × ℝ) × coordinate.split.complement) →
        (ℝ × ℝ) × coordinate.split.complement :=
    normClamp restrictedRadius
  have hclampContinuous : Continuous clamp :=
    normClamp_continuous hrestrictedRadius
  have hclampMem :
      ∀ value,
        clamp value ∈
          Metric.closedBall
            (0 : (ℝ × ℝ) × coordinate.split.complement)
            restrictedRadius := by
    intro value
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_normClamp_le hrestrictedRadius value
  let decode :
      ((ℝ × ℝ) × coordinate.split.complement) →
        BufferedFineLoop data := fun value =>
    ⟨CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
        (restricted.decode (clamp value)),
      restricted.decode_mem (clamp value) (hclampMem value)⟩
  have hdecodeContinuousBase : Continuous
      (fun value =>
        CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
          (restricted.decode (clamp value))) := by
    have hrestrictedDecode : Continuous
        (fun value => restricted.decode (clamp value)) :=
      restricted.continuous_decode.comp_continuous
        hclampContinuous hclampMem
    exact
      (CriticalOrbitCoordinateEnergy.basedDecodedVertices_continuousOn
        data.orbit).comp_continuous hrestrictedDecode
        (fun value => by
          have hgood :=
            hdecodeGoodOnBall (clamp value) (hclampMem value)
          change
            coordinate.normalForm.decode (clamp value) ∈
              CriticalOrbitCoordinateEnergy.basedCoordinateTargetSet data.orbit
          exact hgood.1.1)
  have hdecodeContinuous : Continuous decode := by
    exact hdecodeContinuousBase.subtype_mk _
  let disk : ℝ × ℝ → BufferedFineLoop data :=
    fun coefficients => decode (coefficients, 0)
  have hdiskContinuous : Continuous disk := by
    exact hdecodeContinuous.comp
      (continuous_id.prodMk continuous_const)
  let encode : BufferedFineLoop data →
      (ℝ × ℝ) × coordinate.split.complement := fun loop =>
    restricted.encode
      (CriticalOrbitCoordinateEnergy.basedEncodeVertices
        data.orbit loop.1)
  let sourceSet : Set (BufferedFineLoop data) :=
    {loop |
      CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit loop.1 ∈
          restricted.source ∧
        CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
            (CriticalOrbitCoordinateEnergy.basedEncodeVertices
              data.orbit loop.1) = loop.1}
  let centerLoop : BufferedFineLoop data :=
    ⟨data.orbit.vertices, ⟨data.orbit.based, data.orbit.fine⟩⟩
  have hcenterValue :
      centerLoop.1 = data.orbit.replaced := by
    dsimp only [centerLoop]
    exact
      (CriticalOrbitCoordinateEnergy.replaced_eq_vertices
        data.orbit).symm
  have hencodeBase : ContinuousAt
      (fun loop : BufferedFineLoop data =>
        CriticalOrbitCoordinateEnergy.basedEncodeVertices
          data.orbit loop.1) centerLoop := by
    have hraw : ContinuousAt
        (CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit)
        centerLoop.1 := by
      rw [hcenterValue]
      exact
        CriticalOrbitCoordinateEnergy.basedEncodeVertices_continuousAt
          data.orbit
    exact hraw.comp continuous_subtype_val.continuousAt
  have hencodeCenter :
      CriticalOrbitCoordinateEnergy.basedEncodeVertices
          data.orbit centerLoop.1 =
        CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit := by
    rw [hcenterValue,
      CriticalOrbitCoordinateEnergy.basedEncodeVertices_replaced]
  have hsourceMem : sourceSet ∈ 𝓝 centerLoop := by
    change
      {loop |
        CriticalOrbitCoordinateEnergy.basedEncodeVertices
            data.orbit loop.1 ∈ restricted.source} ∩
          {loop |
            CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                  data.orbit loop.1) = loop.1} ∈
        𝓝 centerLoop
    apply inter_mem
    · have hsourceAtCenter :
          restricted.source ∈
            𝓝 (CriticalOrbitCoordinateEnergy.basedEncodeVertices
              data.orbit centerLoop.1) := by
        rw [hcenterValue,
          CriticalOrbitCoordinateEnergy.basedEncodeVertices_replaced]
        exact restricted.source_mem
      exact hencodeBase hsourceAtCenter
    · have hinverse :=
        CriticalOrbitCoordinateEnergy.eventually_basedDecodedVertices_basedEncodeVertices
          data.orbit
      have hinverseCenter :
          ∀ᶠ vertices in 𝓝 centerLoop.1,
            AlternatingBasedBrokenLoop.IsBasedVertexData (curve 0) vertices →
              CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                    data.orbit vertices) =
                vertices := by
        simpa only [hcenterValue] using hinverse
      filter_upwards
        [continuous_subtype_val.continuousAt hinverseCenter]
          with loop hloop
      exact hloop loop.2.1
  have hcenterEncode : encode centerLoop = 0 := by
    dsimp only [encode, centerLoop]
    rw [← CriticalOrbitCoordinateEnergy.replaced_eq_vertices data.orbit,
      CriticalOrbitCoordinateEnergy.basedEncodeVertices_replaced]
    exact restricted.encode_center
  have hdecodeZero : decode 0 = centerLoop := by
    apply Subtype.ext
    have hclampZero : clamp 0 = 0 := by
      have hzeroBound :
          ‖(0 : (ℝ × ℝ) × coordinate.split.complement)‖ ≤
            restrictedRadius := by
        simpa using hrestrictedRadius.le
      exact normClamp_eq_self hrestrictedRadius hzeroBound
    have hrestrictedDecodeZero :
        restricted.decode 0 =
          CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit :=
      restricted.decode_zero
    change
      CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
          (restricted.decode (clamp 0)) =
        data.orbit.vertices
    calc
      CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
          (restricted.decode (clamp 0)) =
          CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
            (restricted.decode 0) :=
        congrArg
          (fun value =>
            CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
              (restricted.decode value))
          hclampZero
      _ =
          CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
            (CriticalOrbitCoordinateEnergy.basedCenterCoordinates data.orbit) :=
        congrArg
          (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit)
          hrestrictedDecodeZero
      _ = data.orbit.replaced :=
        CriticalOrbitCoordinateEnergy.basedDecodedVertices_center data.orbit
      _ = data.orbit.vertices :=
        CriticalOrbitCoordinateEnergy.replaced_eq_vertices data.orbit
  have hdiskDecode :
      ∀ coefficients : ℝ × ℝ,
        ‖coefficients‖ ≤ restrictedRadius →
          disk coefficients = decode (coefficients, 0) := by
    intro coefficients hcoefficients
    rfl
  have hnormalForm :
      AbstractMountainPass.OneParameterFamily.TwoPlaneMorseNormalForm
        (W := coordinate.split.complement)
        (Set.univ : Set (BufferedFineLoop data))
        (fun loop : BufferedFineLoop data =>
          GlobalEnergyReplacement.vertexDataEnergy loop.1)
        (sInf (Set.range source.bufferedFamily.width))
        centerLoop
        disk := by
    refine {
      encode := encode
      decode := decode
      residual := restricted.residual
      source := sourceSet
      coordinateRadius := restrictedRadius
      coordinateRadius_pos := hrestrictedRadius
      source_mem := hsourceMem
      encode_center := hcenterEncode
      continuous_encode := by
        exact ContinuousAt.comp_of_eq
          (x := centerLoop)
          (y := CriticalOrbitCoordinateEnergy.basedCenterCoordinates
            data.orbit)
          (f := fun loop : BufferedFineLoop data =>
            CriticalOrbitCoordinateEnergy.basedEncodeVertices
              data.orbit loop.1)
          (g := restricted.encode)
          restricted.continuous_encode hencodeBase hencodeCenter
      continuous_decode := hdecodeContinuous.continuousOn
      continuous_decode_at := hdecodeContinuous.continuousAt
      decode_zero := hdecodeZero
      decode_encode := by
        intro loop hloop
        apply Subtype.ext
        have hencodedBall :
            restricted.encode
                (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                  data.orbit loop.1) ∈
              Metric.closedBall
                (0 : (ℝ × ℝ) × coordinate.split.complement)
                restrictedRadius :=
          hloop.1.2
        have hclamp :
            clamp
                (restricted.encode
                  (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                    data.orbit loop.1)) =
              restricted.encode
                (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                  data.orbit loop.1) := by
          exact normClamp_eq_self hrestrictedRadius
            (by
            rw [Metric.mem_closedBall, dist_zero_right] at hencodedBall
            exact hencodedBall)
        change
          CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
              (restricted.decode
                (clamp
                  (restricted.encode
                    (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                      data.orbit loop.1)))) =
            loop.1
        calc
          CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
              (restricted.decode
                (clamp
                  (restricted.encode
                    (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                      data.orbit loop.1)))) =
              CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                (restricted.decode
                  (restricted.encode
                    (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                      data.orbit loop.1))) :=
            congrArg
              (fun value =>
                CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (restricted.decode value))
              hclamp
          _ =
              CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                  data.orbit loop.1) :=
            congrArg
              (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit)
              (restricted.decode_encode hloop.1)
          _ = loop.1 := hloop.2
      decode_mem_source := by
        intro value hvalue
        have hgood := hdecodeGoodOnBall value hvalue
        have hvalueNorm : ‖value‖ ≤ restrictedRadius := by
          rw [Metric.mem_closedBall, dist_zero_right] at hvalue
          exact hvalue
        have hclampValue : clamp value = value :=
          normClamp_eq_self hrestrictedRadius hvalueNorm
        have hdecodeClamp :
            restricted.decode (clamp value) = restricted.decode value :=
          congrArg restricted.decode hclampValue
        have hinverse :
            CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                  data.orbit (restricted.decode value)) =
              restricted.decode value :=
          hgood.1.2
        refine ⟨?_, ?_⟩
        · have hencoded :
              CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                    data.orbit (restricted.decode (clamp value))) =
                restricted.decode value := by
            calc
              CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                    data.orbit (restricted.decode (clamp value))) =
                  CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                    (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                      data.orbit (restricted.decode value)) :=
                congrArg
                  (fun coordinate =>
                    CriticalOrbitCoordinateEnergy.basedEncodeVertices
                      data.orbit
                      (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                        data.orbit (restricted.decode coordinate)))
                  hclampValue
              _ = restricted.decode value := hinverse
          have hmembership :
              (CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                    (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                      data.orbit (restricted.decode (clamp value))) ∈
                  restricted.source) =
                (restricted.decode value ∈ restricted.source) :=
            congrArg (fun coordinate => coordinate ∈ restricted.source)
              hencoded
          exact hmembership.mpr
            (restricted.decode_mem_source value hvalue)
        · change
            CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                    data.orbit (restricted.decode (clamp value)))) =
              CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                (restricted.decode (clamp value))
          calc
            CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                    data.orbit (restricted.decode (clamp value)))) =
                CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                    (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                      data.orbit (restricted.decode value))) := by
              exact congrArg
                (fun vertices =>
                  CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                    (CriticalOrbitCoordinateEnergy.basedEncodeVertices
                      data.orbit
                      (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                        data.orbit vertices)))
                hdecodeClamp
            _ =
                CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (restricted.decode value) :=
              congrArg
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit)
                hinverse
            _ =
                CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (restricted.decode (clamp value)) := by
              exact congrArg
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit)
                hdecodeClamp.symm
      encode_decode := by
        intro value hvalue
        have hvalueNorm : ‖value‖ ≤ restrictedRadius := by
          rw [Metric.mem_closedBall, dist_zero_right] at hvalue
          exact hvalue
        have hclampValue : clamp value = value :=
          normClamp_eq_self hrestrictedRadius hvalueNorm
        have hinverse :
            CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                  data.orbit (restricted.decode value)) =
              restricted.decode value :=
          (hdecodeGoodOnBall value hvalue).1.2
        change
          restricted.encode
              (CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (restricted.decode (clamp value)))) =
            value
        have hinner :
            CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (restricted.decode (clamp value))) =
              restricted.decode value := by
          calc
            CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                (CriticalOrbitCoordinateEnergy.basedDecodedVertices data.orbit
                  (restricted.decode (clamp value))) =
                CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                  (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                    data.orbit (restricted.decode value)) :=
              congrArg
                (fun coordinate =>
                  CriticalOrbitCoordinateEnergy.basedEncodeVertices data.orbit
                    (CriticalOrbitCoordinateEnergy.basedDecodedVertices
                      data.orbit (restricted.decode coordinate)))
                hclampValue
            _ = restricted.decode value := hinverse
        exact
          (congrArg restricted.encode hinner).trans
            (restricted.encode_decode value hvalue)
      decode_mem := by
        intro value hvalue
        exact Set.mem_univ _
      residual_zero := restricted.residual_zero
      continuous_residual := restricted.continuous_residual
      energy_decode := by
        intro value hvalue
        have hgood := hdecodeGoodOnBall value hvalue
        have hvalueNorm : ‖value‖ ≤ restrictedRadius := by
          rw [Metric.mem_closedBall, dist_zero_right] at hvalue
          exact hvalue
        have hclampValue : clamp value = value :=
          normClamp_eq_self hrestrictedRadius hvalueNorm
        change CriticalOrbitCoordinateEnergy.basedDecodedEnergy
            data.orbit (restricted.decode (clamp value)) =
          sInf (Set.range source.bufferedFamily.width) +
            restricted.residual value.2 - ‖value.1‖ ^ 2
        calc
          CriticalOrbitCoordinateEnergy.basedDecodedEnergy
              data.orbit (restricted.decode (clamp value)) =
              CriticalOrbitCoordinateEnergy.basedDecodedEnergy
                data.orbit (restricted.decode value) :=
            congrArg
              (fun coordinate =>
                CriticalOrbitCoordinateEnergy.basedDecodedEnergy
                  data.orbit (restricted.decode coordinate))
              hclampValue
          _ =
              CriticalOrbitCoordinateEnergy.basedCoordinateEnergy
                data.orbit cov htor hmet hpinch hradiusPi
                (restricted.decode value) :=
            hgood.2.symm
          _ =
              sInf (Set.range source.bufferedFamily.width) +
                restricted.residual value.2 - ‖value.1‖ ^ 2 :=
            restricted.energy_decode value hvalue
      disk_decode := by
        exact hdiskDecode
    }
  exact ⟨{
    disk := disk
    continuous_disk := hdiskContinuous
    normalForm := hnormalForm }⟩

theorem false_of_bufferedFineMorseNormalFormData
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hradiusPi : radius < Real.pi / 2)
    (coordinate :
      BasedCoordinateMorseNormalFormData
        data cov htor hmet hpinch hradiusPi)
    (buffered :
      BufferedFineMorseNormalFormData
        data cov htor hmet hpinch hradiusPi coordinate) :
    False := by
  have hpoint :
      data.orbit.vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (source.sampled.pairCount + 1)
            (curve 0) (radius / 2) :=
    ⟨data.orbit.based, data.orbit.fine⟩
  apply data.not_link
  apply
    AbstractMountainPass.OneParameterFamily.subtype_link_implies_ambient
      hpoint
  exact
    buffered.normalForm.strictLowerDiskAccessAt.connected
      buffered.continuous_disk

theorem exists_positive_radius_lt_globalInjectivityRadius_pi_div_two
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    ∃ radius : ℝ, 0 < radius ∧
      radius < globalInjectivityRadius (I := I) (M := M) ∧
      radius < Real.pi / 2 := by
  obtain ⟨uniformRadius, huniformRadius, hcut⟩ :=
    exists_uniform_radial_minimizing_time
      (I := I) (M := M) hdim cov htor hmet hpinch
  let radii : Set ℝ :=
    {radius | ∃ p : M, ∃ velocity : TangentSpace I p,
      ‖velocity‖ = 1 ∧
        radius = cutTime (I := I) (M := M) p velocity}
  have hradiiNonempty : radii.Nonempty := by
    obtain ⟨state, hstate⟩ :=
      unitTangentStateSet_nonempty (I := I) (M := M) (by omega)
    exact ⟨cutTimeState (I := I) (M := M) state,
      state.1, state.2, hstate, rfl⟩
  have huniformGlobal :
      uniformRadius ≤
        globalInjectivityRadius (I := I) (M := M) := by
    change uniformRadius ≤ sInf radii
    apply le_csInf hradiiNonempty
    rintro value ⟨p, velocity, hvelocity, rfl⟩
    exact hcut p velocity hvelocity
  let radius := min uniformRadius (Real.pi / 2) / 2
  have hminimum : 0 < min uniformRadius (Real.pi / 2) :=
    lt_min huniformRadius (half_pos Real.pi_pos)
  refine ⟨radius, half_pos hminimum, ?_, ?_⟩
  · dsimp only [radius]
    have hradiusUniform :
        min uniformRadius (Real.pi / 2) / 2 < uniformRadius := by
      exact (half_lt_self hminimum).trans_le (min_le_left _ _)
    exact hradiusUniform.trans_le huniformGlobal
  · dsimp only [radius]
    have hradiusHalfPi :
        min uniformRadius (Real.pi / 2) / 2 < Real.pi / 2 := by
      exact (half_lt_self hminimum).trans_le (min_le_right _ _)
    exact hradiusHalfPi

set_option maxHeartbeats 1000000 in
theorem false_of_closedGeodesicLoop_lt_pi
    [SimplyConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (hlength : length < Real.pi) :
    False := by
  obtain ⟨radius, hradius, hglobal, hradiusPi⟩ :=
    exists_positive_radius_lt_globalInjectivityRadius_pi_div_two
      (I := I) (M := M) (by omega) cov htor hmet hpinch
  obtain ⟨source⟩ :=
    MorseMinimax.nonempty_closedLoopRadialEnergySweepData
      (I := I) hloop radius hradius hglobal
  obtain ⟨data⟩ :=
    nonempty_disconnectedCriticalOrbitData
      source cov htor hmet hpinch hlength
  obtain ⟨coordinate⟩ :=
    nonempty_basedCoordinateMorseNormalFormData
      (I := I) hdim data cov htor hmet hpinch hradiusPi
  obtain ⟨buffered⟩ :=
    nonempty_bufferedFineMorseNormalFormData
      (I := I) data cov htor hmet hpinch hradiusPi coordinate
  exact
    data.false_of_bufferedFineMorseNormalFormData
      cov htor hmet hpinch hradiusPi coordinate buffered

theorem hasNoClosedGeodesicLoopBelowPi
    [SimplyConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    HasNoClosedGeodesicLoopBelowPi (I := I) (M := M) := by
  intro curve period length hloop hlength
  exact false_of_closedGeodesicLoop_lt_pi
    (I := I) hdim cov htor hmet hpinch hloop hlength

set_option maxHeartbeats 3000000 in
theorem pi_div_two_le_globalInjectivityRadius_of_finrank_two
    [SimplyConnectedSpace M]
    (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Real.pi / 2 ≤
      globalInjectivityRadius (I := I) (M := M) := by
  by_contra hbound
  have hglobal :
      globalInjectivityRadius (I := I) (M := M) < Real.pi / 2 :=
    lt_of_not_ge hbound
  obtain ⟨state, hstate, hminimal⟩ :=
    exists_unitTangentState_isMinOn_cutTimeState_of_global_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
        (unitTangentStateSet_nonempty
          (I := I) (M := M) (by omega)) hglobal
  have hglobalEq :=
    globalInjectivityRadius_eq_cutTimeState_of_isMinOn
      (I := I) (M := M) state hstate hminimal
  have hcutLt :
      cutTimeState (I := I) (M := M) state < Real.pi / 2 := by
    rw [← hglobalEq]
    exact hglobal
  obtain ⟨loop⟩ :=
    exists_minimalCutPeriodicLoopData_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch
        state hstate hminimal hcutLt
  exact
    false_of_minimalCutPeriodicLoopData_of_finrank_two
      (I := I) (M := M) cov htor hmet hpinch hdim
        state hstate hminimal hcutLt loop

set_option maxHeartbeats 7000000 in
theorem sphereHomeomorph_of_finrank_two
    [SimplyConnectedSpace M]
    (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Nonempty
      (M ≃ₜ sphere
        (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_injectivity_of_globalHingeComparison
    (I := I) (by omega) cov htor hmet hpinch
  · exact
      pi_div_two_le_globalInjectivityRadius_of_finrank_two
        (I := I) (M := M) hdim cov htor hmet hpinch
  · exact globalWeakHingeComparison
      (I := I) (M := M) (by omega) cov htor hmet hpinch

set_option maxHeartbeats 7000000 in
theorem sphereHomeomorph_of_three_le
    [SimplyConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Nonempty
      (M ≃ₜ sphere
        (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  apply sphereHomeomorph_of_noShortLoop_of_globalHingeComparison
    (I := I) (by omega) cov htor hmet hpinch
  · exact hasNoClosedGeodesicLoopBelowPi
      (I := I) hdim cov htor hmet hpinch
  · exact globalWeakHingeComparison
      (I := I) (M := M) (by omega) cov htor hmet hpinch

set_option maxHeartbeats 7000000 in
theorem sphereHomeomorph_of_two_le
    [SimplyConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Nonempty
      (M ≃ₜ sphere
        (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  by_cases htwo : Module.finrank ℝ E = 2
  · exact sphereHomeomorph_of_finrank_two
      (I := I) (M := M) htwo cov htor hmet hpinch
  · exact sphereHomeomorph_of_three_le
      (I := I) (M := M) (by omega) cov htor hmet hpinch

theorem eventually_twoBonnetSampledVariationDisk_mem_bufferedFine
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (first second : FieldAlong (I := I)
      (geodesic (I := I) (M := M)
        (data.orbit.oddTriple 0).initial.1
        (energyCriticalOrbitUnitVelocity (I := I) data.orbit))) :
    ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
      twoBonnetSampledVariationDisk
          (I := I) data.orbit first second coefficients ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (source.sampled.pairCount + 1)
            (curve 0) (radius / 2) := by
  let disk :=
    twoBonnetSampledVariationDisk
      (I := I) data.orbit first second
  have hdisk : Continuous disk :=
    continuous_twoBonnetSampledVariationDisk
      (I := I) (M := M) data.orbit first second
  have hcenter :
      disk 0 = data.orbit.vertices :=
    twoBonnetSampledVariationDisk_zero
      (I := I) (M := M) data.orbit first second
  have hedgeStrict : data.orbit.edgeLength < radius / 2 :=
    data.edgeLength_le_quarter.trans_lt (by linarith [hradius])
  have hreplace :
      GlobalReplacement.replaceOddVertices
          (I := I) radius hradius hglobal data.orbit.vertices =
        data.orbit.vertices :=
    data.orbit.critical.1.replaceOddVertices_eq
      (I := I) radius (radius / 2) hradius hglobal
        data.orbit.two_edgeBound_le data.orbit.fine
  have hcenterEdges :
      ∀ index : Fin (source.sampled.pairCount + 1),
        dist (data.orbit.vertices.1 index.castSucc)
            (data.orbit.vertices.2 index) < radius / 2 ∧
          dist (data.orbit.vertices.2 index)
            (data.orbit.vertices.1 index.succ) < radius / 2 := by
    intro index
    have hleft :=
      GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_left_edge_eq_first
        (I := I) radius (radius / 2) hradius hglobal
          data.orbit.two_edgeBound_le data.orbit.fine
            data.orbit.critical index
    have hright :=
      GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_right_edge_eq_first
        (I := I) radius (radius / 2) hradius hglobal
          data.orbit.two_edgeBound_le data.orbit.fine
            data.orbit.critical index
    rw [hreplace] at hleft hright
    have hreplaceEven :
        data.orbit.replaced.1 0 = data.orbit.vertices.1 0 := by
      simpa only [
        PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.replaced] using
        congrArg (fun vertices => vertices.1 0) hreplace
    have hreplaceOdd :
        data.orbit.replaced.2 0 = data.orbit.vertices.2 0 := by
      simpa only [
        PolygonHomotopy.FillingSampling.EnergyCriticalOrbitData.replaced] using
        congrArg (fun vertices => vertices.2 0) hreplace
    have hfirstEdge :
        dist (data.orbit.vertices.1 0) (data.orbit.vertices.2 0) =
          data.orbit.edgeLength := by
      change
        dist (data.orbit.vertices.1 0) (data.orbit.vertices.2 0) =
          dist (data.orbit.replaced.1 0) (data.orbit.replaced.2 0)
      exact congrArg₂ dist hreplaceEven.symm hreplaceOdd.symm
    exact ⟨(hleft.trans hfirstEdge).trans_lt hedgeStrict,
      (hright.trans hfirstEdge).trans_lt hedgeStrict⟩
  have hfine :
      ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
        GlobalReplacement.IsFineVertexData (radius / 2)
          (disk coefficients) := by
    apply Filter.eventually_all.mpr
    intro index
    let leftDistance : ℝ × ℝ → ℝ := fun coefficients =>
      dist ((disk coefficients).1 index.castSucc)
        ((disk coefficients).2 index)
    let rightDistance : ℝ × ℝ → ℝ := fun coefficients =>
      dist ((disk coefficients).2 index)
        ((disk coefficients).1 index.succ)
    have hleftContinuous : Continuous leftDistance := by
      exact continuous_dist.comp
        ((((continuous_apply index.castSucc).comp continuous_fst).comp hdisk).prodMk
          (((continuous_apply index).comp continuous_snd).comp hdisk))
    have hrightContinuous : Continuous rightDistance := by
      exact continuous_dist.comp
        ((((continuous_apply index).comp continuous_snd).comp hdisk).prodMk
          (((continuous_apply index.succ).comp continuous_fst).comp hdisk))
    have hleft :
        ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
          leftDistance coefficients < radius / 2 := by
      apply hleftContinuous.continuousAt.eventually_lt continuousAt_const
      simpa only [leftDistance, hcenter] using (hcenterEdges index).1
    have hright :
        ∀ᶠ coefficients in 𝓝 (0 : ℝ × ℝ),
          rightDistance coefficients < radius / 2 := by
      apply hrightContinuous.continuousAt.eventually_lt continuousAt_const
      simpa only [rightDistance, hcenter] using (hcenterEdges index).2
    filter_upwards [hleft, hright] with coefficients hleft' hright'
    exact ⟨hleft'.le, hright'.le⟩
  filter_upwards [hfine] with coefficients hcoefficients
  exact ⟨twoBonnetSampledVariationDisk_based
      (I := I) (M := M) data.orbit first second coefficients,
    hcoefficients⟩

theorem nonempty_bufferedStrictLowerDiskWindow
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Nonempty
      (BufferedStrictLowerDiskWindow
        (GlobalReplacement.fineBasedVertexData
          (M := M) (source.sampled.pairCount + 1)
            (curve 0) (radius / 2))
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        data.orbit.vertices) := by
  obtain ⟨first, second, detour, hdisk⟩ :=
    exists_twoBonnetStrictLowerDiskWindow
      (I := I) (M := M) hdim cov htor hmet hpinch
        data.orbit data.pi_le_loopLength
  refine ⟨{
    toStrictLowerDiskWindow := detour
    eventually_mem := ?_ }⟩
  have heventually :=
    data.eventually_twoBonnetSampledVariationDisk_mem_bufferedFine
      first second
  simpa only [hdisk] using heventually

theorem nonempty_strictLowerDiskBoundary
    {curve : ℝ → M} {period length : ℝ}
    {hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length}
    {radius : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {source :
      MorseMinimax.ClosedLoopRadialEnergySweepData
        (I := I) hloop radius hradius hglobal}
    (data : DisconnectedCriticalOrbitData (I := I) source)
    (hdim : 3 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    Nonempty
      (StrictLowerDiskBoundary
        (GlobalEnergyReplacement.vertexDataEnergy (M := M))
        data.orbit.vertices) :=
  nonempty_twoBonnetStrictLowerDiskBoundary
    (I := I) (M := M) hdim cov htor hmet hpinch
      data.orbit data.pi_le_loopLength

end DisconnectedCriticalOrbitData

end MorseDetour

end Submission.SphereTheorem
