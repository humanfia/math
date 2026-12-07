import Submission.SphereTheorem.MountainPass
import Submission.SphereTheorem.LongHomotopy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Filter Set MeasureTheory
open scoped Bundle ContDiff Interval Manifold Topology

namespace Submission.SphereTheorem

noncomputable def normClamp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (radius : ℝ) (vector : V) : V :=
  (radius / max radius ‖vector‖) • vector

theorem normClamp_continuous
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) :
    Continuous (normClamp (V := V) radius) := by
  have hdenominator : Continuous (fun vector : V =>
      max radius ‖vector‖) :=
    continuous_const.max continuous_norm
  have hdenominatorNe : ∀ vector : V,
      max radius ‖vector‖ ≠ 0 := by
    intro vector
    exact ne_of_gt (hradius.trans_le (le_max_left radius ‖vector‖))
  exact
    (continuous_const.div hdenominator hdenominatorNe).smul continuous_id

theorem normClamp_eq_self
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) {vector : V}
    (hvector : ‖vector‖ ≤ radius) :
    normClamp radius vector = vector := by
  unfold normClamp
  rw [max_eq_left hvector, div_self hradius.ne', one_smul]

theorem norm_normClamp_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {radius : ℝ} (hradius : 0 < radius) (vector : V) :
    ‖normClamp radius vector‖ ≤ radius := by
  by_cases hvector : ‖vector‖ ≤ radius
  · rw [normClamp_eq_self hradius hvector]
    exact hvector
  · have hvectorPos : 0 < ‖vector‖ :=
      hradius.trans (lt_of_not_ge hvector)
    unfold normClamp
    rw [norm_smul, Real.norm_eq_abs, max_eq_right (le_of_not_ge hvector),
      abs_of_pos (div_pos hradius hvectorPos),
      div_mul_cancel₀ radius hvectorPos.ne']

lemma intervalIntegral_const_mul_id (constant last : ℝ) :
    (∫ x in 0..last, constant * x) = constant * last ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

lemma energy_quadratic_drop_bounds
    (energy : ℝ → ℝ) (curvature bound radius parameter : ℝ)
    (hparameter : parameter ∈ Icc 0 radius)
    (hregular : ∀ current ∈ Icc 0 radius,
      ContDiffAt ℝ 2 energy current)
    (hfirstZero : deriv energy 0 = 0)
    (hsecondLower : ∀ current ∈ Icc 0 radius,
      -bound ≤ deriv (deriv energy) current)
    (hsecondUpper : ∀ current ∈ Icc 0 radius,
      deriv (deriv energy) current ≤ -curvature) :
    curvature / 2 * parameter ^ 2 ≤ energy 0 - energy parameter ∧
      energy 0 - energy parameter ≤ bound / 2 * parameter ^ 2 := by
  have hparameterNonneg : 0 ≤ parameter := hparameter.1
  have hsubset (current : ℝ) (hcurrent : current ∈ Icc 0 parameter) :
      current ∈ Icc 0 radius :=
    ⟨hcurrent.1, hcurrent.2.trans hparameter.2⟩
  have hfirstDifferentiable :
      ∀ current ∈ Icc 0 parameter,
        DifferentiableAt ℝ (deriv energy) current := by
    intro current hcurrent
    have hderivRegular : ContDiffAt ℝ 1 (deriv energy) current :=
      (hregular current (hsubset current hcurrent)).derivWithin (m := 1)
        (by norm_num)
    exact hderivRegular.differentiableAt (by norm_num)
  have hsecondContinuous :
      ContinuousOn (deriv (deriv energy)) (Icc 0 parameter) := by
    intro current hcurrent
    have hderivRegular : ContDiffAt ℝ 1 (deriv energy) current :=
      (hregular current (hsubset current hcurrent)).derivWithin (m := 1)
        (by norm_num)
    have hsecondRegular : ContDiffAt ℝ 0 (deriv (deriv energy)) current :=
      hderivRegular.derivWithin (m := 0) (by norm_num)
    exact hsecondRegular.continuousAt.continuousWithinAt
  have hfirstBounds : ∀ current ∈ Icc 0 parameter,
      -bound * current ≤ deriv energy current ∧
        deriv energy current ≤ -curvature * current := by
    intro current hcurrent
    have hcurrentNonneg : 0 ≤ current := hcurrent.1
    have hcurrentSubset (value : ℝ) (hvalue : value ∈ Icc 0 current) :
        value ∈ Icc 0 radius :=
      ⟨hvalue.1, hvalue.2.trans (hcurrent.2.trans hparameter.2)⟩
    have hsecondContinuousCurrent :
        ContinuousOn (deriv (deriv energy)) (Icc 0 current) :=
      hsecondContinuous.mono (Icc_subset_Icc_right hcurrent.2)
    have hsecondContinuousCurrentU :
        ContinuousOn (deriv (deriv energy)) [[0, current]] := by
      simpa only [uIcc_of_le hcurrentNonneg] using
        hsecondContinuousCurrent
    have hsecondIntegrableCurrent :
        IntervalIntegrable (deriv (deriv energy)) volume 0 current :=
      hsecondContinuousCurrentU.intervalIntegrable
    have hlowerIntegral := intervalIntegral.integral_mono_on hcurrentNonneg
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => -bound) volume 0 current)
      hsecondIntegrableCurrent
      (fun value hvalue => hsecondLower value (hcurrentSubset value hvalue))
    have hupperIntegral := intervalIntegral.integral_mono_on hcurrentNonneg
      hsecondIntegrableCurrent
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => -curvature) volume 0 current)
      (fun value hvalue => hsecondUpper value (hcurrentSubset value hvalue))
    have hfirstCurrent :
        (∫ value in 0..current, deriv (deriv energy) value) =
          deriv energy current - deriv energy 0 := by
      apply intervalIntegral.integral_deriv_eq_sub
      · intro value hvalue
        rw [uIcc_of_le hcurrentNonneg] at hvalue
        exact hfirstDifferentiable value
          ⟨hvalue.1, hvalue.2.trans hcurrent.2⟩
      · exact hsecondIntegrableCurrent
    rw [intervalIntegral.integral_const, hfirstCurrent, hfirstZero] at hlowerIntegral
    rw [intervalIntegral.integral_const, hfirstCurrent, hfirstZero] at hupperIntegral
    simp only [sub_zero, smul_eq_mul] at hlowerIntegral hupperIntegral
    constructor
    · nlinarith [hlowerIntegral]
    · nlinarith [hupperIntegral]
  have henergyDifferentiable :
      ∀ current ∈ Icc 0 parameter, DifferentiableAt ℝ energy current := by
    intro current hcurrent
    exact (hregular current (hsubset current hcurrent)).differentiableAt
      (by norm_num)
  have hfirstContinuous : ContinuousOn (deriv energy) (Icc 0 parameter) := by
    intro current hcurrent
    have hderivRegular : ContDiffAt ℝ 1 (deriv energy) current :=
      (hregular current (hsubset current hcurrent)).derivWithin (m := 1)
        (by norm_num)
    exact hderivRegular.continuousAt.continuousWithinAt
  have hfirstContinuousU : ContinuousOn (deriv energy) [[0, parameter]] := by
    simpa only [uIcc_of_le hparameterNonneg] using hfirstContinuous
  have hfirstIntegrable :
      IntervalIntegrable (deriv energy) volume 0 parameter :=
    hfirstContinuousU.intervalIntegrable
  have henergyFTC :
      (∫ current in 0..parameter, deriv energy current) =
        energy parameter - energy 0 := by
    apply intervalIntegral.integral_deriv_eq_sub
    · intro current hcurrent
      rw [uIcc_of_le hparameterNonneg] at hcurrent
      exact henergyDifferentiable current hcurrent
    · exact hfirstIntegrable
  have hlowerEnergy := intervalIntegral.integral_mono_on hparameterNonneg
    ((continuous_const.mul continuous_id).intervalIntegrable 0 parameter)
    hfirstIntegrable
    (fun current hcurrent => (hfirstBounds current hcurrent).1)
  have hupperEnergy := intervalIntegral.integral_mono_on hparameterNonneg
    hfirstIntegrable
    ((continuous_const.mul continuous_id).intervalIntegrable 0 parameter)
    (fun current hcurrent => (hfirstBounds current hcurrent).2)
  change (∫ current in 0..parameter, -bound * current) ≤
      (∫ current in 0..parameter, deriv energy current) at hlowerEnergy
  change (∫ current in 0..parameter, deriv energy current) ≤
      (∫ current in 0..parameter, -curvature * current) at hupperEnergy
  rw [intervalIntegral_const_mul_id] at hlowerEnergy
  rw [intervalIntegral_const_mul_id] at hupperEnergy
  rw [henergyFTC] at hlowerEnergy hupperEnergy
  constructor <;> nlinarith

lemma energy_strictAntiOn_of_second_derivative_neg
    (energy : ℝ → ℝ) (radius : ℝ) (hradius : 0 < radius)
    (hregular : ∀ parameter ∈ Icc 0 radius,
      ContDiffAt ℝ 2 energy parameter)
    (hfirstZero : deriv energy 0 = 0)
    (hsecond : ∀ parameter ∈ Icc 0 radius,
      deriv (deriv energy) parameter < 0) :
    StrictAntiOn energy (Icc 0 radius) := by
  have hfirstContinuous : ContinuousOn (deriv energy) (Icc 0 radius) := by
    intro parameter hparameter
    have hderivRegular : ContDiffAt ℝ 1 (deriv energy) parameter :=
      (hregular parameter hparameter).derivWithin (m := 1) (by norm_num)
    exact hderivRegular.continuousAt.continuousWithinAt
  have hfirstStrict : StrictAntiOn (deriv energy) (Icc 0 radius) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 radius) hfirstContinuous
      (fun parameter hparameter => by
        have hclosed : parameter ∈ Icc 0 radius :=
          interior_subset hparameter
        have hderivRegular : ContDiffAt ℝ 1 (deriv energy) parameter :=
          (hregular parameter hclosed).derivWithin (m := 1) (by norm_num)
        rw [(hderivRegular.differentiableAt
          (by norm_num)).hasDerivAt.deriv]
        exact hsecond parameter hclosed)
  have hfirstNegative : ∀ parameter ∈ Ioo 0 radius,
      deriv energy parameter < 0 := by
    intro parameter hparameter
    have hstrict := hfirstStrict
      (left_mem_Icc.mpr hradius.le)
      ⟨hparameter.1.le, hparameter.2.le⟩ hparameter.1
    rwa [hfirstZero] at hstrict
  have henergyContinuous : ContinuousOn energy (Icc 0 radius) := by
    intro parameter hparameter
    exact (hregular parameter hparameter).continuousAt.continuousWithinAt
  exact strictAntiOn_of_deriv_neg (convex_Icc 0 radius) henergyContinuous
    (fun parameter hparameter => by
      have hclosed : parameter ∈ Icc 0 radius :=
        interior_subset hparameter
      rw [((hregular parameter hclosed).differentiableAt
        (by norm_num)).hasDerivAt.deriv]
      have hopen : parameter ∈ Ioo 0 radius := by
        simpa only [interior_Icc, hradius.le] using hparameter
      exact hfirstNegative parameter hopen)

namespace FiniteEdgeCoordinateEnergy

open LongHomotopy

variable
  {ι κ V : Type*}
  [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def value
    (source target : ι → κ)
    (edgeEnergy : ι → (V × V → ℝ))
    (coordinates : κ → V) : ℝ :=
  ∑ edge, edgeEnergy edge
    (coordinates (source edge), coordinates (target edge))

theorem contDiffAt
    (source target : ι → κ)
    (edgeEnergy : ι → (V × V → ℝ))
    (center : κ → V) (order : ℕ∞)
    (hedge : ∀ edge,
      ContDiffAt ℝ order (edgeEnergy edge)
        (center (source edge), center (target edge))) :
    ContDiffAt ℝ order
      (value source target edgeEnergy) center := by
  unfold value
  apply ContDiffAt.sum
  intro edge _
  apply (hedge edge).comp center
  exact
    (contDiffAt_apply ℝ (fun _ : κ => V) (source edge) center).prodMk
      (contDiffAt_apply ℝ (fun _ : κ => V) (target edge) center)

section Geometric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun point : M => TangentSpace I point)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun point : M => TangentSpace I point)]
  [IsRiemannianManifold I M]

structure GeometricData
    (source target : ι → κ) (point : κ → M) where
  tangent : (edge : ι) → TangentSpace I (point (source edge))
  endpoint :
    ∀ edge,
      expMap (I := I) (M := M) (point (source edge)) (tangent edge) =
        point (target edge)
  tangentMap_injective :
    ∀ edge,
      Function.Injective
        (expMapTangentMap (I := I) (M := M)
          (point (source edge)) (tangent edge))

noncomputable def centerCoordinates
    (point : κ → M) : κ → E :=
  fun vertex => extChartAt I (point vertex) (point vertex)

noncomputable def geometricEdgeEnergy
    {source target : ι → κ} {point : κ → M}
    (data : GeometricData (I := I) source target point)
    (edge : ι) : E × E → ℝ :=
  expMapEndpointCoordinateEnergy
    (I := I) (M := M)
    (point (source edge)) (data.tangent edge)
    (data.tangentMap_injective edge)

noncomputable def geometricValue
    {source target : ι → κ} {point : κ → M}
    (data : GeometricData (I := I) source target point)
    (coordinates : κ → E) : ℝ :=
  value source target (geometricEdgeEnergy data) coordinates

omit [Fintype ι] [Fintype κ] [CompleteSpace E]
  [Nonempty M] [IsRiemannianManifold I M] in
theorem targetCoordinate_eq_centerPair
    {source target : ι → κ} {point : κ → M}
    (data : GeometricData (I := I) source target point)
    (edge : ι) :
    expMapEndpointTargetCoordinate
        (I := I) (M := M)
        (point (source edge)) (data.tangent edge) =
      (centerCoordinates (I := I) point (source edge),
        centerCoordinates (I := I) point (target edge)) := by
  rw [expMapEndpointTargetCoordinate_eq, data.endpoint edge]
  rfl

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem geometric_contDiffAt
    {source target : ι → κ} {point : κ → M}
    (data : GeometricData (I := I) source target point) :
    ContDiffAt ℝ 2 (geometricValue data)
      (centerCoordinates (I := I) point) := by
  apply contDiffAt source target (geometricEdgeEnergy data)
  intro edge
  have hedge :=
    expMapEndpointCoordinateEnergy_contDiffAt
      (I := I) (M := M)
      (point (source edge)) (data.tangent edge)
      (data.tangentMap_injective edge)
  rw [targetCoordinate_eq_centerPair data edge] at hedge
  exact hedge

omit [Fintype κ] [Nonempty M] [IsRiemannianManifold I M] in
theorem geometricValue_center
    {source target : ι → κ} {point : κ → M}
    (data : GeometricData (I := I) source target point) :
    geometricValue data (centerCoordinates (I := I) point) =
      ∑ edge, ‖data.tangent edge‖ ^ 2 := by
  unfold geometricValue value geometricEdgeEnergy
  apply Finset.sum_congr rfl
  intro edge _
  rw [← targetCoordinate_eq_centerPair data edge]
  exact expMapEndpointCoordinateEnergy_center
    (I := I) (M := M)
    (point (source edge)) (data.tangent edge)
    (data.tangentMap_injective edge)

end Geometric

end FiniteEdgeCoordinateEnergy

theorem injective_fderiv_of_stationary_strictNegativeRays
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {energy : V → ℝ} {disk : ℝ × ℝ → V} {center : V}
    (henergy : ContDiffAt ℝ 2 energy center)
    (hstationary : fderiv ℝ energy center = 0)
    (hdisk : ContDiffAt ℝ 2 disk (0, 0))
    (hdiskZero : disk (0, 0) = center)
    (hnegative : ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
      deriv (deriv (fun parameter =>
        energy (disk (parameter * coefficients.1,
          parameter * coefficients.2)))) 0 < 0) :
    Function.Injective (fderiv ℝ disk (0, 0)) := by
  intro first second heq
  apply sub_eq_zero.mp
  let coefficients := first - second
  by_contra hcoefficients
  change first - second ≠ (0, 0) at hcoefficients
  have hcoefficientsPair : coefficients ≠ (0, 0) := by
    simpa only [coefficients] using hcoefficients
  let line : ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ coefficients
  let inner : ℝ → V := disk ∘ line
  have hline : ContDiffAt ℝ 2 line 0 := line.contDiff.contDiffAt
  have hlineZero : line 0 = (0, 0) := by
    change line 0 = (0 : ℝ × ℝ)
    exact line.map_zero
  have hlineOne : line 1 = coefficients := by simp [line]
  have hinnerZero : inner 0 = center := by
    simp only [inner, Function.comp_apply, hlineZero, hdiskZero]
  have hinner : ContDiffAt ℝ 2 inner 0 := by
    have houter := hdisk
    rw [← hlineZero] at houter
    exact houter.comp 0 hline
  have hdiskAtLine : DifferentiableAt ℝ disk (line 0) := by
    rw [hlineZero]
    exact hdisk.differentiableAt (by norm_num)
  have hinnerFDeriv :=
    hdiskAtLine.hasFDerivAt.comp 0 line.hasFDerivAt
  have hinnerDeriv :
      deriv inner 0 = fderiv ℝ disk (0, 0) coefficients := by
    rw [← fderiv_apply_one_eq_deriv]
    change fderiv ℝ inner 0 1 = _
    rw [hinnerFDeriv.fderiv, ContinuousLinearMap.comp_apply, hlineOne,
      hlineZero]
  have hmapZero : fderiv ℝ disk (0, 0) coefficients = 0 := by
    dsimp only [coefficients]
    rw [map_sub, heq, sub_self]
  have hinnerDerivZero : deriv inner 0 = 0 :=
    hinnerDeriv.trans hmapZero
  have houter : ContDiffAt ℝ 2 energy (inner 0) := by
    rwa [hinnerZero]
  have houterDeriv : fderiv ℝ energy (inner 0) = 0 := by
    rwa [hinnerZero]
  have hformula := iteratedDeriv_vcomp_two houter hinner
  have hfirstTerm :
      (iteratedFDeriv ℝ 2 energy (inner 0))
          (fun _ => deriv inner 0) = 0 := by
    rw [hinnerDerivZero]
    exact ContinuousMultilinearMap.map_zero _
  have hiterated : iteratedDeriv 2 (energy ∘ inner) 0 = 0 := by
    rw [hformula, hfirstTerm, houterDeriv]
    simp only [zero_apply, add_zero]
  have hrayFunction :
      energy ∘ inner = fun parameter =>
        energy (disk (parameter * coefficients.1,
          parameter * coefficients.2)) := by
    funext parameter
    simp only [inner, line, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    rfl
  have hrayZero :
      deriv (deriv (fun parameter =>
        energy (disk (parameter * coefficients.1,
          parameter * coefficients.2)))) 0 = 0 := by
    rw [hrayFunction] at hiterated
    simpa only [iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using hiterated
  have hneg := hnegative coefficients hcoefficientsPair
  rw [hrayZero] at hneg
  exact (lt_self_iff_false 0).mp hneg

structure InjectivePlaneSplit
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (plane : (ℝ × ℝ) →L[ℝ] V) where
  complement : Submodule ℝ V
  split : V ≃L[ℝ] ((ℝ × ℝ) × complement)
  split_plane :
    ∀ coefficients, split (plane coefficients) = (coefficients, 0)

theorem exists_injectivePlaneSplit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (plane : (ℝ × ℝ) →L[ℝ] V)
    (hplane : Function.Injective plane) :
    Nonempty (InjectivePlaneSplit V plane) := by
  let range : Submodule ℝ V := plane.range
  obtain ⟨complement, hcomplement⟩ := range.exists_isCompl
  have hrangeClosed : IsClosed (range : Set V) :=
    range.closed_of_finiteDimensional
  have htop : range.IsTopCompl complement :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional
      hcomplement hrangeClosed
  let rangeEquiv : (ℝ × ℝ) ≃L[ℝ] range :=
    (LinearEquiv.ofInjective plane.toLinearMap hplane).toContinuousLinearEquiv
  let productEquiv : (range × complement) ≃L[ℝ]
      ((ℝ × ℝ) × complement) :=
    rangeEquiv.symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ complement)
  let split : V ≃L[ℝ] ((ℝ × ℝ) × complement) :=
    (Submodule.prodEquivOfIsTopCompl range complement htop).symm.trans
      productEquiv
  refine ⟨⟨complement, split, ?_⟩⟩
  intro coefficients
  dsimp only [split, productEquiv]
  rw [ContinuousLinearEquiv.trans_apply]
  have hmem : plane coefficients ∈ range := ⟨coefficients, rfl⟩
  let value : range := ⟨plane coefficients, hmem⟩
  have hdecomp :
      (Submodule.prodEquivOfIsTopCompl range complement htop).symm
          (plane coefficients) =
        (value, 0) := by
    exact
      Submodule.prodEquivOfIsCompl_symm_apply_left
        range complement htop.isCompl value
  rw [hdecomp]
  apply Prod.ext
  · exact rangeEquiv.symm_apply_apply coefficients
  · rfl

noncomputable def InjectivePlaneSplit.chartMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V)
    (coordinate : (ℝ × ℝ) × split.complement) : V :=
  disk coordinate.1 + split.split.symm (0, coordinate.2)

noncomputable def InjectivePlaneSplit.chartDerivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane) :
    ((ℝ × ℝ) × split.complement) →L[ℝ] V :=
  plane.comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) split.complement) +
    split.split.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) split.complement).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) split.complement))

theorem InjectivePlaneSplit.chartDerivative_eq_symm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane) :
    split.chartDerivative =
      split.split.symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro coordinate
  apply split.split.injective
  change split.split
      (plane coordinate.1 + split.split.symm (0, coordinate.2)) =
    split.split (split.split.symm coordinate)
  rw [map_add, split.split_plane, split.split.apply_symm_apply,
    split.split.apply_symm_apply]
  apply Prod.ext <;> simp

theorem InjectivePlaneSplit.hasFDerivAt_chartMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V)
    (hdisk : HasFDerivAt disk plane (0, 0)) :
    HasFDerivAt (split.chartMap disk)
      split.split.symm.toContinuousLinearMap 0 := by
  let fstMap :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) split.complement
  let complementMap :
      ((ℝ × ℝ) × split.complement) →L[ℝ] V :=
    split.split.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) split.complement).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) split.complement))
  have hfirst :=
    hdisk.comp (0 : (ℝ × ℝ) × split.complement)
      fstMap.hasFDerivAt
  have hsecond :=
    complementMap.hasFDerivAt
      (x := (0 : (ℝ × ℝ) × split.complement))
  have hsum := hfirst.add hsecond
  have hsum' :=
    hsum.congr_fderiv split.chartDerivative_eq_symm
  have hfunction :
      (disk ∘ fstMap) + complementMap =
        split.chartMap disk := by
    funext coordinate
    rfl
  rw [hfunction] at hsum'
  exact hsum'

theorem InjectivePlaneSplit.chartMap_contDiffAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V)
    (hdisk : ContDiffAt ℝ 2 disk (0, 0)) :
    ContDiffAt ℝ 2 (split.chartMap disk) 0 := by
  let fstMap :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) split.complement
  let complementMap :
      ((ℝ × ℝ) × split.complement) →L[ℝ] V :=
    split.split.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) split.complement).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) split.complement))
  have hfst : ContDiffAt ℝ 2
      (fun coordinate :
        (ℝ × ℝ) × split.complement => coordinate.1) 0 :=
    fstMap.contDiff.contDiffAt
  have hfirst :=
    hdisk.comp (0 : (ℝ × ℝ) × split.complement) hfst
  have hsecond : ContDiffAt ℝ 2
      (fun coordinate :
        (ℝ × ℝ) × split.complement =>
          complementMap coordinate) 0 :=
    complementMap.contDiff.contDiffAt
  have hsum := hfirst.add hsecond
  have hfunction :
      (fun coordinate :
        (ℝ × ℝ) × split.complement =>
          (disk ∘ fun value :
            (ℝ × ℝ) × split.complement => value.1) coordinate +
            complementMap coordinate) =
        split.chartMap disk := by
    funext coordinate
    rfl
  rw [hfunction] at hsum
  exact hsum

theorem InjectivePlaneSplit.chartMap_localDiffeomorphAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V)
    (hdisk : ContDiffAt ℝ 2 disk (0, 0))
    (hplane : fderiv ℝ disk (0, 0) = plane) :
    IsLocalDiffeomorphAt
      𝓘(ℝ, (ℝ × ℝ) × split.complement)
      𝓘(ℝ, V) 2 (split.chartMap disk) 0 := by
  letI := FiniteDimensional.complete ℝ split.complement
  apply LongHomotopy.isLocalDiffeomorphAt_of_contDiffAt_equiv
    (split.chartMap_contDiffAt disk hdisk)
  apply split.hasFDerivAt_chartMap disk
  simpa [hplane] using
    (hdisk.differentiableAt (by norm_num)).hasFDerivAt

noncomputable def InjectivePlaneSplit.chartEnergy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V) (energy : V → ℝ) :
    ((ℝ × ℝ) × split.complement) → ℝ :=
  energy ∘ split.chartMap disk

structure StraightenedTwoPlaneEnergy
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (energy : ((ℝ × ℝ) × W) → ℝ) : Prop where
  contDiffAt_zero : ContDiffAt ℝ 2 energy 0
  fderiv_zero : fderiv ℝ energy 0 = 0
  strictNegativeRays :
    ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
      deriv
          (deriv
            (fun parameter =>
              energy
                ((parameter * coefficients.1,
                    parameter * coefficients.2), 0)))
          0 < 0

noncomputable def twoPlaneInclusion
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × W) :=
  ContinuousLinearMap.inl ℝ (ℝ × ℝ) W

noncomputable def twoPlaneDifferential
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (energy : ((ℝ × ℝ) × W) → ℝ)
    (coordinate : (ℝ × ℝ) × W) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ energy coordinate).comp (twoPlaneInclusion W)

theorem twoPlaneDifferential_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0) :
    ContDiffAt ℝ 1 (twoPlaneDifferential energy) 0 := by
  have hderivative :
      ContDiffAt ℝ 1 (fderiv ℝ energy) 0 :=
    henergy.fderiv_right (by norm_num)
  have hcomposition :=
    hderivative.clm_comp
      (contDiffAt_const :
        ContDiffAt ℝ 1
          (fun _ : (ℝ × ℝ) × W => twoPlaneInclusion W) 0)
  exact hcomposition

theorem twoPlaneDifferential_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (hstationary : fderiv ℝ energy 0 = 0) :
    twoPlaneDifferential energy 0 = 0 := by
  unfold twoPlaneDifferential
  rw [hstationary]
  exact ContinuousLinearMap.zero_comp (twoPlaneInclusion W)

theorem fderiv_twoPlaneDifferential
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {coordinate : (ℝ × ℝ) × W}
    (henergy : ContDiffAt ℝ 2 energy coordinate) :
    fderiv ℝ (twoPlaneDifferential energy) coordinate =
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ)
        ((ℝ × ℝ) × W) ℝ).flip (twoPlaneInclusion W) ∘L
          fderiv ℝ (fderiv ℝ energy) coordinate := by
  have hderivative :
      DifferentiableAt ℝ (fderiv ℝ energy) coordinate :=
    (henergy.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hinclusion : DifferentiableAt ℝ
      (fun _ : (ℝ × ℝ) × W => twoPlaneInclusion W) coordinate :=
    differentiableAt_const _
  unfold twoPlaneDifferential
  rw [fderiv_clm_comp hderivative hinclusion]
  simp

noncomputable def twoPlaneHessian
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (energy : ((ℝ × ℝ) × W) → ℝ)
    (coordinate : (ℝ × ℝ) × W) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (fderiv ℝ (twoPlaneDifferential energy) coordinate).comp
    (twoPlaneInclusion W)

theorem twoPlaneHessian_apply_self
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {coordinate : (ℝ × ℝ) × W}
    (henergy : ContDiffAt ℝ 2 energy coordinate)
    (coefficients : ℝ × ℝ) :
    (twoPlaneHessian energy coordinate coefficients) coefficients =
      (fderiv ℝ (fderiv ℝ energy) coordinate
        (twoPlaneInclusion W coefficients))
          (twoPlaneInclusion W coefficients) := by
  unfold twoPlaneHessian
  rw [fderiv_twoPlaneDifferential henergy]
  rfl

theorem raySecondDeriv_eq_twoPlaneHessian
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {coordinate : (ℝ × ℝ) × W}
    (coefficients : ℝ × ℝ) (parameter : ℝ)
    (henergy : ContDiffAt ℝ 2 energy
      (coordinate +
        twoPlaneInclusion W (parameter • coefficients))) :
    deriv
        (deriv
          (fun rayParameter : ℝ =>
            energy
              (coordinate +
                twoPlaneInclusion W
                  (rayParameter • coefficients))))
        parameter =
      (twoPlaneHessian energy
        (coordinate +
          twoPlaneInclusion W (parameter • coefficients))
        coefficients) coefficients := by
  let line : ℝ →L[ℝ] ((ℝ × ℝ) × W) :=
    (twoPlaneInclusion W).comp
      (ContinuousLinearMap.toSpanSingleton ℝ coefficients)
  let inner : ℝ → (ℝ × ℝ) × W :=
    fun parameter => coordinate + line parameter
  have hline : ContDiffAt ℝ 2 line parameter :=
    line.contDiff.contDiffAt
  have hinner : ContDiffAt ℝ 2 inner parameter :=
    contDiffAt_const.add hline
  have hinnerParameter :
      inner parameter =
        coordinate +
          twoPlaneInclusion W (parameter • coefficients) := by
    simp [inner, line]
  have hinnerFDeriv : HasFDerivAt inner line parameter := by
    simpa only [inner] using line.hasFDerivAt.const_add coordinate
  have hinnerDeriv :
      deriv inner parameter =
        twoPlaneInclusion W coefficients := by
    rw [← fderiv_apply_one_eq_deriv, hinnerFDeriv.fderiv]
    simp [line]
  have hinnerDerivFunction :
      deriv inner = fun _ => line 1 := by
    funext parameter
    rw [← fderiv_apply_one_eq_deriv]
    have hderivative : HasFDerivAt inner line parameter := by
      simpa only [inner] using line.hasFDerivAt.const_add coordinate
    rw [hderivative.fderiv]
  have hinnerSecond : iteratedDeriv 2 inner parameter = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero,
      hinnerDerivFunction, deriv_const]
  have houter : ContDiffAt ℝ 2 energy (inner parameter) := by
    rwa [hinnerParameter]
  have hformula := iteratedDeriv_vcomp_two houter hinner
  have hiterated :
      iteratedDeriv 2 (energy ∘ inner) parameter =
        (fderiv ℝ (fderiv ℝ energy)
          (coordinate +
            twoPlaneInclusion W (parameter • coefficients))
          (twoPlaneInclusion W coefficients))
            (twoPlaneInclusion W coefficients) := by
    rw [hformula, hinnerParameter, hinnerDeriv, hinnerSecond]
    simp only [map_zero, add_zero, iteratedFDeriv_two_apply]
  have hrayFunction :
      energy ∘ inner =
        fun parameter : ℝ =>
          energy
            (coordinate +
              twoPlaneInclusion W (parameter • coefficients)) := by
    funext parameter
    simp only [Function.comp_apply, inner, line,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
  rw [twoPlaneHessian_apply_self henergy]
  rw [← hiterated, hrayFunction]
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

theorem twoPlaneHessian_continuousAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0) :
    ContinuousAt (twoPlaneHessian energy) 0 := by
  have hderivative :
      ContinuousAt
        (fderiv ℝ (twoPlaneDifferential energy)) 0 :=
    (twoPlaneDifferential_contDiffAt (W := W) henergy)
      |>.continuousAt_fderiv (by norm_num)
  have hcomposition :
      Continuous
        (fun derivative :
            (((ℝ × ℝ) × W) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) =>
          derivative.comp (twoPlaneInclusion W)) := by
    fun_prop
  exact hcomposition.continuousAt.comp hderivative

noncomputable def twoPlaneSwap
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (W × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × W) :=
  (ContinuousLinearMap.snd ℝ W (ℝ × ℝ)).prod
    (ContinuousLinearMap.fst ℝ W (ℝ × ℝ))

noncomputable def twoPlaneCriticalEquation
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (energy : ((ℝ × ℝ) × W) → ℝ) :
    (W × (ℝ × ℝ)) → ((ℝ × ℝ) →L[ℝ] ℝ) :=
  fun coordinate =>
    twoPlaneDifferential energy (twoPlaneSwap W coordinate)

theorem twoPlaneCriticalEquation_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0) :
    ContDiffAt ℝ 1 (twoPlaneCriticalEquation energy) 0 := by
  have hdifferential :
      ContDiffAt ℝ 1 (twoPlaneDifferential energy)
        (0 : (ℝ × ℝ) × W) :=
    twoPlaneDifferential_contDiffAt (W := W) henergy
  have hswap :
      ContDiffAt ℝ 1
        (twoPlaneSwap W) 0 :=
    (twoPlaneSwap W).contDiff.contDiffAt
  change ContDiffAt ℝ 1
    (fun coordinate : W × (ℝ × ℝ) =>
      twoPlaneDifferential energy (twoPlaneSwap W coordinate)) 0
  have hcomposition :=
    ContDiffAt.comp
      (f := twoPlaneSwap W)
      (g := twoPlaneDifferential energy)
      0 hdifferential hswap
  simpa [Function.comp_def] using hcomposition

theorem twoPlaneCriticalEquation_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (hstationary : fderiv ℝ energy 0 = 0) :
    twoPlaneCriticalEquation energy 0 = 0 := by
  exact twoPlaneDifferential_zero (W := W) hstationary

theorem fderiv_twoPlaneCriticalEquation
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0) :
    fderiv ℝ (twoPlaneCriticalEquation energy) 0 =
      fderiv ℝ (twoPlaneDifferential energy) 0 ∘L
        twoPlaneSwap W := by
  have houter : DifferentiableAt ℝ (twoPlaneDifferential energy) 0 :=
    (twoPlaneDifferential_contDiffAt (W := W) henergy).differentiableAt
      (by norm_num)
  have hinner : HasFDerivAt (twoPlaneSwap W) (twoPlaneSwap W) 0 :=
    (twoPlaneSwap W).hasFDerivAt
  have hcomposition :=
    HasFDerivAt.comp
      (f := twoPlaneSwap W)
      (g := twoPlaneDifferential energy)
      0 houter.hasFDerivAt hinner
  have hfunction :
      twoPlaneCriticalEquation energy =
        twoPlaneDifferential energy ∘ twoPlaneSwap W := by
    rfl
  rw [hfunction]
  exact hcomposition.fderiv

noncomputable def twoPlaneCriticalVerticalDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (energy : ((ℝ × ℝ) × W) → ℝ) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (fderiv ℝ (twoPlaneCriticalEquation energy) 0).comp
    (ContinuousLinearMap.inr ℝ W (ℝ × ℝ))

theorem twoPlaneHessian_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0) :
    twoPlaneHessian energy 0 =
      twoPlaneCriticalVerticalDerivative energy := by
  unfold twoPlaneHessian twoPlaneCriticalVerticalDerivative
  rw [fderiv_twoPlaneCriticalEquation henergy]
  apply ContinuousLinearMap.ext
  intro coefficients
  rfl

theorem twoPlaneCriticalVerticalDerivative_apply_self
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (coefficients : ℝ × ℝ) :
    (twoPlaneCriticalVerticalDerivative energy coefficients)
        coefficients =
      (fderiv ℝ (fderiv ℝ energy) 0
        (twoPlaneInclusion W coefficients))
          (twoPlaneInclusion W coefficients) := by
  unfold twoPlaneCriticalVerticalDerivative
  rw [fderiv_twoPlaneCriticalEquation henergy,
    fderiv_twoPlaneDifferential henergy]
  rfl

theorem raySecondDeriv_eq_twoPlaneCriticalVerticalDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (coefficients : ℝ × ℝ) :
    deriv
        (deriv
          (fun parameter : ℝ =>
            energy
              ((parameter * coefficients.1,
                  parameter * coefficients.2), 0)))
        0 =
      (twoPlaneCriticalVerticalDerivative energy coefficients)
        coefficients := by
  let line : ℝ →L[ℝ] ((ℝ × ℝ) × W) :=
    (twoPlaneInclusion W).comp
      (ContinuousLinearMap.toSpanSingleton ℝ coefficients)
  have hline : ContDiffAt ℝ 2 line 0 :=
    line.contDiff.contDiffAt
  have hlineDeriv :
      deriv line 0 = twoPlaneInclusion W coefficients := by
    rw [← fderiv_apply_one_eq_deriv]
    rw [line.hasFDerivAt.fderiv]
    simp [line]
  have hlineZero : line 0 = 0 := line.map_zero
  have hlineDerivFunction : deriv line = fun _ => line 1 := by
    funext parameter
    rw [← fderiv_apply_one_eq_deriv, line.hasFDerivAt.fderiv]
  have hlineSecond : iteratedDeriv 2 line 0 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero,
      hlineDerivFunction, deriv_const]
  have houter : ContDiffAt ℝ 2 energy (line 0) := by
    rw [hlineZero]
    exact henergy
  have hformula := iteratedDeriv_vcomp_two houter hline
  have hiterated :
      iteratedDeriv 2 (energy ∘ line) 0 =
        (fderiv ℝ (fderiv ℝ energy) 0
          (twoPlaneInclusion W coefficients))
            (twoPlaneInclusion W coefficients) := by
    rw [hformula, hlineDeriv, hlineSecond]
    simp only [map_zero, add_zero, iteratedFDeriv_two_apply]
  have hrayFunction :
      energy ∘ line = fun parameter : ℝ =>
        energy
          ((parameter * coefficients.1,
              parameter * coefficients.2), 0) := by
    funext parameter
    simp only [Function.comp_apply, line, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, twoPlaneInclusion,
      ContinuousLinearMap.inl_apply]
    rfl
  rw [twoPlaneCriticalVerticalDerivative_apply_self henergy]
  rw [← hiterated, hrayFunction]
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

theorem StraightenedTwoPlaneEnergy.exists_centerHessianMargin
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
        (twoPlaneHessian energy 0 coefficients) coefficients ≤
          -margin := by
  let quadratic : ℝ × ℝ → ℝ :=
    fun coefficients =>
      -((twoPlaneHessian energy 0 coefficients) coefficients)
  have hcontinuous : Continuous quadratic := by
    dsimp only [quadratic]
    fun_prop
  have hsphereNonempty :
      (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := by
    refine ⟨(1, 0), ?_⟩
    simp [Prod.norm_def]
  obtain ⟨minimizer, hminimizer, hminimum⟩ :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMinOn
      hsphereNonempty hcontinuous.continuousOn
  have hminimizerNe : minimizer ≠ 0 := by
    intro hzero
    rw [hzero] at hminimizer
    norm_num [Metric.mem_sphere] at hminimizer
  have hstrict : 0 < quadratic minimizer := by
    dsimp only [quadratic]
    rw [twoPlaneHessian_zero data.contDiffAt_zero]
    rw [← raySecondDeriv_eq_twoPlaneCriticalVerticalDerivative
      data.contDiffAt_zero]
    linarith [data.strictNegativeRays minimizer hminimizerNe]
  refine ⟨quadratic minimizer, hstrict, ?_⟩
  intro coefficients hcoefficients
  have hbound := hminimum hcoefficients
  change quadratic minimizer ≤ quadratic coefficients at hbound
  dsimp only [quadratic] at hbound ⊢
  have hquadratic := neg_le_neg hbound
  simpa only [neg_neg] using hquadratic

theorem StraightenedTwoPlaneEnergy.eventually_hessian_lt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ᶠ coordinate in 𝓝 (0 : (ℝ × ℝ) × W),
        ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
          (twoPlaneHessian energy coordinate coefficients) coefficients <
            -(margin / 2) := by
  obtain ⟨margin, hmargin, hcenter⟩ :=
    data.exists_centerHessianMargin
  let strictSet : Set (((ℝ × ℝ) × W) × (ℝ × ℝ)) :=
    {pair |
      (twoPlaneHessian energy pair.1 pair.2) pair.2 <
        -(margin / 2)}
  have hsubset :
      ({0} : Set ((ℝ × ℝ) × W)) ×ˢ
          Metric.sphere (0 : ℝ × ℝ) 1 ⊆
        interior strictSet := by
    rintro ⟨coordinate, coefficients⟩ hpair
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hpair
    rcases hpair with ⟨rfl, hcoefficients⟩
    rw [mem_interior_iff_mem_nhds]
    have hfst : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) => pair.1)
        (0, coefficients) :=
      continuousAt_fst
    have hfirst : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
          twoPlaneHessian energy pair.1) (0, coefficients) := by
      have hcomposition :=
        ContinuousAt.comp
          (f := fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
            pair.1)
          (g := twoPlaneHessian energy)
          (x := (0, coefficients))
          (twoPlaneHessian_continuousAt data.contDiffAt_zero) hfst
      change ContinuousAt
        (twoPlaneHessian energy ∘
          fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) => pair.1)
        (0, coefficients)
      exact hcomposition
    have hsecond : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
          twoPlaneHessian energy pair.1 pair.2)
        (0, coefficients) :=
      hfirst.clm_apply continuousAt_snd
    have hscalar : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
          (twoPlaneHessian energy pair.1 pair.2) pair.2)
        (0, coefficients) :=
      hsecond.clm_apply continuousAt_snd
    apply hscalar.eventually_lt continuousAt_const
    have hbound := hcenter coefficients hcoefficients
    nlinarith
  obtain ⟨coordinateSet, coefficientSet, hcoordinateOpen,
      hcoefficientOpen, hzeroCoordinate, hsphereCoefficient, hproduct⟩ :=
    generalized_tube_lemma
      (isCompact_singleton :
        IsCompact ({0} : Set ((ℝ × ℝ) × W)))
      (isCompact_sphere (0 : ℝ × ℝ) 1)
      isOpen_interior hsubset
  refine ⟨margin, hmargin, ?_⟩
  have hcoordinateNhds :
      coordinateSet ∈ 𝓝 (0 : (ℝ × ℝ) × W) :=
    hcoordinateOpen.mem_nhds
      (hzeroCoordinate (Set.mem_singleton 0))
  filter_upwards [hcoordinateNhds] with coordinate hcoordinate
  intro coefficients hcoefficients
  have hpair : (coordinate, coefficients) ∈ interior strictSet :=
    hproduct ⟨hcoordinate, hsphereCoefficient hcoefficients⟩
  have hstrict : (coordinate, coefficients) ∈ strictSet :=
    interior_subset hpair
  exact hstrict

theorem StraightenedTwoPlaneEnergy.eventually_hessian_abs_lt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ bound : ℝ, 0 < bound ∧
      ∀ᶠ coordinate in 𝓝 (0 : (ℝ × ℝ) × W),
        ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
          |(twoPlaneHessian energy coordinate coefficients) coefficients| <
            bound := by
  let absolute : ℝ × ℝ → ℝ :=
    fun coefficients =>
      |(twoPlaneHessian energy 0 coefficients) coefficients|
  have habsolute : Continuous absolute := by
    dsimp only [absolute]
    fun_prop
  have hsphereNonempty :
      (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := by
    refine ⟨(1, 0), ?_⟩
    simp [Prod.norm_def]
  obtain ⟨maximizer, hmaximizer, hmaximum⟩ :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMaxOn
      hsphereNonempty habsolute.continuousOn
  let bound := absolute maximizer + 1
  have hbound : 0 < bound := by
    dsimp only [bound]
    linarith [
      abs_nonneg ((twoPlaneHessian energy 0 maximizer) maximizer)]
  let strictSet : Set (((ℝ × ℝ) × W) × (ℝ × ℝ)) :=
    {pair |
      |(twoPlaneHessian energy pair.1 pair.2) pair.2| < bound}
  have hsubset :
      ({0} : Set ((ℝ × ℝ) × W)) ×ˢ
          Metric.sphere (0 : ℝ × ℝ) 1 ⊆
        interior strictSet := by
    rintro ⟨coordinate, coefficients⟩ hpair
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hpair
    rcases hpair with ⟨rfl, hcoefficients⟩
    rw [mem_interior_iff_mem_nhds]
    have hfst : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) => pair.1)
        (0, coefficients) :=
      continuousAt_fst
    have hfirst : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
          twoPlaneHessian energy pair.1) (0, coefficients) := by
      have hcomposition :=
        ContinuousAt.comp
          (f := fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
            pair.1)
          (g := twoPlaneHessian energy)
          (x := (0, coefficients))
          (twoPlaneHessian_continuousAt data.contDiffAt_zero) hfst
      change ContinuousAt
        (twoPlaneHessian energy ∘
          fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) => pair.1)
        (0, coefficients)
      exact hcomposition
    have hsecond : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
          twoPlaneHessian energy pair.1 pair.2)
        (0, coefficients) :=
      hfirst.clm_apply continuousAt_snd
    have hscalar : ContinuousAt
        (fun pair : (((ℝ × ℝ) × W) × (ℝ × ℝ)) =>
          (twoPlaneHessian energy pair.1 pair.2) pair.2)
        (0, coefficients) :=
      hsecond.clm_apply continuousAt_snd
    apply hscalar.abs.eventually_lt continuousAt_const
    have hmax := hmaximum hcoefficients
    change absolute coefficients ≤ absolute maximizer at hmax
    dsimp only [bound]
    linarith
  obtain ⟨coordinateSet, coefficientSet, hcoordinateOpen,
      hcoefficientOpen, hzeroCoordinate, hsphereCoefficient, hproduct⟩ :=
    generalized_tube_lemma
      (isCompact_singleton :
        IsCompact ({0} : Set ((ℝ × ℝ) × W)))
      (isCompact_sphere (0 : ℝ × ℝ) 1)
      isOpen_interior hsubset
  refine ⟨bound, hbound, ?_⟩
  have hcoordinateNhds :
      coordinateSet ∈ 𝓝 (0 : (ℝ × ℝ) × W) :=
    hcoordinateOpen.mem_nhds
      (hzeroCoordinate (Set.mem_singleton 0))
  filter_upwards [hcoordinateNhds] with coordinate hcoordinate
  intro coefficients hcoefficients
  have hpair : (coordinate, coefficients) ∈ interior strictSet :=
    hproduct ⟨hcoordinate, hsphereCoefficient hcoefficients⟩
  have hstrict : (coordinate, coefficients) ∈ strictSet :=
    interior_subset hpair
  exact hstrict

theorem twoPlaneCriticalVerticalDerivative_injective
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    Function.Injective (twoPlaneCriticalVerticalDerivative energy) := by
  intro first second hequal
  apply sub_eq_zero.mp
  let coefficients : ℝ × ℝ := first - second
  by_contra hcoefficients
  have hmapZero :
      twoPlaneCriticalVerticalDerivative energy coefficients = 0 := by
    dsimp only [coefficients]
    rw [map_sub, hequal, sub_self]
  have hquadraticZero :
      (twoPlaneCriticalVerticalDerivative energy coefficients)
          coefficients = 0 := by
    rw [hmapZero]
    rfl
  have hstrict := hnegative coefficients hcoefficients
  rw [raySecondDeriv_eq_twoPlaneCriticalVerticalDerivative henergy,
    hquadraticZero] at hstrict
  exact (lt_self_iff_false 0).mp hstrict

theorem twoPlaneCriticalVerticalDerivative_isInvertible
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    (twoPlaneCriticalVerticalDerivative energy).IsInvertible := by
  have hinjective :=
    twoPlaneCriticalVerticalDerivative_injective henergy hnegative
  have hfinrank :
      Module.finrank ℝ (ℝ × ℝ) =
        Module.finrank ℝ ((ℝ × ℝ) →L[ℝ] ℝ) := by
    calc
      Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      _ = Module.finrank ℝ ((ℝ × ℝ) →L[ℝ] ℝ) := by
        symm
        calc
          Module.finrank ℝ ((ℝ × ℝ) →L[ℝ] ℝ) =
              Module.finrank ℝ ((ℝ × ℝ) →ₗ[ℝ] ℝ) := by
                exact
                  (LinearMap.toContinuousLinearMap :
                    ((ℝ × ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
                      ((ℝ × ℝ) →L[ℝ] ℝ)).finrank_eq.symm
          _ = Module.finrank ℝ (ℝ × ℝ) :=
            Subspace.dual_finrank_eq
          _ = 2 := by simp
  let linearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (twoPlaneCriticalVerticalDerivative energy).toLinearMap
      |>.linearEquivOfInjective hinjective hfinrank
  let continuousEquiv : (ℝ × ℝ) ≃L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    linearEquiv.toContinuousLinearEquiv
  refine ⟨continuousEquiv, ?_⟩
  dsimp [continuousEquiv, linearEquiv]
  rfl

noncomputable def twoPlaneCriticalCenter
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    W → ℝ × ℝ :=
  let hcritical :=
    twoPlaneCriticalEquation_contDiffAt (W := W) henergy
  hcritical.implicitFunction (by norm_num)
    (twoPlaneCriticalVerticalDerivative_isInvertible henergy hnegative)

theorem twoPlaneCriticalCenter_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    twoPlaneCriticalCenter henergy hnegative 0 = 0 := by
  exact
    (twoPlaneCriticalEquation_contDiffAt (W := W) henergy)
      |>.implicitFunction_apply_self (by norm_num)
        (twoPlaneCriticalVerticalDerivative_isInvertible henergy hnegative)

theorem twoPlaneCriticalCenter_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ContDiffAt ℝ 1 (twoPlaneCriticalCenter henergy hnegative) 0 := by
  exact
    (twoPlaneCriticalEquation_contDiffAt (W := W) henergy)
      |>.contDiffAt_implicitFunction (by norm_num)
        (twoPlaneCriticalVerticalDerivative_isInvertible henergy hnegative)

theorem twoPlaneCriticalCenter_eventually_critical
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hstationary : fderiv ℝ energy 0 = 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ∀ᶠ complement in 𝓝 (0 : W),
      twoPlaneCriticalEquation energy
          (complement, twoPlaneCriticalCenter henergy hnegative complement) =
        0 := by
  have hcritical :=
    (twoPlaneCriticalEquation_contDiffAt (W := W) henergy)
      |>.eventually_apply_implicitFunction (by norm_num)
        (twoPlaneCriticalVerticalDerivative_isInvertible henergy hnegative)
  have hzero :
      twoPlaneCriticalEquation energy (0 : W × (ℝ × ℝ)) = 0 :=
    twoPlaneCriticalEquation_zero (W := W) hstationary
  filter_upwards [hcritical] with complement hcomplement
  simpa only [twoPlaneCriticalCenter] using hcomplement.trans hzero

noncomputable def twoPlaneCenteredMap
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ((ℝ × ℝ) × W) → ((ℝ × ℝ) × W) :=
  fun coordinate =>
    (coordinate.1 +
      twoPlaneCriticalCenter henergy hnegative coordinate.2,
      coordinate.2)

noncomputable def twoPlaneShear
    {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (derivative : W →L[ℝ] P) :
    (P × W) ≃L[ℝ] (P × W) := by
  let fst := ContinuousLinearMap.fst ℝ P W
  let snd := ContinuousLinearMap.snd ℝ P W
  let forward : (P × W) →L[ℝ] (P × W) :=
    (fst + derivative.comp snd).prod snd
  let inverse : (P × W) →L[ℝ] (P × W) :=
    (fst - derivative.comp snd).prod snd
  exact ContinuousLinearEquiv.equivOfInverse forward inverse
    (by intro coordinate; ext <;> simp [forward, inverse, fst, snd])
    (by intro coordinate; ext <;> simp [forward, inverse, fst, snd])

theorem twoPlaneShear_apply
    {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (derivative : W →L[ℝ] P) (coordinate : P × W) :
    twoPlaneShear derivative coordinate =
      (coordinate.1 + derivative coordinate.2, coordinate.2) := by
  rfl

noncomputable def twoPlaneCenteredEnergy
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ((ℝ × ℝ) × W) → ℝ :=
  energy ∘ twoPlaneCenteredMap henergy hnegative

theorem twoPlaneCenteredEnergy_raySecondDeriv
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0)
    (complement : W) (coefficients : ℝ × ℝ) (parameter : ℝ)
    (henergyAt : ContDiffAt ℝ 2 energy
      (twoPlaneCenteredMap henergy hnegative
        (parameter • coefficients, complement))) :
    deriv
        (deriv
          (fun rayParameter : ℝ =>
            twoPlaneCenteredEnergy henergy hnegative
              (rayParameter • coefficients, complement)))
        parameter =
      (twoPlaneHessian energy
        (twoPlaneCenteredMap henergy hnegative
          (parameter • coefficients, complement))
        coefficients) coefficients := by
  let base : (ℝ × ℝ) × W :=
    (twoPlaneCriticalCenter henergy hnegative complement, complement)
  have hcoordinate (rayParameter : ℝ) :
      base + twoPlaneInclusion W (rayParameter • coefficients) =
        twoPlaneCenteredMap henergy hnegative
          (rayParameter • coefficients, complement) := by
    apply Prod.ext
    · change
        twoPlaneCriticalCenter henergy hnegative complement +
            rayParameter • coefficients =
          rayParameter • coefficients +
            twoPlaneCriticalCenter henergy hnegative complement
      exact add_comm _ _
    · change complement + 0 = complement
      exact add_zero _
  have henergyBase : ContDiffAt ℝ 2 energy
      (base + twoPlaneInclusion W (parameter • coefficients)) := by
    rw [hcoordinate]
    exact henergyAt
  have hray :=
    raySecondDeriv_eq_twoPlaneHessian
      (coordinate := base) coefficients parameter henergyBase
  have hfunction :
      (fun rayParameter : ℝ =>
        energy
          (base +
            twoPlaneInclusion W (rayParameter • coefficients))) =
        fun rayParameter : ℝ =>
          twoPlaneCenteredEnergy henergy hnegative
            (rayParameter • coefficients, complement) := by
    funext rayParameter
    rw [hcoordinate]
    rfl
  rw [hcoordinate] at hray
  rwa [hfunction] at hray

noncomputable def twoPlaneUncenteredMap
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ((ℝ × ℝ) × W) → ((ℝ × ℝ) × W) :=
  fun coordinate =>
    (coordinate.1 -
      twoPlaneCriticalCenter henergy hnegative coordinate.2,
      coordinate.2)

theorem twoPlaneUncenteredMap_leftInverse
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    Function.LeftInverse
      (twoPlaneUncenteredMap henergy hnegative)
      (twoPlaneCenteredMap henergy hnegative) := by
  intro coordinate
  apply Prod.ext
  · change
      coordinate.1 +
          twoPlaneCriticalCenter henergy hnegative coordinate.2 -
        twoPlaneCriticalCenter henergy hnegative coordinate.2 =
        coordinate.1
    abel
  · rfl

theorem twoPlaneUncenteredMap_rightInverse
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    Function.RightInverse
      (twoPlaneUncenteredMap henergy hnegative)
      (twoPlaneCenteredMap henergy hnegative) := by
  intro coordinate
  apply Prod.ext
  · change
      coordinate.1 -
          twoPlaneCriticalCenter henergy hnegative coordinate.2 +
        twoPlaneCriticalCenter henergy hnegative coordinate.2 =
        coordinate.1
    abel
  · rfl

theorem twoPlaneCenteredMap_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    twoPlaneCenteredMap henergy hnegative 0 = 0 := by
  simp only [twoPlaneCenteredMap, Prod.fst_zero, Prod.snd_zero,
    twoPlaneCriticalCenter_zero henergy hnegative, add_zero]
  rfl

theorem twoPlaneCenteredMap_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ContDiffAt ℝ 1 (twoPlaneCenteredMap henergy hnegative) 0 := by
  have hcritical :=
    (twoPlaneCriticalCenter_contDiffAt henergy hnegative).comp 0
      (contDiffAt_snd : ContDiffAt ℝ 1
        (fun coordinate : (ℝ × ℝ) × W => coordinate.2) 0)
  have hplane :
      ContDiffAt ℝ 1
        (fun coordinate : (ℝ × ℝ) × W =>
          coordinate.1 +
            twoPlaneCriticalCenter henergy hnegative coordinate.2) 0 :=
    contDiffAt_fst.add hcritical
  exact hplane.prodMk contDiffAt_snd

theorem StraightenedTwoPlaneEnergy.eventually_centered_hessian_bounds
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin bound : ℝ, 0 < margin ∧ 0 < bound ∧
      ∀ᶠ coordinate in 𝓝 (0 : (ℝ × ℝ) × W),
        ContDiffAt ℝ 2 energy
            (twoPlaneCenteredMap data.contDiffAt_zero
              data.strictNegativeRays coordinate) ∧
          ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
            (twoPlaneHessian energy
                (twoPlaneCenteredMap data.contDiffAt_zero
                  data.strictNegativeRays coordinate)
                coefficients)
              coefficients < -(margin / 2) ∧
            |(twoPlaneHessian energy
                (twoPlaneCenteredMap data.contDiffAt_zero
                  data.strictNegativeRays coordinate)
                coefficients)
              coefficients| < bound := by
  obtain ⟨margin, hmargin, hnegative⟩ :=
    data.eventually_hessian_lt
  obtain ⟨bound, hbound, habsolute⟩ :=
    data.eventually_hessian_abs_lt
  have hregular :
      ∀ᶠ coordinate in 𝓝 (0 : (ℝ × ℝ) × W),
        ContDiffAt ℝ 2 energy coordinate :=
    data.contDiffAt_zero.eventually (by norm_num)
  have hcentered : ContinuousAt
      (twoPlaneCenteredMap data.contDiffAt_zero
        data.strictNegativeRays) 0 :=
    (twoPlaneCenteredMap_contDiffAt data.contDiffAt_zero
      data.strictNegativeRays).continuousAt
  have hcenteredZero :
      twoPlaneCenteredMap data.contDiffAt_zero
        data.strictNegativeRays 0 = 0 :=
    twoPlaneCenteredMap_zero data.contDiffAt_zero
      data.strictNegativeRays
  have htendsto :
      Tendsto
        (twoPlaneCenteredMap data.contDiffAt_zero
          data.strictNegativeRays)
        (𝓝 0) (𝓝 0) := by
    change Tendsto
      (twoPlaneCenteredMap data.contDiffAt_zero
        data.strictNegativeRays)
      (𝓝 0)
      (𝓝 (twoPlaneCenteredMap data.contDiffAt_zero
        data.strictNegativeRays 0)) at hcentered
    rw [hcenteredZero] at hcentered
    exact hcentered
  have hregularCentered := htendsto hregular
  have hnegativeCentered := htendsto hnegative
  have habsoluteCentered := htendsto habsolute
  refine ⟨margin, bound, hmargin, hbound, ?_⟩
  filter_upwards [hregularCentered, hnegativeCentered,
    habsoluteCentered] with coordinate hcoordinate hcoordinateNegative
      hcoordinateAbsolute
  refine ⟨hcoordinate, ?_⟩
  intro coefficients hcoefficients
  exact ⟨hcoordinateNegative coefficients hcoefficients,
    hcoordinateAbsolute coefficients hcoefficients⟩

theorem StraightenedTwoPlaneEnergy.exists_centered_hessian_radius
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin bound radius : ℝ,
      0 < margin ∧ 0 < bound ∧ 0 < radius ∧
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
          ∀ parameter ∈ Set.Icc (-radius) radius,
            ContDiffAt ℝ 2 energy
                (twoPlaneCenteredMap data.contDiffAt_zero
                  data.strictNegativeRays
                  (parameter • coefficients, complement)) ∧
              (twoPlaneHessian energy
                  (twoPlaneCenteredMap data.contDiffAt_zero
                    data.strictNegativeRays
                    (parameter • coefficients, complement))
                  coefficients)
                coefficients < -(margin / 2) ∧
              |(twoPlaneHessian energy
                  (twoPlaneCenteredMap data.contDiffAt_zero
                    data.strictNegativeRays
                    (parameter • coefficients, complement))
                  coefficients)
                coefficients| < bound := by
  obtain ⟨margin, bound, hmargin, hbound, hneighborhood⟩ :=
    data.eventually_centered_hessian_bounds
  rw [Metric.eventually_nhds_iff] at hneighborhood
  obtain ⟨delta, hdelta, hcontrol⟩ := hneighborhood
  let radius := delta / 2
  have hradius : 0 < radius := by
    dsimp only [radius]
    positivity
  refine ⟨margin, bound, radius, hmargin, hbound, hradius, ?_⟩
  intro complement hcomplement coefficients hcoefficients
    parameter hparameter
  have hcoeffNorm : ‖coefficients‖ = 1 := by
    simpa [Metric.mem_sphere] using hcoefficients
  have hparameterAbs : |parameter| ≤ radius := by
    rw [abs_le]
    exact hparameter
  have hdistance :
      dist (parameter • coefficients, complement) 0 < delta := by
    rw [dist_zero_right, Prod.norm_def, norm_smul, hcoeffNorm,
      mul_one, Real.norm_eq_abs]
    have hradiusDelta : radius < delta := by
      dsimp only [radius]
      linarith
    exact
      (max_le hparameterAbs hcomplement).trans_lt hradiusDelta
  have hpoint := hcontrol hdistance
  exact ⟨hpoint.1, hpoint.2 coefficients hcoefficients⟩

theorem StraightenedTwoPlaneEnergy.exists_centered_ray_bounds
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin bound radius : ℝ,
      0 < margin ∧ 0 < bound ∧ 0 < radius ∧
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
          ∀ parameter ∈ Set.Icc (-radius) radius,
            ContDiffAt ℝ 2 energy
                (twoPlaneCenteredMap data.contDiffAt_zero
                  data.strictNegativeRays
                  (parameter • coefficients, complement)) ∧
              deriv
                  (deriv
                    (fun rayParameter : ℝ =>
                      twoPlaneCenteredEnergy data.contDiffAt_zero
                        data.strictNegativeRays
                        (rayParameter • coefficients, complement)))
                  parameter < -(margin / 2) ∧
              |deriv
                (deriv
                  (fun rayParameter : ℝ =>
                    twoPlaneCenteredEnergy data.contDiffAt_zero
                      data.strictNegativeRays
                      (rayParameter • coefficients, complement)))
                parameter| < bound := by
  obtain ⟨margin, bound, radius, hmargin, hbound, hradius,
      hcontrol⟩ :=
    data.exists_centered_hessian_radius
  refine ⟨margin, bound, radius, hmargin, hbound, hradius, ?_⟩
  intro complement hcomplement coefficients hcoefficients
    parameter hparameter
  obtain ⟨hregular, hnegative, habsolute⟩ :=
    hcontrol complement hcomplement coefficients hcoefficients
      parameter hparameter
  have hsecond :=
    twoPlaneCenteredEnergy_raySecondDeriv
      data.contDiffAt_zero data.strictNegativeRays
      complement coefficients parameter hregular
  rw [hsecond]
  exact ⟨hregular, hnegative, habsolute⟩

theorem twoPlaneUncenteredMap_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ContDiffAt ℝ 1 (twoPlaneUncenteredMap henergy hnegative) 0 := by
  have hcritical :=
    (twoPlaneCriticalCenter_contDiffAt henergy hnegative).comp 0
      (contDiffAt_snd : ContDiffAt ℝ 1
        (fun coordinate : (ℝ × ℝ) × W => coordinate.2) 0)
  have hplane :
      ContDiffAt ℝ 1
        (fun coordinate : (ℝ × ℝ) × W =>
          coordinate.1 -
            twoPlaneCriticalCenter henergy hnegative coordinate.2) 0 :=
    contDiffAt_fst.sub hcritical
  exact hplane.prodMk contDiffAt_snd

theorem twoPlaneCenteredMap_hasFDerivAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    HasFDerivAt
      (twoPlaneCenteredMap henergy hnegative)
      (twoPlaneShear
        (fderiv ℝ (twoPlaneCriticalCenter henergy hnegative) 0) :
          ((ℝ × ℝ) × W) →L[ℝ] ((ℝ × ℝ) × W))
      0 := by
  let fst := ContinuousLinearMap.fst ℝ (ℝ × ℝ) W
  let snd := ContinuousLinearMap.snd ℝ (ℝ × ℝ) W
  let criticalDerivative :=
    fderiv ℝ (twoPlaneCriticalCenter henergy hnegative) 0
  have hcritical :
      HasFDerivAt
        (twoPlaneCriticalCenter henergy hnegative)
        criticalDerivative 0 :=
    (twoPlaneCriticalCenter_contDiffAt henergy hnegative)
      |>.differentiableAt (by norm_num) |>.hasFDerivAt
  have hcriticalComp :=
    hcritical.comp (0 : (ℝ × ℝ) × W) snd.hasFDerivAt
  have hfirst := fst.hasFDerivAt.add hcriticalComp
  have hresult := hfirst.prodMk snd.hasFDerivAt
  have hfunction :
      (fun coordinate : (ℝ × ℝ) × W =>
        (((fst : (ℝ × ℝ) × W → ℝ × ℝ) +
            twoPlaneCriticalCenter henergy hnegative ∘
              (snd : (ℝ × ℝ) × W → W)) coordinate,
          snd coordinate)) =
        twoPlaneCenteredMap henergy hnegative := by
    rfl
  rw [hfunction] at hresult
  have hderivative :
      ((fst + criticalDerivative.comp snd).prod snd) =
        (twoPlaneShear criticalDerivative :
          ((ℝ × ℝ) × W) →L[ℝ] ((ℝ × ℝ) × W)) := by
    ext coordinate <;>
      simp [criticalDerivative, fst, snd, twoPlaneShear_apply]
  exact hresult.congr_fderiv hderivative

theorem twoPlaneCenteredEnergy_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ContDiffAt ℝ 1 (twoPlaneCenteredEnergy henergy hnegative) 0 := by
  have houter : ContDiffAt ℝ 1 energy
      (twoPlaneCenteredMap henergy hnegative 0) := by
    rw [twoPlaneCenteredMap_zero henergy hnegative]
    exact henergy.of_le (by norm_num)
  exact houter.comp 0
    (twoPlaneCenteredMap_contDiffAt henergy hnegative)

theorem twoPlaneCenteredMap_eventually_planeCritical
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hstationary : fderiv ℝ energy 0 = 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ∀ᶠ complement in 𝓝 (0 : W),
      twoPlaneDifferential energy
          (twoPlaneCenteredMap henergy hnegative (0, complement)) =
        0 := by
  filter_upwards [
    twoPlaneCriticalCenter_eventually_critical
      henergy hstationary hnegative] with complement hcritical
  have hcentered :
      twoPlaneCenteredMap henergy hnegative (0, complement) =
        (twoPlaneCriticalCenter henergy hnegative complement, complement) := by
    change
      ((0 : ℝ × ℝ) +
          twoPlaneCriticalCenter henergy hnegative complement,
        complement) =
        (twoPlaneCriticalCenter henergy hnegative complement, complement)
    rw [zero_add]
  rw [hcentered]
  change twoPlaneDifferential energy
    (twoPlaneCriticalCenter henergy hnegative complement, complement) = 0
    at hcritical
  exact hcritical

theorem twoPlaneCenteredEnergy_rayFirstDeriv_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0)
    (complement : W) (coefficients : ℝ × ℝ)
    (hregular : ContDiffAt ℝ 2 energy
      (twoPlaneCenteredMap henergy hnegative (0, complement)))
    (hcritical : twoPlaneDifferential energy
      (twoPlaneCenteredMap henergy hnegative (0, complement)) = 0) :
    deriv
        (fun parameter : ℝ =>
          twoPlaneCenteredEnergy henergy hnegative
            (parameter • coefficients, complement))
        0 = 0 := by
  let center : (ℝ × ℝ) × W :=
    twoPlaneCenteredMap henergy hnegative (0, complement)
  let direction : (ℝ × ℝ) × W := (coefficients, 0)
  let ray : ℝ → (ℝ × ℝ) × W :=
    fun parameter => center + parameter • direction
  have hrayCentered (parameter : ℝ) :
      ray parameter =
        twoPlaneCenteredMap henergy hnegative
          (parameter • coefficients, complement) := by
    apply Prod.ext
    · change
        (0 : ℝ × ℝ) +
              twoPlaneCriticalCenter henergy hnegative complement +
            parameter • coefficients =
          parameter • coefficients +
            twoPlaneCriticalCenter henergy hnegative complement
      rw [zero_add, add_comm]
    · simp [ray, center, direction, twoPlaneCenteredMap]
  have hrayDeriv : HasFDerivAt ray
      ((1 : ℝ →L[ℝ] ℝ).smulRight direction) 0 := by
    exact (hasFDerivAt_id (x := (0 : ℝ))).smul_const direction
      |>.const_add center
  have houter : HasFDerivAt energy (fderiv ℝ energy center) center := by
    exact (hregular.differentiableAt (by norm_num)).hasFDerivAt
  have hrayZero : ray 0 = center := by
    simp [ray]
  have houterRay :
      HasFDerivAt energy (fderiv ℝ energy center) (ray 0) := by
    rw [hrayZero]
    exact houter
  have hcomp := houterRay.comp 0 hrayDeriv
  have hfunction :
      energy ∘ ray =
        fun parameter : ℝ =>
          twoPlaneCenteredEnergy henergy hnegative
            (parameter • coefficients, complement) := by
    funext parameter
    change energy (ray parameter) = _
    rw [hrayCentered]
    rfl
  rw [hfunction] at hcomp
  have hvalue : fderiv ℝ energy center direction = 0 := by
    have hcoefficient :=
      congrArg (fun linear => linear coefficients) hcritical
    change fderiv ℝ energy center (coefficients, 0) = 0 at hcoefficient
    exact hcoefficient
  have hderiv := hcomp.hasDerivAt
  rw [hderiv.deriv]
  simpa [direction] using hvalue

theorem twoPlaneCenteredEnergy_rayContDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0)
    (complement : W) (coefficients : ℝ × ℝ) (parameter : ℝ)
    (hregular : ContDiffAt ℝ 2 energy
      (twoPlaneCenteredMap henergy hnegative
        (parameter • coefficients, complement))) :
    ContDiffAt ℝ 2
      (fun rayParameter : ℝ =>
        twoPlaneCenteredEnergy henergy hnegative
          (rayParameter • coefficients, complement))
      parameter := by
  let center : (ℝ × ℝ) × W :=
    twoPlaneCenteredMap henergy hnegative (0, complement)
  let direction : (ℝ × ℝ) × W := (coefficients, 0)
  let ray : ℝ → (ℝ × ℝ) × W :=
    fun rayParameter => center + rayParameter • direction
  have hrayCentered (rayParameter : ℝ) :
      ray rayParameter =
        twoPlaneCenteredMap henergy hnegative
          (rayParameter • coefficients, complement) := by
    apply Prod.ext
    · change
        (0 : ℝ × ℝ) +
              twoPlaneCriticalCenter henergy hnegative complement +
            rayParameter • coefficients =
          rayParameter • coefficients +
            twoPlaneCriticalCenter henergy hnegative complement
      rw [zero_add, add_comm]
    · simp [ray, center, direction, twoPlaneCenteredMap]
  have hray : ContDiffAt ℝ 2 ray parameter := by
    have hline :
        ContDiffAt ℝ 2
          (fun rayParameter : ℝ => rayParameter • direction) parameter :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight direction).contDiff.contDiffAt
    exact contDiffAt_const.add hline
  have houter : ContDiffAt ℝ 2 energy (ray parameter) := by
    rw [hrayCentered]
    exact hregular
  have hcomposition := houter.comp parameter hray
  have hfunction :
      energy ∘ ray =
        fun rayParameter : ℝ =>
          twoPlaneCenteredEnergy henergy hnegative
            (rayParameter • coefficients, complement) := by
    funext rayParameter
    change energy (ray rayParameter) = _
    rw [hrayCentered]
    rfl
  rw [hfunction] at hcomposition
  exact hcomposition

theorem StraightenedTwoPlaneEnergy.exists_centered_radial_control
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin bound radius : ℝ,
      0 < margin ∧ 0 < bound ∧ 0 < radius ∧
      ∀ complement, ‖complement‖ ≤ radius →
        twoPlaneDifferential energy
            (twoPlaneCenteredMap data.contDiffAt_zero
              data.strictNegativeRays (0, complement)) =
          0 ∧
        ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
          deriv
              (fun parameter : ℝ =>
                twoPlaneCenteredEnergy data.contDiffAt_zero
                  data.strictNegativeRays
                  (parameter • coefficients, complement))
              0 =
            0 ∧
          ∀ parameter ∈ Set.Icc (-radius) radius,
            ContDiffAt ℝ 2
                (fun rayParameter : ℝ =>
                  twoPlaneCenteredEnergy data.contDiffAt_zero
                    data.strictNegativeRays
                    (rayParameter • coefficients, complement))
                parameter ∧
              deriv
                  (deriv
                    (fun rayParameter : ℝ =>
                      twoPlaneCenteredEnergy data.contDiffAt_zero
                        data.strictNegativeRays
                        (rayParameter • coefficients, complement)))
                  parameter < -(margin / 2) ∧
              |deriv
                (deriv
                  (fun rayParameter : ℝ =>
                    twoPlaneCenteredEnergy data.contDiffAt_zero
                      data.strictNegativeRays
                      (rayParameter • coefficients, complement)))
                parameter| < bound := by
  obtain ⟨margin, bound, rawRadius, hmargin, hbound, hrawRadius,
      hrawControl⟩ :=
    data.exists_centered_ray_bounds
  have hcriticalEventually :=
    twoPlaneCenteredMap_eventually_planeCritical
      data.contDiffAt_zero data.fderiv_zero data.strictNegativeRays
  rw [Metric.eventually_nhds_iff] at hcriticalEventually
  obtain ⟨delta, hdelta, hcritical⟩ := hcriticalEventually
  let radius := min rawRadius (delta / 2)
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min hrawRadius (by positivity)
  refine ⟨margin, bound, radius, hmargin, hbound, hradius, ?_⟩
  intro complement hcomplement
  have hcomplementRaw : ‖complement‖ ≤ rawRadius :=
    hcomplement.trans (min_le_left _ _)
  have hcomplementDelta : dist complement 0 < delta := by
    rw [dist_zero_right]
    have hradiusDelta : radius < delta := by
      dsimp only [radius]
      exact (min_le_right _ _).trans_lt (by linarith)
    exact hcomplement.trans_lt hradiusDelta
  have hcriticalComplement := hcritical hcomplementDelta
  refine ⟨hcriticalComplement, ?_⟩
  intro coefficients hcoefficients
  have hzeroRaw :
      (0 : ℝ) ∈ Set.Icc (-rawRadius) rawRadius :=
    ⟨by linarith, hrawRadius.le⟩
  obtain ⟨hregularZero, -, -⟩ :=
    hrawControl complement hcomplementRaw coefficients hcoefficients
      0 hzeroRaw
  have hregularCenter :
      ContDiffAt ℝ 2 energy
        (twoPlaneCenteredMap data.contDiffAt_zero
          data.strictNegativeRays (0, complement)) := by
    simpa using hregularZero
  have hfirstZero :=
    twoPlaneCenteredEnergy_rayFirstDeriv_zero
      data.contDiffAt_zero data.strictNegativeRays
      complement coefficients hregularCenter hcriticalComplement
  refine ⟨hfirstZero, ?_⟩
  intro parameter hparameter
  have hparameterRaw : parameter ∈ Set.Icc (-rawRadius) rawRadius := by
    constructor
    · exact (neg_le_neg (min_le_left rawRadius (delta / 2))).trans
        hparameter.1
    · exact hparameter.2.trans (min_le_left rawRadius (delta / 2))
  obtain ⟨hregular, hnegative, habsolute⟩ :=
    hrawControl complement hcomplementRaw coefficients hcoefficients
      parameter hparameterRaw
  exact ⟨twoPlaneCenteredEnergy_rayContDiffAt
      data.contDiffAt_zero data.strictNegativeRays
      complement coefficients parameter hregular,
    hnegative, habsolute⟩

theorem StraightenedTwoPlaneEnergy.exists_centered_quadratic_drop
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin bound radius : ℝ,
      0 < margin ∧ 0 < bound ∧ 0 < radius ∧
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1,
          StrictAntiOn
              (fun parameter =>
                twoPlaneCenteredEnergy data.contDiffAt_zero
                  data.strictNegativeRays
                  (parameter • coefficients, complement))
              (Icc 0 radius) ∧
            ∀ parameter ∈ Icc 0 radius,
              margin / 4 * parameter ^ 2 ≤
                  twoPlaneCenteredEnergy data.contDiffAt_zero
                      data.strictNegativeRays (0, complement) -
                    twoPlaneCenteredEnergy data.contDiffAt_zero
                      data.strictNegativeRays
                      (parameter • coefficients, complement) ∧
                twoPlaneCenteredEnergy data.contDiffAt_zero
                      data.strictNegativeRays (0, complement) -
                    twoPlaneCenteredEnergy data.contDiffAt_zero
                      data.strictNegativeRays
                      (parameter • coefficients, complement) ≤
                  bound / 2 * parameter ^ 2 := by
  obtain ⟨margin, bound, radius, hmargin, hbound, hradius, hcontrol⟩ :=
    data.exists_centered_radial_control
  refine ⟨margin, bound, radius, hmargin, hbound, hradius, ?_⟩
  intro complement hcomplement coefficients hcoefficients
  obtain ⟨-, hcoefficientControl⟩ :=
    hcontrol complement hcomplement
  obtain ⟨hfirstZero, hradial⟩ :=
    hcoefficientControl coefficients hcoefficients
  let radialEnergy : ℝ → ℝ :=
    fun current =>
      twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
        (current • coefficients, complement)
  have hregular : ∀ current ∈ Icc 0 radius,
      ContDiffAt ℝ 2 radialEnergy current := by
    intro current hcurrent
    exact (hradial current
      ⟨(neg_nonpos.mpr hradius.le).trans hcurrent.1, hcurrent.2⟩).1
  have hsecondLower : ∀ current ∈ Icc 0 radius,
      -bound ≤ deriv (deriv radialEnergy) current := by
    intro current hcurrent
    have habsolute := (hradial current
      ⟨(neg_nonpos.mpr hradius.le).trans hcurrent.1, hcurrent.2⟩).2.2
    rw [abs_lt] at habsolute
    exact habsolute.1.le
  have hsecondUpper : ∀ current ∈ Icc 0 radius,
      deriv (deriv radialEnergy) current ≤ -(margin / 2) := by
    intro current hcurrent
    exact (hradial current
      ⟨(neg_nonpos.mpr hradius.le).trans hcurrent.1, hcurrent.2⟩).2.1.le
  have hsecondNegative : ∀ current ∈ Icc 0 radius,
      deriv (deriv radialEnergy) current < 0 := by
    intro current hcurrent
    exact (hsecondUpper current hcurrent).trans_lt (by
      have : 0 < margin / 2 := by positivity
      linarith)
  refine ⟨energy_strictAntiOn_of_second_derivative_neg
      radialEnergy radius hradius hregular hfirstZero hsecondNegative, ?_⟩
  intro parameter hparameter
  have hbounds :=
    energy_quadratic_drop_bounds radialEnergy (margin / 2) bound radius
      parameter hparameter hregular hfirstZero hsecondLower hsecondUpper
  have hmarginNormalization : margin / 2 / 2 = margin / 4 := by ring
  rw [hmarginNormalization] at hbounds
  simpa only [radialEnergy, zero_smul] using hbounds

noncomputable def twoPlaneRadialDrop
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W) : ℝ :=
  twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
      (0, coordinate.2) -
    twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
      coordinate

noncomputable def twoPlaneRadialNormalize
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W) : ℝ × ℝ :=
  if _hplane : coordinate.1 = 0 then 0
  else
    √(twoPlaneRadialDrop data coordinate) •
      (‖coordinate.1‖⁻¹ • coordinate.1)

noncomputable def twoPlaneRadialMap
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W) : (ℝ × ℝ) × W :=
  (twoPlaneRadialNormalize data coordinate, coordinate.2)

theorem twoPlaneRadialNormalize_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) (complement : W) :
    twoPlaneRadialNormalize data (0, complement) = 0 := by
  simp [twoPlaneRadialNormalize]

theorem norm_twoPlaneRadialNormalize
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W)
    (_hdrop : 0 ≤ twoPlaneRadialDrop data coordinate) :
    ‖twoPlaneRadialNormalize data coordinate‖ =
      √(twoPlaneRadialDrop data coordinate) := by
  by_cases hplane : coordinate.1 = 0
  · rw [twoPlaneRadialNormalize, dif_pos hplane]
    have hcoordinate : coordinate = (0, coordinate.2) := by
      ext <;> simp [hplane]
    have hdrop_zero : twoPlaneRadialDrop data coordinate = 0 := by
      rw [twoPlaneRadialDrop, hcoordinate]
      ring
    rw [hdrop_zero, Real.sqrt_zero, norm_zero]
  · rw [twoPlaneRadialNormalize, dif_neg hplane, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_smul,
      norm_inv, Real.norm_of_nonneg (norm_nonneg coordinate.1),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hplane), mul_one]

theorem norm_sq_twoPlaneRadialNormalize
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W)
    (hdrop : 0 ≤ twoPlaneRadialDrop data coordinate) :
    ‖twoPlaneRadialNormalize data coordinate‖ ^ 2 =
      twoPlaneRadialDrop data coordinate := by
  rw [norm_twoPlaneRadialNormalize data coordinate hdrop]
  exact Real.sq_sqrt hdrop

theorem twoPlaneRadialMap_energy
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W)
    (hdrop : 0 ≤ twoPlaneRadialDrop data coordinate) :
    twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
        coordinate =
      twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
          (0, coordinate.2) -
        ‖(twoPlaneRadialMap data coordinate).1‖ ^ 2 := by
  rw [twoPlaneRadialMap, norm_sq_twoPlaneRadialNormalize data coordinate
    hdrop]
  rw [twoPlaneRadialDrop]
  ring

theorem StraightenedTwoPlaneEnergy.exists_radialMap_bounds
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ margin bound radius : ℝ,
      0 < margin ∧ 0 < bound ∧ 0 < radius ∧
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ plane : ℝ × ℝ, ‖plane‖ ≤ radius →
          margin / 4 * ‖plane‖ ^ 2 ≤
              twoPlaneRadialDrop data (plane, complement) ∧
            twoPlaneRadialDrop data (plane, complement) ≤
              bound / 2 * ‖plane‖ ^ 2 := by
  obtain ⟨margin, bound, radius, hmargin, hbound, hradius, hcontrol⟩ :=
    data.exists_centered_quadratic_drop
  refine ⟨margin, bound, radius, hmargin, hbound, hradius, ?_⟩
  intro complement hcomplement plane hplaneRadius
  by_cases hplane : plane = 0
  · subst plane
    simp [twoPlaneRadialDrop]
  · let coefficients : ℝ × ℝ := ‖plane‖⁻¹ • plane
    have hnorm : 0 < ‖plane‖ := norm_pos_iff.mpr hplane
    have hcoefficientsNorm : ‖coefficients‖ = 1 := by
      rw [show ‖coefficients‖ = ‖‖plane‖⁻¹‖ * ‖plane‖ by
        exact norm_smul _ _]
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hnorm]
      field_simp
    have hcoefficients :
        coefficients ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        hcoefficientsNorm
    have hscaled : ‖plane‖ • coefficients = plane := by
      dsimp only [coefficients]
      rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hbounds :=
      (hcontrol complement hcomplement coefficients hcoefficients).2
        ‖plane‖ ⟨norm_nonneg plane, hplaneRadius⟩
    rw [hscaled] at hbounds
    simpa only [twoPlaneRadialDrop] using hbounds

theorem StraightenedTwoPlaneEnergy.exists_radialNormalize_norm_bounds
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ lower upper radius : ℝ,
      0 < lower ∧ 0 < upper ∧ 0 < radius ∧
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ plane : ℝ × ℝ, ‖plane‖ ≤ radius →
          0 ≤ twoPlaneRadialDrop data (plane, complement) ∧
            lower * ‖plane‖ ≤
                ‖twoPlaneRadialNormalize data (plane, complement)‖ ∧
              ‖twoPlaneRadialNormalize data (plane, complement)‖ ≤
                upper * ‖plane‖ := by
  obtain ⟨margin, bound, radius, hmargin, hbound, hradius, hcontrol⟩ :=
    data.exists_radialMap_bounds
  let lower : ℝ := √(margin / 4)
  let upper : ℝ := √(bound / 2)
  have hmargin_nonneg : 0 ≤ margin / 4 := by positivity
  have hbound_nonneg : 0 ≤ bound / 2 := by positivity
  have hlower : 0 < lower := by
    dsimp only [lower]
    exact Real.sqrt_pos.2 (by positivity)
  have hupper : 0 < upper := by
    dsimp only [upper]
    exact Real.sqrt_pos.2 (by positivity)
  refine ⟨lower, upper, radius, hlower, hupper, hradius, ?_⟩
  intro complement hcomplement plane hplane
  obtain ⟨hlower_drop, hupper_drop⟩ :=
    hcontrol complement hcomplement plane hplane
  have hdrop : 0 ≤ twoPlaneRadialDrop data (plane, complement) := by
    have hsquare : 0 ≤ ‖plane‖ ^ 2 := sq_nonneg _
    nlinarith
  have hnorm_sq :
      ‖twoPlaneRadialNormalize data (plane, complement)‖ ^ 2 =
        twoPlaneRadialDrop data (plane, complement) :=
    norm_sq_twoPlaneRadialNormalize data (plane, complement) hdrop
  have hlower_sq : lower ^ 2 = margin / 4 := by
    dsimp only [lower]
    exact Real.sq_sqrt hmargin_nonneg
  have hupper_sq : upper ^ 2 = bound / 2 := by
    dsimp only [upper]
    exact Real.sq_sqrt hbound_nonneg
  have hnormalized_nonneg :
      0 ≤ ‖twoPlaneRadialNormalize data (plane, complement)‖ :=
    norm_nonneg _
  have hplane_nonneg : 0 ≤ ‖plane‖ := norm_nonneg _
  have hlower_product_nonneg : 0 ≤ lower * ‖plane‖ :=
    mul_nonneg hlower.le hplane_nonneg
  have hupper_product_nonneg : 0 ≤ upper * ‖plane‖ :=
    mul_nonneg hupper.le hplane_nonneg
  refine ⟨hdrop, ?_, ?_⟩
  · apply
      (sq_le_sq₀ hlower_product_nonneg hnormalized_nonneg).mp
    rw [mul_pow, hlower_sq, hnorm_sq]
    exact hlower_drop
  · apply
      (sq_le_sq₀ hnormalized_nonneg hupper_product_nonneg).mp
    rw [mul_pow, hupper_sq, hnorm_sq]
    exact hupper_drop

noncomputable def twoPlaneCoordinateBox
    {W : Type*} [NormedAddCommGroup W]
    (radius : ℝ) : Set ((ℝ × ℝ) × W) :=
  {coordinate | ‖coordinate.1‖ ≤ radius ∧ ‖coordinate.2‖ ≤ radius}

theorem StraightenedTwoPlaneEnergy.exists_radialMap_injOn
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ radius : ℝ, 0 < radius ∧
      Set.InjOn (twoPlaneRadialMap data) (twoPlaneCoordinateBox radius) := by
  obtain ⟨margin, bound, radius, hmargin, hbound, hradius, hcontrol⟩ :=
    data.exists_centered_quadratic_drop
  refine ⟨radius, hradius, ?_⟩
  rintro ⟨firstPlane, complement⟩
    ⟨hfirstPlane, hfirstComplement⟩
    ⟨secondPlane, secondComplement⟩
    ⟨hsecondPlane, hsecondComplement⟩ hmap
  have hcomplement : complement = secondComplement := by
    have := congrArg Prod.snd hmap
    simpa only [twoPlaneRadialMap] using this
  subst secondComplement
  have hnormalize :
      twoPlaneRadialNormalize data (firstPlane, complement) =
        twoPlaneRadialNormalize data (secondPlane, complement) := by
    have := congrArg Prod.fst hmap
    simpa only [twoPlaneRadialMap] using this
  apply Prod.ext
  · by_cases hfirstZero : firstPlane = 0
    · subst firstPlane
      by_cases hsecondZero : secondPlane = 0
      · exact hsecondZero.symm
      · have hsecondNorm : 0 < ‖secondPlane‖ :=
          norm_pos_iff.mpr hsecondZero
        let secondDirection : ℝ × ℝ :=
          ‖secondPlane‖⁻¹ • secondPlane
        have hsecondDirectionNorm : ‖secondDirection‖ = 1 := by
          dsimp only [secondDirection]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg
            (norm_nonneg secondPlane), inv_mul_cancel₀ hsecondNorm.ne']
        have hsecondDirection :
            secondDirection ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using
            hsecondDirectionNorm
        have hsecondScaled :
            ‖secondPlane‖ • secondDirection = secondPlane := by
          dsimp only [secondDirection]
          rw [smul_smul, mul_inv_cancel₀ hsecondNorm.ne', one_smul]
        have hsecondBounds :
            margin / 4 * ‖secondPlane‖ ^ 2 ≤
                twoPlaneRadialDrop data (secondPlane, complement) ∧
              twoPlaneRadialDrop data (secondPlane, complement) ≤
                bound / 2 * ‖secondPlane‖ ^ 2 := by
          have hbounds :=
            (hcontrol complement hfirstComplement secondDirection
              hsecondDirection).2 ‖secondPlane‖
              ⟨norm_nonneg _, hsecondPlane⟩
          rw [hsecondScaled] at hbounds
          simpa only [twoPlaneRadialDrop] using hbounds
        have hsecondDrop :
            0 < twoPlaneRadialDrop data (secondPlane, complement) := by
          have hsquare : 0 < ‖secondPlane‖ ^ 2 := sq_pos_of_pos hsecondNorm
          exact
            (mul_pos (by positivity : 0 < margin / 4) hsquare).trans_le
              hsecondBounds.1
        have hnormalizeZero :
            twoPlaneRadialNormalize data (secondPlane, complement) = 0 := by
          rw [← hnormalize]
          exact twoPlaneRadialNormalize_zero data complement
        have hsecondNormSq :=
          norm_sq_twoPlaneRadialNormalize data
            (secondPlane, complement) hsecondDrop.le
        rw [hnormalizeZero, norm_zero, zero_pow (by norm_num)] at hsecondNormSq
        linarith
    · by_cases hsecondZero : secondPlane = 0
      · subst secondPlane
        have hfirstNorm : 0 < ‖firstPlane‖ :=
          norm_pos_iff.mpr hfirstZero
        let firstDirection : ℝ × ℝ :=
          ‖firstPlane‖⁻¹ • firstPlane
        have hfirstDirectionNorm : ‖firstDirection‖ = 1 := by
          dsimp only [firstDirection]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg
            (norm_nonneg firstPlane), inv_mul_cancel₀ hfirstNorm.ne']
        have hfirstDirection :
            firstDirection ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using
            hfirstDirectionNorm
        have hfirstScaled :
            ‖firstPlane‖ • firstDirection = firstPlane := by
          dsimp only [firstDirection]
          rw [smul_smul, mul_inv_cancel₀ hfirstNorm.ne', one_smul]
        have hfirstBounds :
            margin / 4 * ‖firstPlane‖ ^ 2 ≤
                twoPlaneRadialDrop data (firstPlane, complement) ∧
              twoPlaneRadialDrop data (firstPlane, complement) ≤
                bound / 2 * ‖firstPlane‖ ^ 2 := by
          have hbounds :=
            (hcontrol complement hfirstComplement firstDirection
              hfirstDirection).2 ‖firstPlane‖
              ⟨norm_nonneg _, hfirstPlane⟩
          rw [hfirstScaled] at hbounds
          simpa only [twoPlaneRadialDrop] using hbounds
        have hfirstDrop :
            0 < twoPlaneRadialDrop data (firstPlane, complement) := by
          have hsquare : 0 < ‖firstPlane‖ ^ 2 := sq_pos_of_pos hfirstNorm
          exact
            (mul_pos (by positivity : 0 < margin / 4) hsquare).trans_le
              hfirstBounds.1
        have hnormalizeZero :
            twoPlaneRadialNormalize data (firstPlane, complement) = 0 := by
          rw [hnormalize]
          exact twoPlaneRadialNormalize_zero data complement
        have hfirstNormSq :=
          norm_sq_twoPlaneRadialNormalize data
            (firstPlane, complement) hfirstDrop.le
        rw [hnormalizeZero, norm_zero, zero_pow (by norm_num)] at hfirstNormSq
        linarith
      · have hfirstNorm : 0 < ‖firstPlane‖ :=
          norm_pos_iff.mpr hfirstZero
        have hsecondNorm : 0 < ‖secondPlane‖ :=
          norm_pos_iff.mpr hsecondZero
        let firstDirection : ℝ × ℝ :=
          ‖firstPlane‖⁻¹ • firstPlane
        let secondDirection : ℝ × ℝ :=
          ‖secondPlane‖⁻¹ • secondPlane
        have hfirstDirectionNorm : ‖firstDirection‖ = 1 := by
          dsimp only [firstDirection]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg
            (norm_nonneg firstPlane), inv_mul_cancel₀ hfirstNorm.ne']
        have hsecondDirectionNorm : ‖secondDirection‖ = 1 := by
          dsimp only [secondDirection]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg
            (norm_nonneg secondPlane), inv_mul_cancel₀ hsecondNorm.ne']
        have hfirstDirection :
            firstDirection ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using
            hfirstDirectionNorm
        have hsecondDirection :
            secondDirection ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using
            hsecondDirectionNorm
        have hfirstScaled :
            ‖firstPlane‖ • firstDirection = firstPlane := by
          dsimp only [firstDirection]
          rw [smul_smul, mul_inv_cancel₀ hfirstNorm.ne', one_smul]
        have hsecondScaled :
            ‖secondPlane‖ • secondDirection = secondPlane := by
          dsimp only [secondDirection]
          rw [smul_smul, mul_inv_cancel₀ hsecondNorm.ne', one_smul]
        have hfirstBounds :
            margin / 4 * ‖firstPlane‖ ^ 2 ≤
                twoPlaneRadialDrop data (firstPlane, complement) ∧
              twoPlaneRadialDrop data (firstPlane, complement) ≤
                bound / 2 * ‖firstPlane‖ ^ 2 := by
          have hbounds :=
            (hcontrol complement hfirstComplement firstDirection
              hfirstDirection).2 ‖firstPlane‖
              ⟨norm_nonneg _, hfirstPlane⟩
          rw [hfirstScaled] at hbounds
          simpa only [twoPlaneRadialDrop] using hbounds
        have hsecondBounds :
            margin / 4 * ‖secondPlane‖ ^ 2 ≤
                twoPlaneRadialDrop data (secondPlane, complement) ∧
              twoPlaneRadialDrop data (secondPlane, complement) ≤
                bound / 2 * ‖secondPlane‖ ^ 2 := by
          have hbounds :=
            (hcontrol complement hfirstComplement secondDirection
              hsecondDirection).2 ‖secondPlane‖
              ⟨norm_nonneg _, hsecondPlane⟩
          rw [hsecondScaled] at hbounds
          simpa only [twoPlaneRadialDrop] using hbounds
        have hfirstDrop :
            0 < twoPlaneRadialDrop data (firstPlane, complement) := by
          have hsquare : 0 < ‖firstPlane‖ ^ 2 := sq_pos_of_pos hfirstNorm
          exact
            (mul_pos (by positivity : 0 < margin / 4) hsquare).trans_le
              hfirstBounds.1
        have hsecondDrop :
            0 < twoPlaneRadialDrop data (secondPlane, complement) := by
          have hsquare : 0 < ‖secondPlane‖ ^ 2 := sq_pos_of_pos hsecondNorm
          exact
            (mul_pos (by positivity : 0 < margin / 4) hsquare).trans_le
              hsecondBounds.1
        have hdrop :
            twoPlaneRadialDrop data (firstPlane, complement) =
              twoPlaneRadialDrop data (secondPlane, complement) := by
          have := congrArg (fun value => ‖value‖ ^ 2) hnormalize
          rw [norm_sq_twoPlaneRadialNormalize data
                (firstPlane, complement) hfirstDrop.le,
              norm_sq_twoPlaneRadialNormalize data
                (secondPlane, complement) hsecondDrop.le] at this
          exact this
        have hdirection : firstDirection = secondDirection := by
          have hscaledNormalize :
              √(twoPlaneRadialDrop data (firstPlane, complement)) •
                    firstDirection =
                √(twoPlaneRadialDrop data (firstPlane, complement)) •
                    secondDirection := by
            simpa only [twoPlaneRadialNormalize, dif_neg hfirstZero,
              dif_neg hsecondZero, firstDirection, secondDirection,
              hdrop] using hnormalize
          exact smul_right_injective _ (Real.sqrt_pos.2 hfirstDrop).ne'
            hscaledNormalize
        have hradialEnergy :
            twoPlaneCenteredEnergy data.contDiffAt_zero
                data.strictNegativeRays
                (‖firstPlane‖ • firstDirection, complement) =
              twoPlaneCenteredEnergy data.contDiffAt_zero
                data.strictNegativeRays
                (‖secondPlane‖ • firstDirection, complement) := by
          have hpointEnergy :
              twoPlaneCenteredEnergy data.contDiffAt_zero
                    data.strictNegativeRays (firstPlane, complement) =
                twoPlaneCenteredEnergy data.contDiffAt_zero
                    data.strictNegativeRays (secondPlane, complement) := by
            apply sub_right_inj.mp
            simpa only [twoPlaneRadialDrop] using hdrop
          rw [hfirstScaled, hdirection, hsecondScaled]
          exact hpointEnergy
        have hradius :
            ‖firstPlane‖ = ‖secondPlane‖ := by
          exact
            ((hcontrol complement hfirstComplement firstDirection
                hfirstDirection).1.injOn
              ⟨norm_nonneg _, hfirstPlane⟩
              ⟨norm_nonneg _, hsecondPlane⟩ hradialEnergy)
        rw [← hfirstScaled, ← hsecondScaled, hradius, hdirection]
  · rfl

theorem twoPlaneRadialNormalize_continuousAt_of_ne
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (coordinate : (ℝ × ℝ) × W)
    (hplane : coordinate.1 ≠ 0)
    (henergyCoordinate :
      ContinuousAt
        (twoPlaneCenteredEnergy data.contDiffAt_zero
          data.strictNegativeRays)
        coordinate)
    (henergyCenter :
      ContinuousAt
        (twoPlaneCenteredEnergy data.contDiffAt_zero
          data.strictNegativeRays)
        (0, coordinate.2)) :
    ContinuousAt (twoPlaneRadialNormalize data) coordinate := by
  have hcenterMap :
      ContinuousAt
        (fun current : (ℝ × ℝ) × W => ((0 : ℝ × ℝ), current.2))
        coordinate :=
    continuousAt_const.prodMk continuousAt_snd
  have hdrop :
      ContinuousAt (twoPlaneRadialDrop data) coordinate := by
    have hcenterEnergy :
        ContinuousAt
          ((twoPlaneCenteredEnergy data.contDiffAt_zero
              data.strictNegativeRays) ∘
            (fun current : (ℝ × ℝ) × W => (0, current.2)))
          coordinate :=
      ContinuousAt.comp
        (f := fun current : (ℝ × ℝ) × W => (0, current.2))
        (g := twoPlaneCenteredEnergy data.contDiffAt_zero
          data.strictNegativeRays)
        henergyCenter hcenterMap
    change ContinuousAt
      (fun current : (ℝ × ℝ) × W =>
        twoPlaneCenteredEnergy data.contDiffAt_zero
              data.strictNegativeRays ((0 : ℝ × ℝ), current.2) -
          twoPlaneCenteredEnergy data.contDiffAt_zero
              data.strictNegativeRays current)
      coordinate
    have hfunction :
        ((twoPlaneCenteredEnergy data.contDiffAt_zero
              data.strictNegativeRays) ∘
              (fun current : (ℝ × ℝ) × W =>
                ((0 : ℝ × ℝ), current.2)) -
            twoPlaneCenteredEnergy data.contDiffAt_zero
              data.strictNegativeRays) =
          (fun current : (ℝ × ℝ) × W =>
            twoPlaneCenteredEnergy data.contDiffAt_zero
                  data.strictNegativeRays ((0 : ℝ × ℝ), current.2) -
              twoPlaneCenteredEnergy data.contDiffAt_zero
                  data.strictNegativeRays current) := by
      rfl
    rw [← hfunction]
    exact hcenterEnergy.sub henergyCoordinate
  have hplaneNorm : ‖coordinate.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hplane
  have hinverseNorm :
      ContinuousAt (fun current : (ℝ × ℝ) × W => ‖current.1‖⁻¹)
        coordinate :=
    continuousAt_fst.norm.inv₀ hplaneNorm
  have hdirection :
      ContinuousAt
        (fun current : (ℝ × ℝ) × W =>
          ‖current.1‖⁻¹ • current.1)
        coordinate :=
    hinverseNorm.smul continuousAt_fst
  have hformula :
      ContinuousAt
        (fun current : (ℝ × ℝ) × W =>
          √(twoPlaneRadialDrop data current) •
            (‖current.1‖⁻¹ • current.1))
        coordinate :=
    hdrop.sqrt.smul hdirection
  have hfirstEventually :
      ∀ᶠ current : (ℝ × ℝ) × W in 𝓝 coordinate, current.1 ≠ 0 :=
    continuousAt_fst.eventually (eventually_ne_nhds hplane)
  apply hformula.congr_of_eventuallyEq
  filter_upwards [hfirstEventually] with current hcurrent
  rw [twoPlaneRadialNormalize, dif_neg hcurrent]

theorem twoPlaneRadialNormalize_continuousWithinAt_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    {upper radius : ℝ} (hupper : 0 < upper)
    (hbound :
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ plane : ℝ × ℝ, ‖plane‖ ≤ radius →
          ‖twoPlaneRadialNormalize data (plane, complement)‖ ≤
            upper * ‖plane‖)
    (complement : W) (_hcomplement : ‖complement‖ ≤ radius) :
    ContinuousWithinAt (twoPlaneRadialNormalize data)
      (twoPlaneCoordinateBox radius) (0, complement) := by
  rw [Metric.continuousWithinAt_iff]
  intro epsilon hepsilon
  refine ⟨epsilon / upper, div_pos hepsilon hupper, ?_⟩
  intro current hcurrent hdistance
  have hprojection :
      dist current.1 (0 : ℝ × ℝ) ≤ dist current (0, complement) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hnormalized :=
    hbound current.2 hcurrent.2 current.1 hcurrent.1
  have hcenter :
      twoPlaneRadialNormalize data ((0 : ℝ × ℝ), complement) = 0 :=
    twoPlaneRadialNormalize_zero data complement
  calc
    dist (twoPlaneRadialNormalize data current)
        (twoPlaneRadialNormalize data (0, complement)) =
        ‖twoPlaneRadialNormalize data current‖ := by
          rw [hcenter, dist_zero_right]
    _ ≤ upper * ‖current.1‖ := hnormalized
    _ = upper * dist current.1 0 := by rw [dist_zero_right]
    _ ≤ upper * dist current (0, complement) :=
      mul_le_mul_of_nonneg_left hprojection hupper.le
    _ < upper * (epsilon / upper) :=
      mul_lt_mul_of_pos_left hdistance hupper
    _ = epsilon := by field_simp

theorem StraightenedTwoPlaneEnergy.exists_radialMap_continuousOn
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ radius : ℝ, 0 < radius ∧
      ContinuousOn (twoPlaneRadialMap data) (twoPlaneCoordinateBox radius) := by
  obtain ⟨lower, upper, normRadius, hlower, hupper, hnormRadius,
      hnormControl⟩ :=
    data.exists_radialNormalize_norm_bounds
  have hregularEventually :=
    (twoPlaneCenteredEnergy_contDiffAt data.contDiffAt_zero
      data.strictNegativeRays).eventually (by norm_num)
  rw [Metric.eventually_nhds_iff] at hregularEventually
  obtain ⟨delta, hdelta, hregular⟩ := hregularEventually
  let radius := min normRadius (delta / 2)
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min hnormRadius (by positivity)
  have hradiusNorm : radius ≤ normRadius := min_le_left _ _
  have hradiusDelta : radius < delta := by
    exact (min_le_right normRadius (delta / 2)).trans_lt (by linarith)
  have hnormControlSmall :
      ∀ complement, ‖complement‖ ≤ radius →
        ∀ plane : ℝ × ℝ, ‖plane‖ ≤ radius →
          ‖twoPlaneRadialNormalize data (plane, complement)‖ ≤
            upper * ‖plane‖ := by
    intro complement hcomplement plane hplane
    exact hnormControl complement (hcomplement.trans hradiusNorm)
      plane (hplane.trans hradiusNorm) |>.2.2
  refine ⟨radius, hradius, ?_⟩
  intro coordinate hcoordinate
  have hcoordinateNorm : ‖coordinate‖ ≤ radius := by
    rw [Prod.norm_def]
    exact max_le hcoordinate.1 hcoordinate.2
  have hcoordinateDistance : dist coordinate 0 < delta := by
    rw [dist_zero_right]
    exact hcoordinateNorm.trans_lt hradiusDelta
  have hcenterNorm :
      ‖((0 : ℝ × ℝ), coordinate.2)‖ ≤ radius := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact hcoordinate.2
  have hcenterDistance :
      dist ((0 : ℝ × ℝ), coordinate.2) 0 < delta := by
    rw [dist_zero_right]
    exact hcenterNorm.trans_lt hradiusDelta
  have hnormalize :
      ContinuousWithinAt (twoPlaneRadialNormalize data)
        (twoPlaneCoordinateBox radius) coordinate := by
    by_cases hplane : coordinate.1 = 0
    · have hcoordinateZero :
          coordinate = ((0 : ℝ × ℝ), coordinate.2) := by
        ext <;> simp [hplane]
      rw [hcoordinateZero]
      exact twoPlaneRadialNormalize_continuousWithinAt_zero
        data hupper hnormControlSmall coordinate.2 hcoordinate.2
    · exact
        (twoPlaneRadialNormalize_continuousAt_of_ne data coordinate hplane
          (hregular hcoordinateDistance).continuousAt
          (hregular hcenterDistance).continuousAt).continuousWithinAt
  have hresult :=
    hnormalize.prodMk
      (continuousWithinAt_snd :
        ContinuousWithinAt
          (fun current : (ℝ × ℝ) × W => current.2)
          (twoPlaneCoordinateBox radius) coordinate)
  have hfunction :
      (fun current : (ℝ × ℝ) × W =>
        (twoPlaneRadialNormalize data current, current.2)) =
        twoPlaneRadialMap data := by
    rfl
  rw [← hfunction]
  exact hresult

theorem twoPlaneCoordinateBox_eq_closedBall
    {W : Type*} [NormedAddCommGroup W]
    (radius : ℝ) :
    twoPlaneCoordinateBox (W := W) radius =
      Metric.closedBall 0 radius := by
  ext coordinate
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_iff.symm

theorem StraightenedTwoPlaneEnergy.exists_radialMap_closedEmbedding
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [FiniteDimensional ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) :
    ∃ radius : ℝ, 0 < radius ∧
      IsCompact (twoPlaneCoordinateBox (W := W) radius) ∧
      Topology.IsClosedEmbedding
        ((twoPlaneCoordinateBox (W := W) radius).restrict
          (twoPlaneRadialMap data)) := by
  obtain ⟨injectiveRadius, hinjectiveRadius, hinjective⟩ :=
    data.exists_radialMap_injOn
  obtain ⟨continuousRadius, hcontinuousRadius, hcontinuous⟩ :=
    data.exists_radialMap_continuousOn
  let radius := min injectiveRadius continuousRadius
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min hinjectiveRadius hcontinuousRadius
  have hsubsetInjective :
      twoPlaneCoordinateBox (W := W) radius ⊆
        twoPlaneCoordinateBox injectiveRadius := by
    intro coordinate hcoordinate
    exact ⟨hcoordinate.1.trans (min_le_left _ _),
      hcoordinate.2.trans (min_le_left _ _)⟩
  have hsubsetContinuous :
      twoPlaneCoordinateBox (W := W) radius ⊆
        twoPlaneCoordinateBox continuousRadius := by
    intro coordinate hcoordinate
    exact ⟨hcoordinate.1.trans (min_le_right _ _),
      hcoordinate.2.trans (min_le_right _ _)⟩
  have hinjectiveSmall :
      Set.InjOn (twoPlaneRadialMap data)
        (twoPlaneCoordinateBox (W := W) radius) :=
    hinjective.mono hsubsetInjective
  have hcontinuousSmall :
      ContinuousOn (twoPlaneRadialMap data)
        (twoPlaneCoordinateBox (W := W) radius) :=
    hcontinuous.mono hsubsetContinuous
  letI : ProperSpace W := FiniteDimensional.proper ℝ W
  have hcompact :
      IsCompact (twoPlaneCoordinateBox (W := W) radius) := by
    rw [twoPlaneCoordinateBox_eq_closedBall]
    exact ProperSpace.isCompact_closedBall 0 radius
  letI : CompactSpace
      (twoPlaneCoordinateBox (W := W) radius) :=
    isCompact_iff_compactSpace.mp hcompact
  have hcontinuousRestrict :
      Continuous
        ((twoPlaneCoordinateBox (W := W) radius).restrict
          (twoPlaneRadialMap data)) :=
    continuousOn_iff_continuous_restrict.mp hcontinuousSmall
  have hinjectiveRestrict :
      Function.Injective
        ((twoPlaneCoordinateBox (W := W) radius).restrict
          (twoPlaneRadialMap data)) := by
    intro first second hequal
    apply Subtype.ext
    exact hinjectiveSmall first.property second.property hequal
  exact ⟨radius, hradius, hcompact,
    hcontinuousRestrict.isClosedEmbedding hinjectiveRestrict⟩

theorem StraightenedTwoPlaneEnergy.exists_radialMap_box_surjective
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (upperRadius : ℝ) (hupperRadius : 0 < upperRadius) :
    ∃ sourceRadius targetRadius : ℝ,
      0 < sourceRadius ∧ sourceRadius ≤ upperRadius ∧
      0 < targetRadius ∧
      ContinuousOn (twoPlaneRadialMap data)
        (twoPlaneCoordinateBox (W := W) sourceRadius) ∧
      Set.InjOn (twoPlaneRadialMap data)
        (twoPlaneCoordinateBox (W := W) sourceRadius) ∧
      (∀ source ∈ twoPlaneCoordinateBox (W := W) sourceRadius,
        0 ≤ twoPlaneRadialDrop data source) ∧
      ∀ target ∈ twoPlaneCoordinateBox (W := W) targetRadius,
        ∃ source ∈ twoPlaneCoordinateBox (W := W) sourceRadius,
          twoPlaneRadialMap data source = target := by
  obtain ⟨lower, upper, normRadius, hlower, hupper, hnormRadius,
      hnormControl⟩ :=
    data.exists_radialNormalize_norm_bounds
  obtain ⟨injectiveRadius, hinjectiveRadius, hinjective⟩ :=
    data.exists_radialMap_injOn
  obtain ⟨continuousRadius, hcontinuousRadius, hcontinuous⟩ :=
    data.exists_radialMap_continuousOn
  let sourceRadius :=
    min normRadius
      (min continuousRadius (min injectiveRadius upperRadius))
  let targetRadius := min (lower * sourceRadius) sourceRadius
  have hsourceRadius : 0 < sourceRadius := by
    dsimp only [sourceRadius]
    exact lt_min hnormRadius
      (lt_min hcontinuousRadius (lt_min hinjectiveRadius hupperRadius))
  have htargetRadius : 0 < targetRadius := by
    dsimp only [targetRadius]
    exact lt_min (mul_pos hlower hsourceRadius) hsourceRadius
  have hsourceNorm : sourceRadius ≤ normRadius := min_le_left _ _
  have hsourceContinuous : sourceRadius ≤ continuousRadius :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsourceInjective : sourceRadius ≤ injectiveRadius :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hsourceUpper : sourceRadius ≤ upperRadius :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcontinuousSmall :
      ContinuousOn (twoPlaneRadialMap data)
        (twoPlaneCoordinateBox (W := W) sourceRadius) := by
    apply hcontinuous.mono
    intro coordinate hcoordinate
    exact ⟨hcoordinate.1.trans hsourceContinuous,
      hcoordinate.2.trans hsourceContinuous⟩
  have hinjectiveSmall :
      Set.InjOn (twoPlaneRadialMap data)
        (twoPlaneCoordinateBox (W := W) sourceRadius) := by
    apply hinjective.mono
    intro coordinate hcoordinate
    exact ⟨hcoordinate.1.trans hsourceInjective,
      hcoordinate.2.trans hsourceInjective⟩
  have hdropSmall :
      ∀ source ∈ twoPlaneCoordinateBox (W := W) sourceRadius,
        0 ≤ twoPlaneRadialDrop data source := by
    rintro ⟨plane, complement⟩ ⟨hplane, hcomplement⟩
    exact (hnormControl complement (hcomplement.trans hsourceNorm)
      plane (hplane.trans hsourceNorm)).1
  refine ⟨sourceRadius, targetRadius, hsourceRadius, hsourceUpper,
    htargetRadius,
    hcontinuousSmall, hinjectiveSmall, hdropSmall, ?_⟩
  rintro ⟨plane, complement⟩ ⟨hplane, hcomplement⟩
  have hcomplementSource : ‖complement‖ ≤ sourceRadius :=
    hcomplement.trans (min_le_right _ _)
  by_cases hplaneZero : plane = 0
  · subst plane
    refine ⟨((0 : ℝ × ℝ), complement), ?_, ?_⟩
    · exact ⟨by simp [hsourceRadius.le], hcomplementSource⟩
    · apply Prod.ext
      · exact twoPlaneRadialNormalize_zero data complement
      · rfl
  · have hplaneNorm : 0 < ‖plane‖ := norm_pos_iff.mpr hplaneZero
    let direction : ℝ × ℝ := ‖plane‖⁻¹ • plane
    have hdirectionNorm : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg plane),
        inv_mul_cancel₀ hplaneNorm.ne']
    have hdirection :
        direction ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hdirectionNorm
    have hplaneScaled : ‖plane‖ • direction = plane := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hplaneNorm.ne', one_smul]
    let ray : ℝ → (ℝ × ℝ) × W :=
      fun parameter => (parameter • direction, complement)
    let radialNorm : ℝ → ℝ :=
      fun parameter =>
        ‖(twoPlaneRadialMap data (ray parameter)).1‖
    have hrayContinuous : Continuous ray := by
      dsimp only [ray]
      fun_prop
    have hrayMaps :
        Set.MapsTo ray (Icc 0 sourceRadius)
          (twoPlaneCoordinateBox (W := W) sourceRadius) := by
      intro parameter hparameter
      constructor
      · dsimp only [ray]
        rw [norm_smul, hdirectionNorm, mul_one,
          Real.norm_of_nonneg hparameter.1]
        exact hparameter.2
      · exact hcomplementSource
    have hradialContinuous :
        ContinuousOn radialNorm (Icc 0 sourceRadius) := by
      have hmap :=
        hcontinuousSmall.comp hrayContinuous.continuousOn hrayMaps
      exact hmap.fst.norm
    have hradialZero : radialNorm 0 = 0 := by
      dsimp only [radialNorm, ray, twoPlaneRadialMap]
      rw [zero_smul, twoPlaneRadialNormalize_zero, norm_zero]
    have hsourcePlane : ‖sourceRadius • direction‖ ≤ normRadius := by
      rw [norm_smul, hdirectionNorm, mul_one,
        Real.norm_of_nonneg hsourceRadius.le]
      exact hsourceNorm
    have hradialLower :
        lower * sourceRadius ≤ radialNorm sourceRadius := by
      have hbounds :=
        hnormControl complement
          (hcomplementSource.trans hsourceNorm)
          (sourceRadius • direction) hsourcePlane
      dsimp only [radialNorm, ray, twoPlaneRadialMap]
      rw [norm_smul, hdirectionNorm, mul_one,
        Real.norm_of_nonneg hsourceRadius.le] at hbounds
      exact hbounds.2.1
    have hplaneTarget :
        ‖plane‖ ≤ lower * sourceRadius :=
      hplane.trans (min_le_left _ _)
    have htargetInterval :
        ‖plane‖ ∈ Icc (radialNorm 0) (radialNorm sourceRadius) := by
      constructor
      · rw [hradialZero]
        exact norm_nonneg _
      · exact hplaneTarget.trans hradialLower
    obtain ⟨parameter, hparameter, hparameterNorm⟩ :=
      (intermediate_value_Icc hsourceRadius.le hradialContinuous)
        htargetInterval
    have hparameterPositive : 0 < parameter := by
      apply lt_of_le_of_ne hparameter.1
      intro hparameterZero
      have hparameterNormZero : ‖plane‖ = 0 := by
        rw [← hparameterNorm, ← hparameterZero, hradialZero]
      exact hplaneNorm.ne' hparameterNormZero
    have hparameterPlane :
        parameter • direction ≠ 0 := by
      intro hparameterPlaneZero
      have hparameterNormZero := congrArg norm hparameterPlaneZero
      rw [norm_smul, hdirectionNorm, mul_one,
        Real.norm_of_nonneg hparameterPositive.le, norm_zero] at hparameterNormZero
      exact hparameterPositive.ne' hparameterNormZero
    have hnormalizedDirection :
        ‖parameter • direction‖⁻¹ •
            (parameter • direction) = direction := by
      rw [norm_smul, hdirectionNorm, mul_one,
        Real.norm_of_nonneg hparameterPositive.le, smul_smul,
        inv_mul_cancel₀ hparameterPositive.ne', one_smul]
    have hradialFirst :
        (twoPlaneRadialMap data (ray parameter)).1 =
          √(twoPlaneRadialDrop data
              (parameter • direction, complement)) • direction := by
      dsimp only [ray, twoPlaneRadialMap]
      rw [twoPlaneRadialNormalize, dif_neg hparameterPlane,
        hnormalizedDirection]
    have hsqrt :
        √(twoPlaneRadialDrop data
            (parameter • direction, complement)) = ‖plane‖ := by
      dsimp only [radialNorm] at hparameterNorm
      rw [hradialFirst, norm_smul, hdirectionNorm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hparameterNorm
      exact hparameterNorm
    refine ⟨ray parameter, hrayMaps hparameter, ?_⟩
    apply Prod.ext
    · rw [hradialFirst, hsqrt, hplaneScaled]
    · rfl

structure TwoPlaneRadialLocalInverse
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy) where
  sourceRadius : ℝ
  targetRadius : ℝ
  sourceUpperBound : ℝ
  sourceRadius_pos : 0 < sourceRadius
  targetRadius_pos : 0 < targetRadius
  sourceUpperBound_pos : 0 < sourceUpperBound
  sourceRadius_le_upperBound : sourceRadius ≤ sourceUpperBound
  continuous_map :
    ContinuousOn (twoPlaneRadialMap data)
      (twoPlaneCoordinateBox (W := W) sourceRadius)
  inverse :
    twoPlaneCoordinateBox (W := W) targetRadius →
      twoPlaneCoordinateBox (W := W) sourceRadius
  continuous_inverse : Continuous inverse
  drop_nonneg :
    ∀ source : twoPlaneCoordinateBox (W := W) sourceRadius,
      0 ≤ twoPlaneRadialDrop data source
  map_inverse :
    ∀ target,
      twoPlaneRadialMap data (inverse target) = target
  inverse_map :
    ∀ source : twoPlaneCoordinateBox (W := W) sourceRadius,
      ∀ htarget :
        twoPlaneRadialMap data source ∈
          twoPlaneCoordinateBox (W := W) targetRadius,
        inverse ⟨twoPlaneRadialMap data source, htarget⟩ = source

theorem StraightenedTwoPlaneEnergy.exists_radialLocalInverse
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [FiniteDimensional ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    (upperRadius : ℝ) (hupperRadius : 0 < upperRadius) :
    ∃ localInverse : TwoPlaneRadialLocalInverse data,
      localInverse.sourceUpperBound = upperRadius := by
  obtain ⟨sourceRadius, targetRadius, hsourceRadius, hsourceUpper,
      htargetRadius, hcontinuous, hinjective, hdrop, hsurjective⟩ :=
    data.exists_radialMap_box_surjective upperRadius hupperRadius
  let sourceSet :=
    twoPlaneCoordinateBox (W := W) sourceRadius
  let targetSet :=
    twoPlaneCoordinateBox (W := W) targetRadius
  let sourceMap : sourceSet → (ℝ × ℝ) × W :=
    sourceSet.restrict (twoPlaneRadialMap data)
  have hcontinuousSource : Continuous sourceMap := by
    exact continuousOn_iff_continuous_restrict.mp hcontinuous
  have hinjectiveSource : Function.Injective sourceMap := by
    intro first second hequal
    apply Subtype.ext
    exact hinjective first.property second.property hequal
  letI : ProperSpace W := FiniteDimensional.proper ℝ W
  have hcompactSource : IsCompact sourceSet := by
    dsimp only [sourceSet]
    rw [twoPlaneCoordinateBox_eq_closedBall]
    exact ProperSpace.isCompact_closedBall 0 sourceRadius
  letI : CompactSpace sourceSet :=
    isCompact_iff_compactSpace.mp hcompactSource
  have hclosedSource :
      Topology.IsClosedEmbedding sourceMap :=
    hcontinuousSource.isClosedEmbedding hinjectiveSource
  let restrictedMap :
      (sourceMap ⁻¹' targetSet) → targetSet :=
    targetSet.restrictPreimage sourceMap
  have hclosedRestricted :
      Topology.IsClosedEmbedding restrictedMap := by
    exact hclosedSource.restrictPreimage targetSet
  have hsurjectiveRestricted :
      Function.Surjective restrictedMap := by
    intro target
    obtain ⟨source, hsource, hmap⟩ :=
      hsurjective target target.property
    let sourceValue : sourceSet := ⟨source, hsource⟩
    have hsourceTarget : sourceMap sourceValue ∈ targetSet := by
      change twoPlaneRadialMap data source ∈ targetSet
      rw [hmap]
      exact target.property
    refine ⟨⟨sourceValue, hsourceTarget⟩, ?_⟩
    apply Subtype.ext
    exact hmap
  let homeomorph :
      (sourceMap ⁻¹' targetSet) ≃ₜ targetSet :=
    hclosedRestricted.toIsEmbedding.toHomeomorphOfSurjective
      hsurjectiveRestricted
  let inverse : targetSet → sourceSet :=
    fun target => (homeomorph.symm target).1
  have hcontinuousInverse : Continuous inverse := by
    dsimp only [inverse]
    exact continuous_subtype_val.comp homeomorph.symm.continuous
  refine ⟨{
    sourceRadius := sourceRadius
    targetRadius := targetRadius
    sourceUpperBound := upperRadius
    sourceRadius_pos := hsourceRadius
    targetRadius_pos := htargetRadius
    sourceUpperBound_pos := hupperRadius
    sourceRadius_le_upperBound := hsourceUpper
    continuous_map := hcontinuous
    inverse := inverse
    continuous_inverse := hcontinuousInverse
    drop_nonneg := fun source => hdrop source source.property
    map_inverse := ?_
    inverse_map := ?_ }, rfl⟩
  · intro target
    have happly := homeomorph.apply_symm_apply target
    exact congrArg Subtype.val happly
  · intro source htarget
    let sourceValue : sourceMap ⁻¹' targetSet :=
      ⟨source, htarget⟩
    have hsymm := homeomorph.symm_apply_apply sourceValue
    exact congrArg (fun value => value.1) hsymm

theorem StraightenedTwoPlaneEnergy.exists_radialLocalInverse_source_subset
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [FiniteDimensional ℝ W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (data : StraightenedTwoPlaneEnergy W energy)
    {neighborhood : Set ((ℝ × ℝ) × W)}
    (hneighborhood : neighborhood ∈ 𝓝 0) :
    ∃ localInverse : TwoPlaneRadialLocalInverse data,
      twoPlaneCoordinateBox (W := W) localInverse.sourceRadius ⊆
        neighborhood := by
  rw [Metric.mem_nhds_iff] at hneighborhood
  obtain ⟨radius, hradius, hradiusSubset⟩ := hneighborhood
  let upperRadius := radius / 2
  have hupperRadius : 0 < upperRadius := div_pos hradius (by norm_num)
  obtain ⟨localInverse, hlocalInverseUpper⟩ :=
    data.exists_radialLocalInverse upperRadius hupperRadius
  refine ⟨localInverse, ?_⟩
  rw [twoPlaneCoordinateBox_eq_closedBall]
  exact
    (Metric.closedBall_subset_ball
      (localInverse.sourceRadius_le_upperBound.trans_lt
        (by
          rw [hlocalInverseUpper]
          dsimp only [upperRadius]
          linarith))).trans hradiusSubset

structure TwoPlaneCompositeChart
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V)
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    (straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy)
    (hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0) where
  radialInverse : TwoPlaneRadialLocalInverse straight
  radial_source_chart :
    ∀ coordinate ∈
        twoPlaneCoordinateBox (W := split.complement)
          radialInverse.sourceRadius,
      twoPlaneCenteredMap straight.contDiffAt_zero
          straight.strictNegativeRays coordinate ∈
        hlocal.localInverse.target
  centered_source_continuous :
    ContinuousOn
      (twoPlaneCenteredMap straight.contDiffAt_zero
        straight.strictNegativeRays)
      (twoPlaneCoordinateBox (W := split.complement)
        radialInverse.sourceRadius)

theorem StraightenedTwoPlaneEnergy.exists_compositeChart
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V)
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    (straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy)
    (hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0) :
    Nonempty (TwoPlaneCompositeChart split disk straight hlocal) := by
  letI := FiniteDimensional.complete ℝ split.complement
  let centered :=
    twoPlaneCenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
  have hcenteredZero : centered 0 = 0 :=
    twoPlaneCenteredMap_zero straight.contDiffAt_zero
      straight.strictNegativeRays
  have htarget :
      hlocal.localInverse.target ∈
        𝓝 (0 : (ℝ × ℝ) × split.complement) :=
    hlocal.localInverse.open_target.mem_nhds
      hlocal.localInverse_mem_target
  have hcenteredContinuous : ContinuousAt centered 0 :=
    (twoPlaneCenteredMap_contDiffAt straight.contDiffAt_zero
      straight.strictNegativeRays).continuousAt
  have htargetAtCentered :
      hlocal.localInverse.target ∈ 𝓝 (centered 0) := by
    simpa only [hcenteredZero] using htarget
  have hpreimage :
      centered ⁻¹' hlocal.localInverse.target ∈
        𝓝 (0 : (ℝ × ℝ) × split.complement) := by
    exact hcenteredContinuous.preimage_mem_nhds htargetAtCentered
  have hcenteredRegular :
      {coordinate |
        ContDiffAt ℝ 1 centered coordinate} ∈
        𝓝 (0 : (ℝ × ℝ) × split.complement) :=
    (twoPlaneCenteredMap_contDiffAt straight.contDiffAt_zero
      straight.strictNegativeRays).eventually (by norm_num)
  obtain ⟨radialInverse, hsource⟩ :=
    straight.exists_radialLocalInverse_source_subset
      (inter_mem hpreimage hcenteredRegular)
  refine ⟨⟨radialInverse, ?_, ?_⟩⟩
  · intro coordinate hcoordinate
    exact (hsource hcoordinate).1
  · intro coordinate hcoordinate
    have hregular := (hsource hcoordinate).2
    change ContDiffAt ℝ 1 centered coordinate at hregular
    exact hregular.continuousAt.continuousWithinAt

noncomputable def TwoPlaneRadialLocalInverse.decode
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data)
    (coordinate : (ℝ × ℝ) × W) : (ℝ × ℝ) × W := by
  classical
  exact
    if hcoordinate :
        coordinate ∈ twoPlaneCoordinateBox
          (W := W) localInverse.targetRadius then
      localInverse.inverse ⟨coordinate, hcoordinate⟩
    else
      0

theorem TwoPlaneRadialLocalInverse.decode_of_mem
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data)
    {coordinate : (ℝ × ℝ) × W}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox
        (W := W) localInverse.targetRadius) :
    localInverse.decode coordinate =
      localInverse.inverse ⟨coordinate, hcoordinate⟩ := by
  rw [TwoPlaneRadialLocalInverse.decode, dif_pos hcoordinate]

theorem TwoPlaneRadialLocalInverse.continuousOn_decode
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data) :
    ContinuousOn localInverse.decode
      (twoPlaneCoordinateBox (W := W) localInverse.targetRadius) := by
  rw [continuousOn_iff_continuous_restrict]
  have hcontinuous :
      Continuous
        (fun coordinate :
            twoPlaneCoordinateBox (W := W) localInverse.targetRadius =>
          (localInverse.inverse coordinate : (ℝ × ℝ) × W)) :=
    continuous_subtype_val.comp localInverse.continuous_inverse
  apply hcontinuous.congr
  intro coordinate
  exact (localInverse.decode_of_mem coordinate.property).symm

theorem TwoPlaneRadialLocalInverse.source_mem_nhds
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data) :
    twoPlaneCoordinateBox (W := W) localInverse.sourceRadius ∈
      𝓝 (0 : (ℝ × ℝ) × W) := by
  rw [twoPlaneCoordinateBox_eq_closedBall]
  exact Metric.closedBall_mem_nhds 0 localInverse.sourceRadius_pos

theorem TwoPlaneRadialLocalInverse.target_mem_nhds
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data) :
    twoPlaneCoordinateBox (W := W) localInverse.targetRadius ∈
      𝓝 (0 : (ℝ × ℝ) × W) := by
  rw [twoPlaneCoordinateBox_eq_closedBall]
  exact Metric.closedBall_mem_nhds 0 localInverse.targetRadius_pos

theorem TwoPlaneRadialLocalInverse.continuousAt_map
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data) :
    ContinuousAt (twoPlaneRadialMap data) 0 :=
  localInverse.continuous_map.continuousAt
    localInverse.source_mem_nhds

theorem TwoPlaneRadialLocalInverse.continuousAt_decode
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data) :
    ContinuousAt localInverse.decode 0 :=
  localInverse.continuousOn_decode.continuousAt
    localInverse.target_mem_nhds

theorem TwoPlaneRadialLocalInverse.map_decode
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data)
    {coordinate : (ℝ × ℝ) × W}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox
        (W := W) localInverse.targetRadius) :
    twoPlaneRadialMap data (localInverse.decode coordinate) = coordinate := by
  rw [localInverse.decode_of_mem hcoordinate]
  exact localInverse.map_inverse ⟨coordinate, hcoordinate⟩

theorem TwoPlaneRadialLocalInverse.decode_map
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data)
    (coordinate :
      twoPlaneCoordinateBox (W := W) localInverse.sourceRadius)
    (hcoordinate :
      twoPlaneRadialMap data coordinate ∈
        twoPlaneCoordinateBox (W := W) localInverse.targetRadius) :
    localInverse.decode (twoPlaneRadialMap data coordinate) = coordinate := by
  rw [localInverse.decode_of_mem hcoordinate]
  exact congrArg Subtype.val
    (localInverse.inverse_map coordinate hcoordinate)

theorem TwoPlaneRadialLocalInverse.decode_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data) :
    localInverse.decode 0 = 0 := by
  let sourceZero :
      twoPlaneCoordinateBox (W := W) localInverse.sourceRadius :=
    ⟨0, by
      constructor <;> simpa using localInverse.sourceRadius_pos.le⟩
  have hmapZero :
      twoPlaneRadialMap data sourceZero = 0 := by
    apply Prod.ext
    · exact twoPlaneRadialNormalize_zero data 0
    · rfl
  have htargetZero :
      twoPlaneRadialMap data sourceZero ∈
        twoPlaneCoordinateBox (W := W) localInverse.targetRadius := by
    rw [hmapZero]
    constructor <;> simpa using localInverse.targetRadius_pos.le
  calc
    localInverse.decode 0 =
        localInverse.decode (twoPlaneRadialMap data sourceZero) := by
          rw [hmapZero]
    _ = sourceZero := localInverse.decode_map sourceZero htargetZero
    _ = 0 := rfl

theorem TwoPlaneRadialLocalInverse.decode_mem_source
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data)
    {coordinate : (ℝ × ℝ) × W}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox
        (W := W) localInverse.targetRadius) :
    localInverse.decode coordinate ∈
      twoPlaneCoordinateBox (W := W) localInverse.sourceRadius := by
  rw [localInverse.decode_of_mem hcoordinate]
  exact (localInverse.inverse ⟨coordinate, hcoordinate⟩).property

theorem TwoPlaneRadialLocalInverse.centeredEnergy_decode
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    {data : StraightenedTwoPlaneEnergy W energy}
    (localInverse : TwoPlaneRadialLocalInverse data)
    {coordinate : (ℝ × ℝ) × W}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox
        (W := W) localInverse.targetRadius) :
    twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
        (localInverse.decode coordinate) =
      twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
          (0, coordinate.2) -
        ‖coordinate.1‖ ^ 2 := by
  let source :=
    localInverse.inverse ⟨coordinate, hcoordinate⟩
  have hmap :
      twoPlaneRadialMap data source = coordinate :=
    localInverse.map_inverse ⟨coordinate, hcoordinate⟩
  have hsecond : source.1.2 = coordinate.2 := by
    have := congrArg Prod.snd hmap
    simpa only [twoPlaneRadialMap] using this
  rw [localInverse.decode_of_mem hcoordinate]
  calc
    twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
        source =
      twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
          (0, source.1.2) -
        ‖(twoPlaneRadialMap data source).1‖ ^ 2 :=
      twoPlaneRadialMap_energy data source
        (localInverse.drop_nonneg source)
    _ =
      twoPlaneCenteredEnergy data.contDiffAt_zero data.strictNegativeRays
          (0, coordinate.2) -
        ‖coordinate.1‖ ^ 2 := by
      rw [hmap, hsecond]

noncomputable def TwoPlaneCompositeChart.decode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    (coordinate : (ℝ × ℝ) × split.complement) : V :=
  split.chartMap disk
    (twoPlaneCenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
      (chart.radialInverse.decode coordinate))

noncomputable def TwoPlaneCompositeChart.encode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (_chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    (point : V) : (ℝ × ℝ) × split.complement :=
  twoPlaneRadialMap straight
    (twoPlaneUncenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
      (hlocal.localInverse point))

theorem TwoPlaneCompositeChart.decode_zero
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal) :
    chart.decode 0 = split.chartMap disk 0 := by
  unfold TwoPlaneCompositeChart.decode
  rw [chart.radialInverse.decode_zero]
  rw [twoPlaneCenteredMap_zero straight.contDiffAt_zero
    straight.strictNegativeRays]

theorem TwoPlaneCompositeChart.encode_center
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal) :
    chart.encode (split.chartMap disk 0) = 0 := by
  have hinverse :
      hlocal.localInverse (split.chartMap disk 0) = 0 :=
    hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have huncentered :
      twoPlaneUncenteredMap straight.contDiffAt_zero
          straight.strictNegativeRays 0 = 0 := by
    have hleft :=
      twoPlaneUncenteredMap_leftInverse straight.contDiffAt_zero
        straight.strictNegativeRays 0
    rw [twoPlaneCenteredMap_zero straight.contDiffAt_zero
      straight.strictNegativeRays] at hleft
    exact hleft
  unfold TwoPlaneCompositeChart.encode
  rw [hinverse, huncentered]
  apply Prod.ext
  · exact twoPlaneRadialNormalize_zero straight 0
  · rfl

theorem TwoPlaneCompositeChart.continuousOn_decode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal) :
    ContinuousOn chart.decode
      (twoPlaneCoordinateBox (W := split.complement)
        chart.radialInverse.targetRadius) := by
  let centered :=
    twoPlaneCenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
  have hcentered :
      ContinuousOn
        (centered ∘ chart.radialInverse.decode)
        (twoPlaneCoordinateBox (W := split.complement)
          chart.radialInverse.targetRadius) :=
    chart.centered_source_continuous.comp
      chart.radialInverse.continuousOn_decode
      (fun _ hcoordinate =>
        chart.radialInverse.decode_mem_source hcoordinate)
  have hforward :
      ContinuousOn (split.chartMap disk)
        hlocal.localInverse.target := by
    have hchosen :
        ContinuousOn hlocal.choose hlocal.choose.source :=
      hlocal.choose.contMDiffOn_toFun.continuousOn
    change ContinuousOn (split.chartMap disk) hlocal.choose.source
    exact hchosen.congr hlocal.choose_spec.2
  unfold TwoPlaneCompositeChart.decode
  exact hforward.comp hcentered
    (fun _ hcoordinate =>
      chart.radial_source_chart _
        (chart.radialInverse.decode_mem_source hcoordinate))

theorem TwoPlaneCompositeChart.continuousAt_encode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal) :
    ContinuousAt chart.encode (split.chartMap disk 0) := by
  let uncentered :=
    twoPlaneUncenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
  let coordinateMap : V → (ℝ × ℝ) × split.complement :=
    uncentered ∘ hlocal.localInverse
  have hinverseZero :
      hlocal.localInverse (split.chartMap disk 0) = 0 :=
    hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have huncenteredZero : uncentered 0 = 0 := by
    have hleft :=
      twoPlaneUncenteredMap_leftInverse straight.contDiffAt_zero
        straight.strictNegativeRays 0
    rw [twoPlaneCenteredMap_zero straight.contDiffAt_zero
      straight.strictNegativeRays] at hleft
    exact hleft
  have hcoordinateZero :
      coordinateMap (split.chartMap disk 0) = 0 := by
    dsimp only [coordinateMap, Function.comp_apply]
    rw [hinverseZero, huncenteredZero]
  have hcoordinateContinuous :
      ContinuousAt coordinateMap (split.chartMap disk 0) := by
    have houter :
        ContinuousAt uncentered
          (hlocal.localInverse (split.chartMap disk 0)) := by
      rw [hinverseZero]
      exact
        (twoPlaneUncenteredMap_contDiffAt
          straight.contDiffAt_zero
          straight.strictNegativeRays).continuousAt
    exact houter.comp hlocal.localInverse_contMDiffAt.continuousAt
  have hradial :
      ContinuousAt (twoPlaneRadialMap straight ∘ coordinateMap)
        (split.chartMap disk 0) := by
    have houter :
        ContinuousAt (twoPlaneRadialMap straight)
          (coordinateMap (split.chartMap disk 0)) := by
      rw [hcoordinateZero]
      exact chart.radialInverse.continuousAt_map
    exact houter.comp hcoordinateContinuous
  unfold TwoPlaneCompositeChart.encode
  exact hradial

theorem TwoPlaneCompositeChart.encode_decode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    {coordinate : (ℝ × ℝ) × split.complement}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox
        (W := split.complement)
        chart.radialInverse.targetRadius) :
    chart.encode (chart.decode coordinate) = coordinate := by
  let source :=
    chart.radialInverse.inverse ⟨coordinate, hcoordinate⟩
  have hdecode :
      chart.radialInverse.decode coordinate = source :=
    chart.radialInverse.decode_of_mem hcoordinate
  have hsource :
      chart.radialInverse.decode coordinate ∈
        twoPlaneCoordinateBox (W := split.complement)
          chart.radialInverse.sourceRadius := by
    rw [hdecode]
    exact source.property
  have hchart :
      hlocal.localInverse
          (split.chartMap disk
            (twoPlaneCenteredMap straight.contDiffAt_zero
              straight.strictNegativeRays
              (chart.radialInverse.decode coordinate))) =
        twoPlaneCenteredMap straight.contDiffAt_zero
          straight.strictNegativeRays
          (chart.radialInverse.decode coordinate) :=
    hlocal.localInverse_left_inv
      (chart.radial_source_chart _ hsource)
  unfold TwoPlaneCompositeChart.encode TwoPlaneCompositeChart.decode
  rw [hchart]
  rw [twoPlaneUncenteredMap_leftInverse
    straight.contDiffAt_zero straight.strictNegativeRays]
  exact chart.radialInverse.map_decode hcoordinate

noncomputable def TwoPlaneCompositeChart.source
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal) : Set V :=
  {point |
    point ∈ hlocal.localInverse.source ∧
      let coordinate :=
        twoPlaneUncenteredMap straight.contDiffAt_zero
          straight.strictNegativeRays
          (hlocal.localInverse point)
      coordinate ∈
          twoPlaneCoordinateBox (W := split.complement)
            chart.radialInverse.sourceRadius ∧
        twoPlaneRadialMap straight coordinate ∈
          twoPlaneCoordinateBox (W := split.complement)
            chart.radialInverse.targetRadius}

theorem TwoPlaneCompositeChart.decode_encode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    {point : V} (hpoint : point ∈ chart.source) :
    chart.decode (chart.encode point) = point := by
  let coordinate :=
    twoPlaneUncenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
      (hlocal.localInverse point)
  have hpointChart : point ∈ hlocal.localInverse.source := hpoint.1
  have hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox (W := split.complement)
        chart.radialInverse.sourceRadius := hpoint.2.1
  have htarget :
      twoPlaneRadialMap straight coordinate ∈
        twoPlaneCoordinateBox (W := split.complement)
          chart.radialInverse.targetRadius := hpoint.2.2
  have hdecode :
      chart.radialInverse.decode
          (twoPlaneRadialMap straight coordinate) =
        coordinate :=
    chart.radialInverse.decode_map
      ⟨coordinate, hcoordinate⟩ htarget
  unfold TwoPlaneCompositeChart.decode TwoPlaneCompositeChart.encode
  rw [hdecode]
  rw [twoPlaneUncenteredMap_rightInverse
    straight.contDiffAt_zero straight.strictNegativeRays]
  exact hlocal.localInverse_right_inv hpointChart

theorem TwoPlaneCompositeChart.decode_mem_source
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    {coordinate : (ℝ × ℝ) × split.complement}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox (W := split.complement)
        chart.radialInverse.targetRadius) :
    chart.decode coordinate ∈ chart.source := by
  let radialSource := chart.radialInverse.decode coordinate
  have hradialSource :
      radialSource ∈ twoPlaneCoordinateBox (W := split.complement)
        chart.radialInverse.sourceRadius :=
    chart.radialInverse.decode_mem_source hcoordinate
  let centered :=
    twoPlaneCenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays radialSource
  have hcentered :
      centered ∈ hlocal.localInverse.target :=
    chart.radial_source_chart radialSource hradialSource
  have hpoint :
      chart.decode coordinate =
        split.chartMap disk centered := rfl
  have hpointChart :
      chart.decode coordinate ∈ hlocal.localInverse.source := by
    rw [hpoint, hlocal.choose_spec.2 hcentered]
    exact hlocal.choose.map_source hcentered
  have hinverse :
      hlocal.localInverse (chart.decode coordinate) = centered := by
    rw [hpoint]
    exact hlocal.localInverse_left_inv hcentered
  have huncentered :
      twoPlaneUncenteredMap straight.contDiffAt_zero
          straight.strictNegativeRays
          (hlocal.localInverse (chart.decode coordinate)) =
        radialSource := by
    rw [hinverse]
    exact twoPlaneUncenteredMap_leftInverse
      straight.contDiffAt_zero straight.strictNegativeRays radialSource
  refine ⟨hpointChart, ?_, ?_⟩
  · simpa only [huncentered]
  · rw [huncentered]
    rw [chart.radialInverse.map_decode hcoordinate]
    exact hcoordinate

theorem TwoPlaneCompositeChart.source_mem_nhds
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {straightEnergy : ((ℝ × ℝ) × split.complement) → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement straightEnergy}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal) :
    chart.source ∈ 𝓝 (split.chartMap disk 0) := by
  let uncentered :=
    twoPlaneUncenteredMap straight.contDiffAt_zero
      straight.strictNegativeRays
  let coordinateMap : V → (ℝ × ℝ) × split.complement :=
    uncentered ∘ hlocal.localInverse
  have hinverseZero :
      hlocal.localInverse (split.chartMap disk 0) = 0 :=
    hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have huncenteredZero : uncentered 0 = 0 := by
    have hleft :=
      twoPlaneUncenteredMap_leftInverse straight.contDiffAt_zero
        straight.strictNegativeRays 0
    rw [twoPlaneCenteredMap_zero straight.contDiffAt_zero
      straight.strictNegativeRays] at hleft
    exact hleft
  have hcoordinateZero :
      coordinateMap (split.chartMap disk 0) = 0 := by
    dsimp only [coordinateMap, Function.comp_apply]
    rw [hinverseZero, huncenteredZero]
  have hcoordinateContinuous :
      ContinuousAt coordinateMap (split.chartMap disk 0) := by
    have houter :
        ContinuousAt uncentered
          (hlocal.localInverse (split.chartMap disk 0)) := by
      rw [hinverseZero]
      exact
        (twoPlaneUncenteredMap_contDiffAt
          straight.contDiffAt_zero
          straight.strictNegativeRays).continuousAt
    exact houter.comp hlocal.localInverse_contMDiffAt.continuousAt
  have hchartSource :
      hlocal.localInverse.source ∈
        𝓝 (split.chartMap disk 0) :=
    hlocal.localInverse.open_source.mem_nhds
      hlocal.localInverse_mem_source
  have hsourceBox :
      ∀ᶠ point in 𝓝 (split.chartMap disk 0),
        coordinateMap point ∈
          twoPlaneCoordinateBox (W := split.complement)
            chart.radialInverse.sourceRadius := by
    have hsourceAt :
        twoPlaneCoordinateBox (W := split.complement)
            chart.radialInverse.sourceRadius ∈
          𝓝 (coordinateMap (split.chartMap disk 0)) := by
      rw [hcoordinateZero]
      exact chart.radialInverse.source_mem_nhds
    have hpreimage :=
      hcoordinateContinuous.preimage_mem_nhds
        hsourceAt
    exact hpreimage
  have hradialContinuous :
      ContinuousAt
        (twoPlaneRadialMap straight ∘ coordinateMap)
        (split.chartMap disk 0) := by
    have houter :
        ContinuousAt (twoPlaneRadialMap straight)
          (coordinateMap (split.chartMap disk 0)) := by
      rw [hcoordinateZero]
      exact chart.radialInverse.continuousAt_map
    exact houter.comp hcoordinateContinuous
  have htargetBox :
      ∀ᶠ point in 𝓝 (split.chartMap disk 0),
        twoPlaneRadialMap straight (coordinateMap point) ∈
          twoPlaneCoordinateBox (W := split.complement)
            chart.radialInverse.targetRadius := by
    have hmapZero :
        (twoPlaneRadialMap straight ∘ coordinateMap)
            (split.chartMap disk 0) = 0 := by
      rw [Function.comp_apply, hcoordinateZero]
      apply Prod.ext
      · exact twoPlaneRadialNormalize_zero straight 0
      · rfl
    have htargetAt :
        twoPlaneCoordinateBox (W := split.complement)
            chart.radialInverse.targetRadius ∈
          𝓝 ((twoPlaneRadialMap straight ∘ coordinateMap)
            (split.chartMap disk 0)) := by
      rw [hmapZero]
      exact chart.radialInverse.target_mem_nhds
    exact hradialContinuous.preimage_mem_nhds htargetAt
  filter_upwards [hchartSource, hsourceBox, htargetBox] with
    point hpointChart hpointSource hpointTarget
  exact ⟨hpointChart, hpointSource, hpointTarget⟩

noncomputable def twoPlaneCriticalResidual
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    W → ℝ :=
  fun complement =>
    energy
        (twoPlaneCriticalCenter henergy hnegative complement,
          complement) -
      energy 0

theorem twoPlaneCriticalResidual_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    twoPlaneCriticalResidual henergy hnegative 0 = 0 := by
  simp only [twoPlaneCriticalResidual,
    twoPlaneCriticalCenter_zero henergy hnegative]
  change energy 0 - energy 0 = 0
  ring

theorem twoPlaneCriticalResidual_contDiffAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0) :
    ContDiffAt ℝ 1
      (twoPlaneCriticalResidual henergy hnegative) 0 := by
  have hcritical :
      ContDiffAt ℝ 1
        (fun complement : W =>
          (twoPlaneCriticalCenter henergy hnegative complement,
            complement)) 0 :=
    (twoPlaneCriticalCenter_contDiffAt henergy hnegative).prodMk
      contDiffAt_id
  have hcriticalZero :
      (twoPlaneCriticalCenter henergy hnegative 0, (0 : W)) =
        (0 : (ℝ × ℝ) × W) := by
    rw [twoPlaneCriticalCenter_zero henergy hnegative]
    rfl
  have houter : ContDiffAt ℝ 1 energy
      (twoPlaneCriticalCenter henergy hnegative 0, (0 : W)) := by
    rw [hcriticalZero]
    exact henergy.of_le (by norm_num)
  have hcomposition :=
    ContDiffAt.comp
      (f := fun complement : W =>
        (twoPlaneCriticalCenter henergy hnegative complement,
          complement))
      (g := energy) 0 houter hcritical
  have hconstant :
      ContDiffAt ℝ 1 (fun _ : W => energy 0) 0 :=
    contDiffAt_const
  have hresult := hcomposition.sub hconstant
  change ContDiffAt ℝ 1
    (fun complement : W =>
      energy
          (twoPlaneCriticalCenter henergy hnegative complement,
            complement) -
        energy 0) 0
  exact hresult

theorem twoPlaneCenteredEnergy_zeroPlane
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W]
    {energy : ((ℝ × ℝ) × W) → ℝ}
    (henergy : ContDiffAt ℝ 2 energy 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter : ℝ =>
                energy
                  ((parameter * coefficients.1,
                      parameter * coefficients.2), 0)))
            0 < 0)
    (complement : W) :
    twoPlaneCenteredEnergy henergy hnegative (0, complement) =
      energy 0 + twoPlaneCriticalResidual henergy hnegative complement := by
  simp only [twoPlaneCenteredEnergy, Function.comp_apply,
    twoPlaneCriticalResidual]
  have hcentered :
      twoPlaneCenteredMap henergy hnegative (0, complement) =
        (twoPlaneCriticalCenter henergy hnegative complement, complement) := by
    change
      ((0 : ℝ × ℝ) +
          twoPlaneCriticalCenter henergy hnegative complement,
        complement) =
        (twoPlaneCriticalCenter henergy hnegative complement, complement)
    rw [zero_add]
  rw [hcentered]
  ring

theorem TwoPlaneCompositeChart.energy_decode
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {energy : V → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement
        (split.chartEnergy disk energy)}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    {coordinate : (ℝ × ℝ) × split.complement}
    (hcoordinate :
      coordinate ∈ twoPlaneCoordinateBox (W := split.complement)
        chart.radialInverse.targetRadius) :
    energy (chart.decode coordinate) =
      energy (split.chartMap disk 0) +
        twoPlaneCriticalResidual straight.contDiffAt_zero
          straight.strictNegativeRays coordinate.2 -
        ‖coordinate.1‖ ^ 2 := by
  calc
    energy (chart.decode coordinate) =
        split.chartEnergy disk energy
          (twoPlaneCenteredMap straight.contDiffAt_zero
            straight.strictNegativeRays
            (chart.radialInverse.decode coordinate)) := rfl
    _ =
        twoPlaneCenteredEnergy straight.contDiffAt_zero
            straight.strictNegativeRays
            (chart.radialInverse.decode coordinate) := rfl
    _ =
        twoPlaneCenteredEnergy straight.contDiffAt_zero
            straight.strictNegativeRays (0, coordinate.2) -
          ‖coordinate.1‖ ^ 2 :=
      chart.radialInverse.centeredEnergy_decode hcoordinate
    _ =
        split.chartEnergy disk energy 0 +
          twoPlaneCriticalResidual straight.contDiffAt_zero
            straight.strictNegativeRays coordinate.2 -
          ‖coordinate.1‖ ^ 2 := by
      rw [twoPlaneCenteredEnergy_zeroPlane]
    _ =
        energy (split.chartMap disk 0) +
          twoPlaneCriticalResidual straight.contDiffAt_zero
            straight.strictNegativeRays coordinate.2 -
          ‖coordinate.1‖ ^ 2 := rfl

theorem InjectivePlaneSplit.straightenedTwoPlaneEnergy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    (split : InjectivePlaneSplit V plane)
    (disk : ℝ × ℝ → V) (energy : V → ℝ) {center : V}
    (hdisk : ContDiffAt ℝ 2 disk (0, 0))
    (hdiskZero : disk (0, 0) = center)
    (henergy : ContDiffAt ℝ 2 energy center)
    (hstationary : fderiv ℝ energy center = 0)
    (hnegative :
      ∀ coefficients : ℝ × ℝ, coefficients ≠ (0, 0) →
        deriv
            (deriv
              (fun parameter =>
                energy (disk
                  (parameter * coefficients.1,
                    parameter * coefficients.2))))
            0 < 0) :
    StraightenedTwoPlaneEnergy split.complement
      (split.chartEnergy disk energy) := by
  have hchartZero : split.chartMap disk 0 = center := by
    calc
      split.chartMap disk 0 =
          disk (0, 0) + split.split.symm (0, 0) := rfl
      _ = disk (0, 0) + 0 := by
        change disk (0, 0) + split.split.symm 0 =
          disk (0, 0) + 0
        rw [map_zero]
      _ = center := by rw [add_zero, hdiskZero]
  have hchart :=
    split.chartMap_contDiffAt disk hdisk
  have hchartEnergy :
      ContDiffAt ℝ 2 (split.chartEnergy disk energy) 0 := by
    have houter := henergy
    rw [← hchartZero] at houter
    exact houter.comp 0 hchart
  refine ⟨hchartEnergy, ?_, ?_⟩
  · have houterDeriv :
        HasFDerivAt energy (0 : V →L[ℝ] ℝ) center := by
      exact
        (henergy.differentiableAt (by norm_num)).hasFDerivAt.congr_fderiv
          hstationary
    have houterDerivAtChart :
        HasFDerivAt energy (0 : V →L[ℝ] ℝ)
          (split.chartMap disk 0) := by
      rw [hchartZero]
      exact houterDeriv
    have hcomposed :=
      houterDerivAtChart.comp 0
        (hchart.differentiableAt (by norm_num)).hasFDerivAt
    have hfunction :
        energy ∘ split.chartMap disk =
          split.chartEnergy disk energy := rfl
    rw [hfunction] at hcomposed
    exact hcomposed.fderiv
  · intro coefficients hcoefficients
    have hfunction :
        (fun parameter =>
          split.chartEnergy disk energy
            ((parameter * coefficients.1,
                parameter * coefficients.2), 0)) =
          (fun parameter =>
            energy (disk
              (parameter * coefficients.1,
                parameter * coefficients.2))) := by
      funext parameter
      change
        energy
            (disk
                (parameter * coefficients.1,
                  parameter * coefficients.2) +
              split.split.symm 0) =
          energy
            (disk
              (parameter * coefficients.1,
                parameter * coefficients.2))
      rw [map_zero, add_zero]
    rw [hfunction]
    exact hnegative coefficients hcoefficients

namespace AbstractMountainPass.OneParameterFamily

variable {X W : Type*}
  [PseudoMetricSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure TwoPlaneMorseNormalForm
    (compactSet : Set X) (energy : X → ℝ)
    (level : ℝ) (center : X) (disk : ℝ × ℝ → X) where
  encode : X → (ℝ × ℝ) × W
  decode : ((ℝ × ℝ) × W) → X
  residual : W → ℝ
  source : Set X
  coordinateRadius : ℝ
  coordinateRadius_pos : 0 < coordinateRadius
  source_mem : source ∈ 𝓝 center
  encode_center : encode center = 0
  continuous_encode : ContinuousAt encode center
  continuous_decode :
    ContinuousOn decode (Metric.closedBall 0 coordinateRadius)
  continuous_decode_at : ContinuousAt decode 0
  decode_zero : decode 0 = center
  decode_encode : Set.EqOn (decode ∘ encode) id source
  decode_mem_source :
    ∀ coordinate ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) coordinateRadius,
      decode coordinate ∈ source
  encode_decode :
    ∀ coordinate ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) coordinateRadius,
      encode (decode coordinate) = coordinate
  decode_mem :
    ∀ coordinate ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) coordinateRadius,
      decode coordinate ∈ compactSet
  residual_zero : residual 0 = 0
  continuous_residual : ContinuousAt residual 0
  energy_decode :
    ∀ coordinate ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) coordinateRadius,
      energy (decode coordinate) =
        level + residual coordinate.2 - ‖coordinate.1‖ ^ 2
  disk_decode :
    ∀ coefficients, ‖coefficients‖ ≤ coordinateRadius →
      disk coefficients = decode (coefficients, 0)

noncomputable def TwoPlaneMorseNormalForm.restrictRadius
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {center : X} {disk : ℝ × ℝ → X}
    (normalForm :
      TwoPlaneMorseNormalForm (W := W)
        compactSet energy level center disk)
    (radius : ℝ) (hradius : 0 < radius)
    (hradius_le : radius ≤ normalForm.coordinateRadius) :
    TwoPlaneMorseNormalForm (W := W)
      compactSet energy level center disk where
  encode := normalForm.encode
  decode := normalForm.decode
  residual := normalForm.residual
  source :=
    normalForm.source ∩
      normalForm.encode ⁻¹'
        Metric.closedBall (0 : (ℝ × ℝ) × W) radius
  coordinateRadius := radius
  coordinateRadius_pos := hradius
  source_mem := by
    apply inter_mem normalForm.source_mem
    apply normalForm.continuous_encode.preimage_mem_nhds
    rw [normalForm.encode_center]
    exact Metric.closedBall_mem_nhds 0 hradius
  encode_center := normalForm.encode_center
  continuous_encode := normalForm.continuous_encode
  continuous_decode :=
    normalForm.continuous_decode.mono
      (Metric.closedBall_subset_closedBall hradius_le)
  continuous_decode_at := normalForm.continuous_decode_at
  decode_zero := normalForm.decode_zero
  decode_encode := fun point hpoint =>
    normalForm.decode_encode hpoint.1
  decode_mem_source := by
    intro coordinate hcoordinate
    refine ⟨normalForm.decode_mem_source coordinate
      (Metric.closedBall_subset_closedBall hradius_le hcoordinate), ?_⟩
    change normalForm.encode (normalForm.decode coordinate) ∈
      Metric.closedBall (0 : (ℝ × ℝ) × W) radius
    rw [normalForm.encode_decode coordinate
      (Metric.closedBall_subset_closedBall hradius_le hcoordinate)]
    exact hcoordinate
  encode_decode := by
    intro coordinate hcoordinate
    exact normalForm.encode_decode coordinate
      (Metric.closedBall_subset_closedBall hradius_le hcoordinate)
  decode_mem := by
    intro coordinate hcoordinate
    exact normalForm.decode_mem coordinate
      (Metric.closedBall_subset_closedBall hradius_le hcoordinate)
  residual_zero := normalForm.residual_zero
  continuous_residual := normalForm.continuous_residual
  energy_decode := by
    intro coordinate hcoordinate
    exact normalForm.energy_decode coordinate
      (Metric.closedBall_subset_closedBall hradius_le hcoordinate)
  disk_decode := by
    intro coefficients hcoefficients
    exact normalForm.disk_decode coefficients
      (hcoefficients.trans hradius_le)

theorem TwoPlaneCompositeChart.toMorseNormalForm
    {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    {plane : (ℝ × ℝ) →L[ℝ] V}
    {split : InjectivePlaneSplit V plane}
    {disk : ℝ × ℝ → V}
    {energy : V → ℝ}
    {straight :
      StraightenedTwoPlaneEnergy split.complement
        (split.chartEnergy disk energy)}
    {hlocal :
      IsLocalDiffeomorphAt
        𝓘(ℝ, (ℝ × ℝ) × split.complement) 𝓘(ℝ, V) 2
        (split.chartMap disk) 0}
    (chart :
      TwoPlaneCompositeChart split disk straight hlocal)
    {compactSet : Set V}
    (hcompactSet : compactSet ∈ 𝓝 (split.chartMap disk 0)) :
    Nonempty
      (TwoPlaneMorseNormalForm (W := split.complement)
        compactSet energy (energy (split.chartMap disk 0))
        (split.chartMap disk 0)
        (fun coefficients => chart.decode (coefficients, 0))) := by
  let targetSet :=
    twoPlaneCoordinateBox (W := split.complement)
      chart.radialInverse.targetRadius
  have hdecodeContinuous : ContinuousAt chart.decode 0 :=
    chart.continuousOn_decode.continuousAt
      chart.radialInverse.target_mem_nhds
  have hcompactAtDecode :
      compactSet ∈ 𝓝 (chart.decode 0) := by
    rw [chart.decode_zero]
    exact hcompactSet
  have hdecodeCompact :
      chart.decode ⁻¹' compactSet ∈
        𝓝 (0 : (ℝ × ℝ) × split.complement) :=
    hdecodeContinuous.preimage_mem_nhds hcompactAtDecode
  have hcoordinateNeighborhood :
      targetSet ∩ chart.decode ⁻¹' compactSet ∈
        𝓝 (0 : (ℝ × ℝ) × split.complement) :=
    inter_mem chart.radialInverse.target_mem_nhds hdecodeCompact
  rw [Metric.mem_nhds_iff] at hcoordinateNeighborhood
  obtain ⟨radius, hradius, hradiusSubset⟩ :=
    hcoordinateNeighborhood
  let coordinateRadius := radius / 2
  have hcoordinateRadius : 0 < coordinateRadius :=
    div_pos hradius (by norm_num)
  have hcoordinateSubset :
      Metric.closedBall
          (0 : (ℝ × ℝ) × split.complement) coordinateRadius ⊆
        targetSet ∩ chart.decode ⁻¹' compactSet := by
    exact
      (Metric.closedBall_subset_ball
        (by
          dsimp only [coordinateRadius]
          linarith)).trans hradiusSubset
  let source := chart.source ∩ compactSet
  refine ⟨{
    encode := chart.encode
    decode := chart.decode
    residual :=
      twoPlaneCriticalResidual straight.contDiffAt_zero
        straight.strictNegativeRays
    source := source
    coordinateRadius := coordinateRadius
    coordinateRadius_pos := hcoordinateRadius
    source_mem := inter_mem chart.source_mem_nhds hcompactSet
    encode_center := chart.encode_center
    continuous_encode := chart.continuousAt_encode
    continuous_decode := ?_
    continuous_decode_at := hdecodeContinuous
    decode_zero := chart.decode_zero
    decode_encode := ?_
    decode_mem_source := ?_
    encode_decode := ?_
    decode_mem := ?_
    residual_zero :=
      twoPlaneCriticalResidual_zero straight.contDiffAt_zero
        straight.strictNegativeRays
    continuous_residual :=
      (twoPlaneCriticalResidual_contDiffAt straight.contDiffAt_zero
        straight.strictNegativeRays).continuousAt
    energy_decode := ?_
    disk_decode := ?_ }⟩
  · exact chart.continuousOn_decode.mono
      (fun coordinate hcoordinate =>
        (hcoordinateSubset hcoordinate).1)
  · intro point hpoint
    exact chart.decode_encode hpoint.1
  · intro coordinate hcoordinate
    have hsmall := hcoordinateSubset hcoordinate
    exact ⟨chart.decode_mem_source hsmall.1, hsmall.2⟩
  · intro coordinate hcoordinate
    exact chart.encode_decode (hcoordinateSubset hcoordinate).1
  · intro coordinate hcoordinate
    exact (hcoordinateSubset hcoordinate).2
  · intro coordinate hcoordinate
    exact chart.energy_decode (hcoordinateSubset hcoordinate).1
  · intro coefficients _hcoefficients
    rfl

theorem norm_le_norm_segment_radial
    (vector : ℝ × ℝ) (radius : ℝ)
    (hvector : vector ≠ 0) (hradius : ‖vector‖ ≤ radius)
    (time : unitInterval) :
    ‖vector‖ ≤
      ‖Path.segment vector ((radius / ‖vector‖) • vector) time‖ := by
  have hnorm : 0 < ‖vector‖ := norm_pos_iff.mpr hvector
  let factor : ℝ :=
    1 + (time : ℝ) * (radius / ‖vector‖ - 1)
  have hfactor : 1 ≤ factor := by
    dsimp only [factor]
    have hquotient : 1 ≤ radius / ‖vector‖ :=
      (le_div_iff₀ hnorm).2 (by simpa using hradius)
    nlinarith [unitInterval.nonneg time]
  have hline :
      Path.segment vector ((radius / ‖vector‖) • vector) time =
        factor • vector := by
    rw [Path.segment_apply, AffineMap.lineMap_apply]
    ext <;> dsimp [factor] <;> ring
  rw [hline, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (le_trans zero_le_one hfactor)]
  nlinarith

theorem segment_mem_closedBall_of_mem
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {first last : V} {radius : ℝ}
    (hfirst : first ∈ Metric.closedBall 0 radius)
    (hlast : last ∈ Metric.closedBall 0 radius)
    (time : unitInterval) :
    Path.segment first last time ∈ Metric.closedBall 0 radius := by
  apply (convex_closedBall (0 : V) radius).segment_subset hfirst hlast
  rw [← Path.range_segment]
  exact ⟨time, rfl⟩

theorem segment_mem_ball_of_mem
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {first last : V} {radius : ℝ}
    (hfirst : first ∈ Metric.ball 0 radius)
    (hlast : last ∈ Metric.ball 0 radius)
    (time : unitInterval) :
    Path.segment first last time ∈ Metric.ball 0 radius := by
  apply (convex_ball (0 : V) radius).segment_subset hfirst hlast
  rw [← Path.range_segment]
  exact ⟨time, rfl⟩

@[simp]
theorem segment_prod_same_second
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (first last : ℝ × ℝ) (value : V) (time : unitInterval) :
    (Path.segment (first, value) (last, value) time).2 = value := by
  simp [Path.segment_apply, AffineMap.lineMap_apply]

@[simp]
theorem segment_prod_same_first
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (value : ℝ × ℝ) (first last : V) (time : unitInterval) :
    (Path.segment (value, first) (value, last) time).1 = value := by
  simp [Path.segment_apply, AffineMap.lineMap_apply]

@[simp]
theorem segment_prod_same_second_first
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (first last : ℝ × ℝ) (value : V) (time : unitInterval) :
    (Path.segment (first, value) (last, value) time).1 =
      Path.segment first last time := by
  simp [Path.segment_apply, AffineMap.lineMap_apply]

structure TwoPlaneMorseAccessRadii
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {center : X} {disk : ℝ × ℝ → X}
    (normalForm :
      TwoPlaneMorseNormalForm (W := W)
        compactSet energy level center disk)
    (neighborhood : Set X) where
  radius : ℝ
  transverseRadius : ℝ
  radius_pos : 0 < radius
  transverseRadius_pos : 0 < transverseRadius
  transverseRadius_lt_radius : transverseRadius < radius
  radius_lt_coordinateRadius :
    radius < normalForm.coordinateRadius
  decode_closedBall_subset :
    normalForm.decode '' Metric.closedBall
      (0 : (ℝ × ℝ) × W) radius ⊆ neighborhood
  residual_bound :
    ∀ transverse, ‖transverse‖ < transverseRadius →
      |normalForm.residual transverse| < radius ^ 2 / 2

omit [NormedSpace ℝ W] in
theorem TwoPlaneMorseNormalForm.exists_accessRadii
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {center : X} {disk : ℝ × ℝ → X}
    (normalForm :
      TwoPlaneMorseNormalForm (W := W)
        compactSet energy level center disk)
    {neighborhood : Set X} (hneighborhood : neighborhood ∈ 𝓝 center) :
    Nonempty (TwoPlaneMorseAccessRadii normalForm neighborhood) := by
  have hdecodeNeighborhood :
      normalForm.decode ⁻¹' neighborhood ∈
        𝓝 (0 : (ℝ × ℝ) × W) := by
    apply normalForm.continuous_decode_at.preimage_mem_nhds
    simpa only [normalForm.decode_zero] using hneighborhood
  obtain ⟨decodeRadius, hdecodeRadius, hdecodeBall⟩ :=
    Metric.mem_nhds_iff.mp hdecodeNeighborhood
  let radius :=
    min decodeRadius normalForm.coordinateRadius / 4
  have hminRadius :
      0 < min decodeRadius normalForm.coordinateRadius :=
    lt_min hdecodeRadius normalForm.coordinateRadius_pos
  have hradius : 0 < radius := by
    dsimp only [radius]
    positivity
  have hradiusDecode : radius < decodeRadius := by
    dsimp only [radius]
    have hle := min_le_left decodeRadius normalForm.coordinateRadius
    linarith
  have hradiusCoordinate :
      radius < normalForm.coordinateRadius := by
    dsimp only [radius]
    have hle := min_le_right decodeRadius normalForm.coordinateRadius
    linarith
  have hresidualNear :
      ∀ᶠ transverse in 𝓝 (0 : W),
        |normalForm.residual transverse| < radius ^ 2 / 2 := by
    have hcontinuous :
        ContinuousAt
          (fun transverse : W => |normalForm.residual transverse|) 0 :=
      continuous_abs.continuousAt.comp normalForm.continuous_residual
    apply hcontinuous.eventually_lt continuousAt_const
    rw [normalForm.residual_zero, abs_zero]
    positivity
  obtain ⟨residualRadius, hresidualRadius, hresidualBall⟩ :=
    Metric.eventually_nhds_iff.mp hresidualNear
  let transverseRadius := min radius residualRadius / 2
  have hminTransverse : 0 < min radius residualRadius :=
    lt_min hradius hresidualRadius
  have htransverse : 0 < transverseRadius := by
    dsimp only [transverseRadius]
    positivity
  have htransverseRadius : transverseRadius < radius := by
    dsimp only [transverseRadius]
    have hle := min_le_left radius residualRadius
    linarith
  refine ⟨{
    radius := radius
    transverseRadius := transverseRadius
    radius_pos := hradius
    transverseRadius_pos := htransverse
    transverseRadius_lt_radius := htransverseRadius
    radius_lt_coordinateRadius := hradiusCoordinate
    decode_closedBall_subset := ?_
    residual_bound := ?_ }⟩
  · rintro point ⟨coordinate, hcoordinate, rfl⟩
    apply hdecodeBall
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hcoordinate
    exact hcoordinate.trans_lt hradiusDecode
  · intro transverse htransverse'
    apply hresidualBall
    rw [dist_zero_right]
    exact htransverse'.trans_le (by
      dsimp only [transverseRadius]
      exact (div_le_self (le_min hradius.le hresidualRadius.le)
        (by norm_num)).trans (min_le_right radius residualRadius))

theorem TwoPlaneMorseNormalForm.strictLowerDiskAccessAt
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {center : X} {disk : ℝ × ℝ → X}
    (normalForm :
      TwoPlaneMorseNormalForm (W := W)
        compactSet energy level center disk) :
    StrictLowerDiskAccessAt compactSet energy level center disk := by
  intro neighborhood hneighborhood
  let radii :=
    Classical.choice (normalForm.exists_accessRadii hneighborhood)
  let inner : Set X :=
    normalForm.source ∩
      normalForm.encode ⁻¹'
        Metric.ball (0 : (ℝ × ℝ) × W) radii.transverseRadius
  have hinner : inner ∈ 𝓝 center := by
    apply Filter.inter_mem normalForm.source_mem
    apply normalForm.continuous_encode.preimage_mem_nhds
    rw [normalForm.encode_center]
    exact Metric.ball_mem_nhds 0 radii.transverseRadius_pos
  have hinnerSubset : inner ⊆ neighborhood := by
    intro point hpoint
    let coordinate := normalForm.encode point
    have hcoordinateBall :
        coordinate ∈ Metric.ball
          (0 : (ℝ × ℝ) × W) radii.transverseRadius :=
      hpoint.2
    have hcoordinateClosed :
        coordinate ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) radii.radius := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hcoordinateBall
      exact hcoordinateBall.le.trans radii.transverseRadius_lt_radius.le
    have hdecode : normalForm.decode coordinate = point :=
      normalForm.decode_encode hpoint.1
    rw [← hdecode]
    exact radii.decode_closedBall_subset
      ⟨coordinate, hcoordinateClosed, rfl⟩
  have hboundary :
      disk '' Metric.sphere (0 : ℝ × ℝ) radii.radius ⊆
        neighborhood ∩ strictLowerSet compactSet energy level := by
    rintro point ⟨coefficients, hcoefficients, rfl⟩
    have hcoefficientsNorm : ‖coefficients‖ = radii.radius := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hcoefficients
    let coordinate : (ℝ × ℝ) × W := (coefficients, 0)
    have hcoordinateNorm : ‖coordinate‖ = radii.radius := by
      simp only [coordinate, Prod.norm_def, norm_zero, max_eq_left,
        hcoefficientsNorm, radii.radius_pos.le]
    have hcoordinateClosed :
        coordinate ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) radii.radius := by
      rw [Metric.mem_closedBall, dist_zero_right, hcoordinateNorm]
    have hcoordinateDomain :
        coordinate ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius := by
      rw [Metric.mem_closedBall, dist_zero_right, hcoordinateNorm]
      exact radii.radius_lt_coordinateRadius.le
    have hdisk :
        disk coefficients = normalForm.decode coordinate :=
      normalForm.disk_decode coefficients
        (hcoefficientsNorm.le.trans radii.radius_lt_coordinateRadius.le)
    constructor
    · rw [hdisk]
      exact radii.decode_closedBall_subset
        ⟨coordinate, hcoordinateClosed, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [hdisk]
        exact normalForm.decode_mem coordinate hcoordinateDomain
      · change energy (disk coefficients) < level
        rw [hdisk, normalForm.energy_decode coordinate hcoordinateDomain]
        simp only [coordinate, normalForm.residual_zero,
          hcoefficientsNorm]
        nlinarith [radii.radius_pos]
  have hinnerLower :
      (inner ∩ strictLowerSet compactSet energy level).Nonempty := by
    let coefficient : ℝ × ℝ := (radii.transverseRadius / 2, 0)
    let coordinate : (ℝ × ℝ) × W := (coefficient, 0)
    let point := normalForm.decode coordinate
    have hhalfTransverse :
        0 < radii.transverseRadius / 2 :=
      half_pos radii.transverseRadius_pos
    have hcoefficientNorm :
        ‖coefficient‖ = radii.transverseRadius / 2 := by
      rw [show coefficient = (radii.transverseRadius / 2, 0) by rfl,
        Prod.norm_def, Real.norm_eq_abs,
        abs_of_pos hhalfTransverse,
        norm_zero]
      exact max_eq_left hhalfTransverse.le
    have hcoordinateNorm :
        ‖coordinate‖ = radii.transverseRadius / 2 := by
      rw [show coordinate = (coefficient, 0) by rfl,
        Prod.norm_def, hcoefficientNorm, norm_zero]
      exact max_eq_left hhalfTransverse.le
    have hcoordinateBall :
        coordinate ∈ Metric.ball
          (0 : (ℝ × ℝ) × W) radii.transverseRadius := by
      rw [Metric.mem_ball, dist_zero_right, hcoordinateNorm]
      linarith [radii.transverseRadius_pos]
    have hcoordinateDomain :
        coordinate ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius := by
      rw [Metric.mem_closedBall, dist_zero_right, hcoordinateNorm]
      calc
        radii.transverseRadius / 2 ≤ radii.transverseRadius := by
          linarith [radii.transverseRadius_pos]
        _ ≤ radii.radius := radii.transverseRadius_lt_radius.le
        _ ≤ normalForm.coordinateRadius :=
          radii.radius_lt_coordinateRadius.le
    refine ⟨point, ⟨?_, ?_⟩, ?_⟩
    · exact normalForm.decode_mem_source coordinate hcoordinateDomain
    · change normalForm.encode point ∈
        Metric.ball (0 : (ℝ × ℝ) × W) radii.transverseRadius
      simpa only [point,
        normalForm.encode_decode coordinate hcoordinateDomain] using
        hcoordinateBall
    · refine ⟨normalForm.decode_mem coordinate hcoordinateDomain, ?_⟩
      change energy point < level
      dsimp only [point]
      rw [normalForm.energy_decode coordinate hcoordinateDomain]
      simp only [coordinate, normalForm.residual_zero, hcoefficientNorm]
      nlinarith [radii.transverseRadius_pos]
  refine ⟨radii.radius, radii.radius_pos, hboundary,
    inner, hinner, hinnerSubset, hinnerLower, ?_⟩
  intro nearby hnearby hnearbyLower
  let coordinate := normalForm.encode nearby
  let negative := coordinate.1
  let transverse := coordinate.2
  have hcoordinateBall :
      coordinate ∈ Metric.ball
        (0 : (ℝ × ℝ) × W) radii.transverseRadius :=
    hnearby.2
  have hcoordinateNorm :
      ‖coordinate‖ < radii.transverseRadius := by
    simpa only [Metric.mem_ball, dist_zero_right] using hcoordinateBall
  have hnegativeNorm :
      ‖negative‖ < radii.transverseRadius := by
    calc
      ‖negative‖ ≤ ‖coordinate‖ := by
        simp only [coordinate, negative, Prod.norm_def]
        exact le_max_left _ _
      _ < radii.transverseRadius := hcoordinateNorm
  have htransverseNorm :
      ‖transverse‖ < radii.transverseRadius := by
    calc
      ‖transverse‖ ≤ ‖coordinate‖ := by
        simp only [coordinate, transverse, Prod.norm_def]
        exact le_max_right _ _
      _ < radii.transverseRadius := hcoordinateNorm
  have hcoordinateDomain :
      coordinate ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hcoordinateNorm.le.trans
      (radii.transverseRadius_lt_radius.le.trans
        radii.radius_lt_coordinateRadius.le)
  have hdecode : normalForm.decode coordinate = nearby :=
    normalForm.decode_encode hnearby.1
  have hresidualStart :
      normalForm.residual transverse < ‖negative‖ ^ 2 := by
    have henergy := hnearbyLower.2
    change energy nearby < level at henergy
    rw [← hdecode,
      normalForm.energy_decode coordinate hcoordinateDomain] at henergy
    dsimp only [coordinate, negative, transverse]
    dsimp only [coordinate, negative, transverse] at henergy
    linarith
  let coefficients : ℝ × ℝ :=
    if hzero : negative = 0 then (radii.radius, 0)
    else (radii.radius / ‖negative‖) • negative
  have hcoefficientsNorm : ‖coefficients‖ = radii.radius := by
    by_cases hzero : negative = 0
    · rw [show coefficients = (radii.radius, 0) by
          simp only [coefficients, dif_pos hzero],
        Prod.norm_def, Real.norm_eq_abs,
        abs_of_pos radii.radius_pos, norm_zero]
      exact max_eq_left radii.radius_pos.le
    · have hnorm : 0 < ‖negative‖ := norm_pos_iff.mpr hzero
      simp only [coefficients, dif_neg hzero, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg radii.radius_pos.le hnorm.le)]
      field_simp
  let radialTarget : (ℝ × ℝ) × W := (coefficients, transverse)
  have hradialTargetNorm : ‖radialTarget‖ = radii.radius := by
    simp only [radialTarget, Prod.norm_def, hcoefficientsNorm]
    exact max_eq_left (htransverseNorm.le.trans
      radii.transverseRadius_lt_radius.le)
  have hcoordinateRadius :
      coordinate ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) radii.radius := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hcoordinateNorm.le.trans
      radii.transverseRadius_lt_radius.le
  have hradialTargetRadius :
      radialTarget ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) radii.radius := by
    rw [Metric.mem_closedBall, dist_zero_right, hradialTargetNorm]
  let radialCoordinatePath : Path coordinate radialTarget :=
    Path.segment coordinate radialTarget
  have hradialCoordinateRange :
      Set.range radialCoordinatePath ⊆
        Metric.closedBall (0 : (ℝ × ℝ) × W) radii.radius := by
    intro point hpoint
    obtain ⟨time, rfl⟩ := hpoint
    exact segment_mem_closedBall_of_mem
      hcoordinateRadius hradialTargetRadius time
  have hradialCoordinateRangeDomain :
      Set.range radialCoordinatePath ⊆
        Metric.closedBall
          (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius := by
    intro point hpoint
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpointRadius := hradialCoordinateRange hpoint
    rw [Metric.mem_closedBall, dist_zero_right] at hpointRadius
    exact hpointRadius.trans radii.radius_lt_coordinateRadius.le
  let radialPath :
      Path (normalForm.decode coordinate)
        (normalForm.decode radialTarget) :=
    radialCoordinatePath.map'
      (normalForm.continuous_decode.mono hradialCoordinateRangeDomain)
  have hradialPathMem :
      ∀ time, radialPath time ∈
        neighborhood ∩ strictLowerSet compactSet energy level := by
    intro time
    let current := radialCoordinatePath time
    have hcurrentRadius :
        current ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) radii.radius :=
      hradialCoordinateRange ⟨time, rfl⟩
    have hcurrentDomain :
        current ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius :=
      hradialCoordinateRangeDomain ⟨time, rfl⟩
    have hcurrentSecond : current.2 = transverse := by
      exact segment_prod_same_second
        coordinate.1 coefficients transverse time
    have henergyCurrent :
        energy (normalForm.decode current) < level := by
      rw [normalForm.energy_decode current hcurrentDomain, hcurrentSecond]
      by_cases hzero : negative = 0
      · have hresidualNegative :
            normalForm.residual transverse < 0 := by
          simpa [hzero] using hresidualStart
        nlinarith [sq_nonneg ‖current.1‖]
      · have hradialFirst :
            current.1 =
              Path.segment negative
                ((radii.radius / ‖negative‖) • negative) time := by
          have hcoordinatePair :
              coordinate = (negative, transverse) :=
            (Prod.eta coordinate).symm
          have hcoefficients :
              coefficients =
                (radii.radius / ‖negative‖) • negative := by
            simp only [coefficients, dif_neg hzero]
          have htarget :
              radialTarget =
                ((radii.radius / ‖negative‖) • negative,
                  transverse) := by
            rw [show radialTarget = (coefficients, transverse) by rfl,
              hcoefficients]
          change (Path.segment coordinate radialTarget time).1 =
            Path.segment negative
              ((radii.radius / ‖negative‖) • negative) time
          rw [hcoordinatePair, htarget]
          exact segment_prod_same_second_first
            negative ((radii.radius / ‖negative‖) • negative)
              transverse time
        have hnegativeLe : ‖negative‖ ≤ radii.radius :=
          hnegativeNorm.le.trans
            radii.transverseRadius_lt_radius.le
        have hnormCurrent : ‖negative‖ ≤ ‖current.1‖ := by
          rw [hradialFirst]
          exact norm_le_norm_segment_radial
            negative radii.radius hzero hnegativeLe time
        nlinarith [hresidualStart, sq_nonneg ‖negative‖,
          sq_nonneg ‖current.1‖,
          mul_self_le_mul_self (norm_nonneg negative) hnormCurrent]
    refine ⟨?_, normalForm.decode_mem current hcurrentDomain,
      henergyCurrent⟩
    exact radii.decode_closedBall_subset
      ⟨current, hcurrentRadius, rfl⟩
  let transverseTarget : (ℝ × ℝ) × W := (coefficients, 0)
  have htransverseTargetNorm :
      ‖transverseTarget‖ = radii.radius := by
    simp only [transverseTarget, Prod.norm_def, hcoefficientsNorm,
      norm_zero, max_eq_left, radii.radius_pos.le]
  have htransverseTargetRadius :
      transverseTarget ∈ Metric.closedBall
        (0 : (ℝ × ℝ) × W) radii.radius := by
    rw [Metric.mem_closedBall, dist_zero_right, htransverseTargetNorm]
  let transverseCoordinatePath :
      Path radialTarget transverseTarget :=
    Path.segment radialTarget transverseTarget
  have htransverseCoordinateRange :
      Set.range transverseCoordinatePath ⊆
        Metric.closedBall (0 : (ℝ × ℝ) × W) radii.radius := by
    intro point hpoint
    obtain ⟨time, rfl⟩ := hpoint
    exact segment_mem_closedBall_of_mem
      hradialTargetRadius htransverseTargetRadius time
  have htransverseCoordinateRangeDomain :
      Set.range transverseCoordinatePath ⊆
        Metric.closedBall
          (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius := by
    intro point hpoint
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpointRadius := htransverseCoordinateRange hpoint
    rw [Metric.mem_closedBall, dist_zero_right] at hpointRadius
    exact hpointRadius.trans radii.radius_lt_coordinateRadius.le
  let transversePath :
      Path (normalForm.decode radialTarget)
        (normalForm.decode transverseTarget) :=
    transverseCoordinatePath.map'
      (normalForm.continuous_decode.mono
        htransverseCoordinateRangeDomain)
  have htransversePathMem :
      ∀ time, transversePath time ∈
        neighborhood ∩ strictLowerSet compactSet energy level := by
    intro time
    let current := transverseCoordinatePath time
    have hcurrentRadius :
        current ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) radii.radius :=
      htransverseCoordinateRange ⟨time, rfl⟩
    have hcurrentDomain :
        current ∈ Metric.closedBall
          (0 : (ℝ × ℝ) × W) normalForm.coordinateRadius :=
      htransverseCoordinateRangeDomain ⟨time, rfl⟩
    have hcurrentFirst : current.1 = coefficients :=
      segment_prod_same_first coefficients transverse 0 time
    have htransverseBall :
        transverse ∈ Metric.ball (0 : W) radii.transverseRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using htransverseNorm
    have hcurrentSecondBall :
        current.2 ∈ Metric.ball (0 : W) radii.transverseRadius := by
      change
        (Path.segment transverse (0 : W) time) ∈
          Metric.ball (0 : W) radii.transverseRadius
      exact segment_mem_ball_of_mem htransverseBall
        (Metric.mem_ball_self radii.transverseRadius_pos) time
    have hresidual :=
      radii.residual_bound current.2
        (by simpa only [Metric.mem_ball, dist_zero_right] using
          hcurrentSecondBall)
    have henergyCurrent :
        energy (normalForm.decode current) < level := by
      rw [normalForm.energy_decode current hcurrentDomain,
        hcurrentFirst, hcoefficientsNorm]
      nlinarith [abs_lt.mp hresidual]
    refine ⟨?_, normalForm.decode_mem current hcurrentDomain,
      henergyCurrent⟩
    exact radii.decode_closedBall_subset
      ⟨current, hcurrentRadius, rfl⟩
  have hradialJoined :
      JoinedIn
        (neighborhood ∩ strictLowerSet compactSet energy level)
        nearby (normalForm.decode radialTarget) := by
    rw [← hdecode]
    exact ⟨radialPath, hradialPathMem⟩
  have htransverseJoined :
      JoinedIn
        (neighborhood ∩ strictLowerSet compactSet energy level)
        (normalForm.decode radialTarget) (disk coefficients) := by
    have hdisk :
        disk coefficients = normalForm.decode transverseTarget := by
      exact normalForm.disk_decode coefficients
        (hcoefficientsNorm.le.trans
          radii.radius_lt_coordinateRadius.le)
    rw [hdisk]
    exact ⟨transversePath, htransversePathMem⟩
  refine ⟨coefficients, ?_, hradialJoined.trans htransverseJoined⟩
  simpa only [Metric.mem_sphere, dist_zero_right] using hcoefficientsNorm

end AbstractMountainPass.OneParameterFamily

theorem fderiv_eq_zero_of_prod_isLocalMin
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X × Y → ℝ} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ f (x, y))
    (hx : IsLocalMin (fun current => f (current, y)) x)
    (hy : IsLocalMin (fun current => f (x, current)) y) :
    fderiv ℝ f (x, y) = 0 := by
  have hpairLeft : HasFDerivAt (fun current : X => (current, y))
      (ContinuousLinearMap.inl ℝ X Y) x := by
    simpa only [ContinuousLinearMap.inl, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) y x)
  have hpairRight : HasFDerivAt (fun current : Y => (x, current))
      (ContinuousLinearMap.inr ℝ X Y) y := by
    simpa only [ContinuousLinearMap.inr, id_eq] using
      (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) y)
  have hleft : HasFDerivAt (fun current : X => f (current, y))
      ((fderiv ℝ f (x, y)).comp
        (ContinuousLinearMap.inl ℝ X Y)) x := by
    convert hf.hasFDerivAt.comp x hpairLeft using 1 <;> rfl
  have hright : HasFDerivAt (fun current : Y => f (x, current))
      ((fderiv ℝ f (x, y)).comp
        (ContinuousLinearMap.inr ℝ X Y)) y := by
    convert hf.hasFDerivAt.comp y hpairRight using 1 <;> rfl
  have hleftZero :
      (fderiv ℝ f (x, y)).comp
          (ContinuousLinearMap.inl ℝ X Y) = 0 := by
    rw [← hleft.fderiv, hx.fderiv_eq_zero]
  have hrightZero :
      (fderiv ℝ f (x, y)).comp
          (ContinuousLinearMap.inr ℝ X Y) = 0 := by
    rw [← hright.fderiv, hy.fderiv_eq_zero]
  apply ContinuousLinearMap.prod_ext
  · simpa using hleftZero
  · simpa using hrightZero

end Submission.SphereTheorem
