import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.ProjIcc

open Filter
open scoped ContDiff NNReal Topology

namespace Submission.DifferentiableFlow

variable {P X : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The equation whose zeros are fixed points of a parameterized operator. -/
noncomputable def fixedPointResidual (operator : P × X → X) : P × X → X :=
  fun parameterState => parameterState.2 - operator parameterState

theorem hasFDerivAt_fixedPointResidual
    {operator : P × X → X} {parameterState : P × X} {operator' : P × X →L[ℝ] X}
    (hoperator : HasFDerivAt operator operator' parameterState) :
    HasFDerivAt (fixedPointResidual operator)
      (ContinuousLinearMap.snd ℝ P X - operator') parameterState :=
  hasFDerivAt_snd.sub hoperator

theorem contDiffAt_fixedPointResidual
    {operator : P × X → X} {parameterState : P × X}
    (hoperator : ContDiffAt ℝ 1 operator parameterState) :
    ContDiffAt ℝ 1 (fixedPointResidual operator) parameterState :=
  contDiffAt_snd.sub hoperator

theorem contDiffAt_fixedPointResidual_of_order
    {operator : P × X → X} {parameterState : P × X} {n : ℕ∞ω}
    (hoperator : ContDiffAt ℝ n operator parameterState) :
    ContDiffAt ℝ n (fixedPointResidual operator) parameterState :=
  contDiffAt_snd.sub hoperator

theorem fderiv_fixedPointResidual
    {operator : P × X → X} {parameterState : P × X}
    (hoperator : DifferentiableAt ℝ operator parameterState) :
    fderiv ℝ (fixedPointResidual operator) parameterState =
      ContinuousLinearMap.snd ℝ P X - fderiv ℝ operator parameterState :=
  (hasFDerivAt_fixedPointResidual hoperator.hasFDerivAt).fderiv

theorem fderiv_fixedPointResidual_comp_inr
    {operator : P × X → X} {parameterState : P × X}
    (hoperator : DifferentiableAt ℝ operator parameterState) :
    fderiv ℝ (fixedPointResidual operator) parameterState ∘L
        ContinuousLinearMap.inr ℝ P X =
      ContinuousLinearMap.id ℝ X -
        fderiv ℝ operator parameterState ∘L ContinuousLinearMap.inr ℝ P X := by
  rw [fderiv_fixedPointResidual hoperator, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.snd_comp_inr]

theorem isInvertible_one_sub_of_norm_lt_one [CompleteSpace X] (linear : X →L[ℝ] X)
    (hlinear : ‖linear‖ < 1) :
    (ContinuousLinearMap.id ℝ X - linear).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub linear hlinear), ?_⟩
  exact Units.val_oneSub linear hlinear

/-- The parameterized contraction fixed-point theorem at an arbitrary positive
differentiability order. -/
theorem exists_contDiffAt_fixedPoint_of_order
    [CompleteSpace P] [CompleteSpace X]
    {operator : P × X → X} {parameter₀ : P} {state₀ : X} {n : ℕ∞ω}
    (hoperator : ContDiffAt ℝ n operator (parameter₀, state₀))
    (hn : n ≠ 0)
    (hfixed : operator (parameter₀, state₀) = state₀)
    (hcontract :
      ‖fderiv ℝ operator (parameter₀, state₀) ∘L
          ContinuousLinearMap.inr ℝ P X‖ < 1) :
    ∃ fixedPoint : P → X,
      ContDiffAt ℝ n fixedPoint parameter₀ ∧
      fixedPoint parameter₀ = state₀ ∧
      (∀ᶠ parameter in 𝓝 parameter₀,
        operator (parameter, fixedPoint parameter) = fixedPoint parameter) ∧
      HasStrictFDerivAt fixedPoint
        ((ContinuousLinearMap.id ℝ X -
              fderiv ℝ operator (parameter₀, state₀) ∘L
                ContinuousLinearMap.inr ℝ P X).inverse ∘L
          (fderiv ℝ operator (parameter₀, state₀) ∘L
            ContinuousLinearMap.inl ℝ P X)) parameter₀ ∧
      (∀ᶠ parameterState in 𝓝 (parameter₀, state₀),
        operator parameterState = parameterState.2 ↔
          fixedPoint parameterState.1 = parameterState.2) := by
  let residual := fixedPointResidual operator
  have hresidual : ContDiffAt ℝ n residual (parameter₀, state₀) :=
    contDiffAt_fixedPointResidual_of_order hoperator
  have hoperatorDifferentiable : DifferentiableAt ℝ operator (parameter₀, state₀) :=
    hoperator.differentiableAt hn
  have hpartial :
      (fderiv ℝ residual (parameter₀, state₀) ∘L
        ContinuousLinearMap.inr ℝ P X).IsInvertible := by
    rw [fderiv_fixedPointResidual_comp_inr hoperatorDifferentiable]
    exact isInvertible_one_sub_of_norm_lt_one _ hcontract
  let fixedPoint := hresidual.implicitFunction hn hpartial
  refine ⟨fixedPoint, hresidual.contDiffAt_implicitFunction hn hpartial,
    hresidual.implicitFunction_apply_self hn hpartial, ?_, ?_, ?_⟩
  · filter_upwards [hresidual.eventually_apply_implicitFunction hn hpartial]
      with parameter hparameter
    have hzero : fixedPoint parameter - operator (parameter, fixedPoint parameter) = 0 := by
      simpa [residual, fixedPointResidual, hfixed] using hparameter
    exact (sub_eq_zero.mp hzero).symm
  · simpa only [fixedPoint, residual,
      fderiv_fixedPointResidual hoperatorDifferentiable,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr,
      ContinuousLinearMap.snd_comp_inl, zero_sub, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg, neg_neg] using
      hresidual.hasStrictFDerivAt_implicitFunction hn hpartial
  · filter_upwards [hresidual.eventually_apply_eq_iff_implicitFunction hn hpartial]
      with parameterState hparameterState
    simpa [residual, fixedPointResidual, hfixed, sub_eq_zero, eq_comm] using hparameterState

/-- A `C¹` family of operators has a locally `C¹` family of fixed points at every
fixed point where its state derivative has norm less than one.  The last two
conjuncts give the linearized fixed-point equation and local uniqueness,
respectively. -/
theorem exists_contDiffAt_fixedPoint
    [CompleteSpace P] [CompleteSpace X]
    {operator : P × X → X} {parameter₀ : P} {state₀ : X}
    (hoperator : ContDiffAt ℝ 1 operator (parameter₀, state₀))
    (hfixed : operator (parameter₀, state₀) = state₀)
    (hcontract :
      ‖fderiv ℝ operator (parameter₀, state₀) ∘L
          ContinuousLinearMap.inr ℝ P X‖ < 1) :
    ∃ fixedPoint : P → X,
      ContDiffAt ℝ 1 fixedPoint parameter₀ ∧
      fixedPoint parameter₀ = state₀ ∧
      (∀ᶠ parameter in 𝓝 parameter₀,
        operator (parameter, fixedPoint parameter) = fixedPoint parameter) ∧
      HasStrictFDerivAt fixedPoint
        ((ContinuousLinearMap.id ℝ X -
              fderiv ℝ operator (parameter₀, state₀) ∘L
                ContinuousLinearMap.inr ℝ P X).inverse ∘L
          (fderiv ℝ operator (parameter₀, state₀) ∘L
            ContinuousLinearMap.inl ℝ P X)) parameter₀ ∧
      (∀ᶠ parameterState in 𝓝 (parameter₀, state₀),
        operator parameterState = parameterState.2 ↔
          fixedPoint parameterState.1 = parameterState.2) := by
  let residual := fixedPointResidual operator
  have hresidual : ContDiffAt ℝ 1 residual (parameter₀, state₀) :=
    contDiffAt_fixedPointResidual hoperator
  have hoperatorDifferentiable : DifferentiableAt ℝ operator (parameter₀, state₀) :=
    hoperator.differentiableAt one_ne_zero
  have hpartial :
      (fderiv ℝ residual (parameter₀, state₀) ∘L
        ContinuousLinearMap.inr ℝ P X).IsInvertible := by
    rw [fderiv_fixedPointResidual_comp_inr hoperatorDifferentiable]
    exact isInvertible_one_sub_of_norm_lt_one _ hcontract
  let fixedPoint := hresidual.implicitFunction one_ne_zero hpartial
  refine ⟨fixedPoint, hresidual.contDiffAt_implicitFunction one_ne_zero hpartial,
    hresidual.implicitFunction_apply_self one_ne_zero hpartial, ?_, ?_, ?_⟩
  · filter_upwards [hresidual.eventually_apply_implicitFunction one_ne_zero hpartial]
      with parameter hparameter
    have hzero : fixedPoint parameter - operator (parameter, fixedPoint parameter) = 0 := by
      simpa [residual, fixedPointResidual, hfixed] using hparameter
    exact (sub_eq_zero.mp hzero).symm
  · simpa only [fixedPoint, residual,
      fderiv_fixedPointResidual hoperatorDifferentiable,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr,
      ContinuousLinearMap.snd_comp_inl, zero_sub, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg, neg_neg] using
      hresidual.hasStrictFDerivAt_implicitFunction one_ne_zero hpartial
  · filter_upwards [hresidual.eventually_apply_eq_iff_implicitFunction one_ne_zero hpartial]
      with parameterState hparameterState
    simpa [residual, fixedPointResidual, hfixed, sub_eq_zero, eq_comm] using hparameterState

/-- A continuous, already selected family of fixed points agrees locally with the
implicit fixed point, hence inherits its `C¹` regularity. -/
theorem contDiffAt_selected_fixedPoint
    [CompleteSpace P] [CompleteSpace X]
    {operator : P × X → X} {selected : P → X} {parameter₀ : P}
    (hoperator : ContDiffAt ℝ 1 operator (parameter₀, selected parameter₀))
    (hselected : ContinuousAt selected parameter₀)
    (hfixed₀ : operator (parameter₀, selected parameter₀) = selected parameter₀)
    (hfixed : ∀ᶠ parameter in 𝓝 parameter₀,
      operator (parameter, selected parameter) = selected parameter)
    (hcontract :
      ‖fderiv ℝ operator (parameter₀, selected parameter₀) ∘L
          ContinuousLinearMap.inr ℝ P X‖ < 1) :
    ContDiffAt ℝ 1 selected parameter₀ := by
  rcases exists_contDiffAt_fixedPoint hoperator hfixed₀ hcontract with
    ⟨fixedPoint, hfixedPoint, _, _, _, hunique⟩
  apply hfixedPoint.congr_of_eventuallyEq
  filter_upwards [hfixed, (continuousAt_id.prodMk hselected).eventually hunique]
    with parameter hselectedFixed huniqueAt
  exact (huniqueAt.mp hselectedFixed).symm

/-- A continuous selected family of fixed points inherits any positive
differentiability order carried by the parameterized operator. -/
theorem contDiffAt_selected_fixedPoint_of_order
    [CompleteSpace P] [CompleteSpace X]
    {operator : P × X → X} {selected : P → X} {parameter₀ : P} {n : ℕ∞ω}
    (hoperator : ContDiffAt ℝ n operator (parameter₀, selected parameter₀))
    (hn : n ≠ 0)
    (hselected : ContinuousAt selected parameter₀)
    (hfixed₀ : operator (parameter₀, selected parameter₀) = selected parameter₀)
    (hfixed : ∀ᶠ parameter in 𝓝 parameter₀,
      operator (parameter, selected parameter) = selected parameter)
    (hcontract :
      ‖fderiv ℝ operator (parameter₀, selected parameter₀) ∘L
          ContinuousLinearMap.inr ℝ P X‖ < 1) :
    ContDiffAt ℝ n selected parameter₀ := by
  rcases exists_contDiffAt_fixedPoint_of_order hoperator hn hfixed₀ hcontract with
    ⟨fixedPoint, hfixedPoint, _, _, _, hunique⟩
  apply hfixedPoint.congr_of_eventuallyEq
  filter_upwards [hfixed, (continuousAt_id.prodMk hselected).eventually hunique]
    with parameter hselectedFixed huniqueAt
  exact (huniqueAt.mp hselectedFixed).symm

/-- The derivative of a selected fixed point solves the linearized fixed-point
equation, in its explicit inverse form. -/
theorem hasStrictFDerivAt_selected_fixedPoint
    [CompleteSpace P] [CompleteSpace X]
    {operator : P × X → X} {selected : P → X} {parameter₀ : P}
    (hoperator : ContDiffAt ℝ 1 operator (parameter₀, selected parameter₀))
    (hselected : ContinuousAt selected parameter₀)
    (hfixed₀ : operator (parameter₀, selected parameter₀) = selected parameter₀)
    (hfixed : ∀ᶠ parameter in 𝓝 parameter₀,
      operator (parameter, selected parameter) = selected parameter)
    (hcontract :
      ‖fderiv ℝ operator (parameter₀, selected parameter₀) ∘L
          ContinuousLinearMap.inr ℝ P X‖ < 1) :
    HasStrictFDerivAt selected
      ((ContinuousLinearMap.id ℝ X -
            fderiv ℝ operator (parameter₀, selected parameter₀) ∘L
              ContinuousLinearMap.inr ℝ P X).inverse ∘L
        (fderiv ℝ operator (parameter₀, selected parameter₀) ∘L
          ContinuousLinearMap.inl ℝ P X)) parameter₀ := by
  rcases exists_contDiffAt_fixedPoint hoperator hfixed₀ hcontract with
    ⟨fixedPoint, _, _, _, hfixedPoint, hunique⟩
  apply hfixedPoint.congr_of_eventuallyEq
  filter_upwards [hfixed, (continuousAt_id.prodMk hselected).eventually hunique]
    with parameter hselectedFixed huniqueAt
  exact huniqueAt.mp hselectedFixed

section CompactPicard

open MeasureTheory Set
open scoped Interval

variable {a b : ℝ} (hab : a ≤ b)

/-- Continuous paths on a fixed compact interval. -/
noncomputable abbrev IccPath (a b : ℝ) (X : Type*) [TopologicalSpace X] := C(Icc a b, X)

/-- Extend a path on `[a, b]` to the real line by projecting onto the interval. -/
noncomputable def extendIcc (path : IccPath a b X) : ℝ → X :=
  fun time => path (projIcc a b hab time)

omit [NormedSpace ℝ X] in
theorem continuous_extendIcc (path : IccPath a b X) :
    Continuous (extendIcc hab path) :=
  path.continuous.comp continuous_projIcc

/-- The Volterra integral anchored at `t₀`, again regarded as a path on `[a, b]`. -/
noncomputable def picardIntegral [CompleteSpace X] (t₀ : Icc a b)
    (path : IccPath a b X) :
    IccPath a b X where
  toFun time := ∫ s : ℝ in (t₀ : ℝ)..time, extendIcc hab path s
  continuous_toFun :=
    (intervalIntegral.continuous_primitive
      (fun c d => (continuous_extendIcc hab path).intervalIntegrable c d) (t₀ : ℝ)).comp
      continuous_subtype_val

@[simp]
theorem picardIntegral_apply [CompleteSpace X] (t₀ : Icc a b)
    (path : IccPath a b X) (time : Icc a b) :
    picardIntegral hab t₀ path time =
      ∫ s : ℝ in (t₀ : ℝ)..time, extendIcc hab path s :=
  rfl

/-- Linearity of the Volterra integral on compact continuous paths. -/
noncomputable def picardIntegralLinear [CompleteSpace X] (t₀ : Icc a b) :
    IccPath a b X →ₗ[ℝ] IccPath a b X where
  toFun := picardIntegral hab t₀
  map_add' first second := by
    ext time
    exact intervalIntegral.integral_add
      ((continuous_extendIcc hab first).intervalIntegrable _ _)
      ((continuous_extendIcc hab second).intervalIntegrable _ _)
  map_smul' scalar path := by
    ext time
    exact intervalIntegral.integral_smul scalar (extendIcc hab path)

theorem norm_picardIntegral_le [CompleteSpace X] (t₀ : Icc a b)
    (path : IccPath a b X) :
    ‖picardIntegral hab t₀ path‖ ≤ (b - a) * ‖path‖ := by
  refine (ContinuousMap.norm_le (picardIntegral hab t₀ path)
    (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg path))).2 fun time => ?_
  calc
    ‖picardIntegral hab t₀ path time‖ ≤ ‖path‖ * |(time : ℝ) - (t₀ : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun point _ =>
        ContinuousMap.norm_coe_le_norm path (projIcc a b hab point)
    _ ≤ ‖path‖ * (b - a) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg path)
      rw [abs_sub_le_iff]
      constructor <;> linarith [time.2.1, time.2.2, t₀.2.1, t₀.2.2]
    _ = (b - a) * ‖path‖ := mul_comm _ _

/-- The bounded Volterra integration operator on compact continuous paths. -/
noncomputable def picardIntegralCLM [CompleteSpace X] (t₀ : Icc a b) :
    IccPath a b X →L[ℝ] IccPath a b X :=
  (picardIntegralLinear hab t₀).mkContinuous (b - a) (norm_picardIntegral_le hab t₀)

@[simp]
theorem picardIntegralCLM_apply [CompleteSpace X] (t₀ : Icc a b)
    (path : IccPath a b X) :
    picardIntegralCLM hab t₀ path = picardIntegral hab t₀ path :=
  rfl

theorem norm_picardIntegralCLM_le [CompleteSpace X] (t₀ : Icc a b) :
    ‖picardIntegralCLM (X := X) hab t₀‖ ≤ b - a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr hab)
  intro path
  exact norm_picardIntegral_le hab t₀ path

/-- Pointwise composition of a compact path with an autonomous field. -/
noncomputable def compactNemytskii (field : C(X, X)) (path : IccPath a b X) : IccPath a b X :=
  field.comp path

/-- Pointwise postcomposition of a compact path with a continuous map into a
possibly different normed space. -/
noncomputable def compactPostcomp
    {Y : Type*} [TopologicalSpace Y] (field : C(X, Y))
    (path : IccPath a b X) : IccPath a b Y :=
  field.comp path

omit [NormedSpace ℝ X] in
@[simp]
theorem compactNemytskii_apply (field : C(X, X)) (path : IccPath a b X)
    (time : Icc a b) : compactNemytskii field path time = field (path time) :=
  rfl

omit [NormedSpace ℝ X] in
@[simp]
theorem compactPostcomp_apply
    {Y : Type*} [TopologicalSpace Y] (field : C(X, Y))
    (path : IccPath a b X) (time : Icc a b) :
    compactPostcomp field path time = field (path time) :=
  rfl

/-- Picard's operator `(x₀, γ) ↦ (t ↦ x₀ + ∫ₐᵗ f(γ(s)) ds)` on a compact interval. -/
noncomputable def compactPicardOperator [CompleteSpace X] (t₀ : Icc a b)
    (field : C(X, X)) :
    X × IccPath a b X → IccPath a b X :=
  fun initialPath =>
    ContinuousMap.const (Icc a b) initialPath.1 +
      picardIntegralCLM hab t₀ (compactNemytskii field initialPath.2)

@[simp]
theorem compactPicardOperator_apply [CompleteSpace X] (t₀ : Icc a b) (field : C(X, X))
    (initial : X) (path : IccPath a b X) (time : Icc a b) :
    compactPicardOperator hab t₀ field (initial, path) time =
      initial + ∫ s : ℝ in (t₀ : ℝ)..time, field (path (projIcc a b hab s)) :=
  rfl

theorem compactPicardOperator_fixed_iff [CompleteSpace X] (t₀ : Icc a b) (field : C(X, X))
    (initial : X) (path : IccPath a b X) :
    compactPicardOperator hab t₀ field (initial, path) = path ↔
      ∀ time : Icc a b,
        path time = initial +
          ∫ s : ℝ in (t₀ : ℝ)..time, field (path (projIcc a b hab s)) := by
  rw [ContinuousMap.ext_iff]
  simp only [compactPicardOperator_apply, eq_comm]

/-- The nonnegative length of `[a, b]`. -/
noncomputable def intervalLength : ℝ≥0 :=
  ⟨b - a, sub_nonneg.mpr hab⟩

@[simp]
theorem coe_intervalLength : (intervalLength hab : ℝ) = b - a :=
  rfl

omit [NormedSpace ℝ X] in
theorem compactNemytskii_lipschitz (field : C(X, X)) {lipschitzConstant : ℝ≥0}
    (hfield : LipschitzWith lipschitzConstant field) :
    LipschitzWith lipschitzConstant (compactNemytskii (a := a) (b := b) field) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  refine (ContinuousMap.dist_le
    (mul_nonneg lipschitzConstant.coe_nonneg (dist_nonneg : 0 ≤ dist first second))).2
    fun time => ?_
  calc
    dist (field (first time)) (field (second time)) ≤
        lipschitzConstant * dist (first time) (second time) :=
      hfield.dist_le_mul _ _
    _ ≤ lipschitzConstant * dist first second := by
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist time)
        lipschitzConstant.coe_nonneg

/-- Pointwise application of a continuous family of continuous linear maps. -/
noncomputable def pointwiseLinear (derivative : C(Icc a b, X →L[ℝ] X)) :
    IccPath a b X →ₗ[ℝ] IccPath a b X where
  toFun variation :=
    ⟨fun time => derivative time (variation time),
      derivative.continuous.clm_apply variation.continuous⟩
  map_add' first second := by
    ext time
    exact map_add (derivative time) (first time) (second time)
  map_smul' scalar variation := by
    ext time
    exact map_smul (derivative time) scalar (variation time)

theorem norm_pointwiseLinear_le (derivative : C(Icc a b, X →L[ℝ] X))
    (variation : IccPath a b X) :
    ‖pointwiseLinear derivative variation‖ ≤ ‖derivative‖ * ‖variation‖ := by
  refine (ContinuousMap.norm_le (pointwiseLinear derivative variation)
    (mul_nonneg (norm_nonneg derivative) (norm_nonneg variation))).2 fun time => ?_
  calc
    ‖derivative time (variation time)‖ ≤ ‖derivative time‖ * ‖variation time‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖derivative‖ * ‖variation‖ :=
      mul_le_mul (ContinuousMap.norm_coe_le_norm derivative time)
        (ContinuousMap.norm_coe_le_norm variation time)
        (norm_nonneg (variation time)) (norm_nonneg derivative)

/-- The bounded pointwise action of a continuous family of derivatives. -/
noncomputable def pointwiseCLM (derivative : C(Icc a b, X →L[ℝ] X)) :
    IccPath a b X →L[ℝ] IccPath a b X :=
  (pointwiseLinear derivative).mkContinuous ‖derivative‖ (norm_pointwiseLinear_le derivative)

@[simp]
theorem pointwiseCLM_apply_apply (derivative : C(Icc a b, X →L[ℝ] X))
    (variation : IccPath a b X) (time : Icc a b) :
    pointwiseCLM derivative variation time = derivative time (variation time) :=
  rfl

theorem norm_pointwiseCLM_le (derivative : C(Icc a b, X →L[ℝ] X)) :
    ‖pointwiseCLM derivative‖ ≤ ‖derivative‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg derivative)
  exact norm_pointwiseLinear_le derivative

theorem pointwiseCLM_sub (first second : C(Icc a b, X →L[ℝ] X)) :
    pointwiseCLM (first - second) = pointwiseCLM first - pointwiseCLM second := by
  ext variation time
  rfl

noncomputable def pointwiseCLMLinear :
    C(Icc a b, X →L[ℝ] X) →ₗ[ℝ] (IccPath a b X →L[ℝ] IccPath a b X) where
  toFun := pointwiseCLM (X := X) (a := a) (b := b)
  map_add' first second := by
    ext variation time
    rfl
  map_smul' scalar derivative := by
    ext variation time
    rfl

noncomputable def pointwiseCLMCLM :
    C(Icc a b, X →L[ℝ] X) →L[ℝ] (IccPath a b X →L[ℝ] IccPath a b X) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
      (E := C(Icc a b, X →L[ℝ] X))
      (F := IccPath a b X →L[ℝ] IccPath a b X)
      (pointwiseCLMLinear (X := X) (a := a) (b := b)) (1 : ℝ) <| by
    intro derivative
    change ‖pointwiseCLM (X := X) (a := a) (b := b) derivative‖ ≤ 1 * ‖derivative‖
    simpa only [one_mul] using
      norm_pointwiseCLM_le (X := X) (a := a) (b := b) derivative

@[simp]
theorem pointwiseCLMCLM_apply (derivative : C(Icc a b, X →L[ℝ] X)) :
    pointwiseCLMCLM (X := X) (a := a) (b := b) derivative =
      pointwiseCLM (X := X) derivative :=
  rfl

section Between

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable def pointwiseLinearBetween (derivative : C(Icc a b, X →L[ℝ] Y)) :
    IccPath a b X →ₗ[ℝ] IccPath a b Y where
  toFun variation :=
    ⟨fun time => derivative time (variation time),
      derivative.continuous.clm_apply variation.continuous⟩
  map_add' first second := by
    ext time
    exact map_add (derivative time) (first time) (second time)
  map_smul' scalar variation := by
    ext time
    exact map_smul (derivative time) scalar (variation time)

theorem norm_pointwiseLinearBetween_le (derivative : C(Icc a b, X →L[ℝ] Y))
    (variation : IccPath a b X) :
    ‖pointwiseLinearBetween derivative variation‖ ≤ ‖derivative‖ * ‖variation‖ := by
  refine (ContinuousMap.norm_le (pointwiseLinearBetween derivative variation)
    (mul_nonneg (norm_nonneg derivative) (norm_nonneg variation))).2 fun time => ?_
  calc
    ‖derivative time (variation time)‖ ≤ ‖derivative time‖ * ‖variation time‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖derivative‖ * ‖variation‖ :=
      mul_le_mul (ContinuousMap.norm_coe_le_norm derivative time)
        (ContinuousMap.norm_coe_le_norm variation time)
        (norm_nonneg (variation time)) (norm_nonneg derivative)

noncomputable def pointwiseCLMBetween (derivative : C(Icc a b, X →L[ℝ] Y)) :
    IccPath a b X →L[ℝ] IccPath a b Y :=
  (pointwiseLinearBetween derivative).mkContinuous ‖derivative‖
    (norm_pointwiseLinearBetween_le derivative)

@[simp]
theorem pointwiseCLMBetween_apply_apply (derivative : C(Icc a b, X →L[ℝ] Y))
    (variation : IccPath a b X) (time : Icc a b) :
    pointwiseCLMBetween derivative variation time = derivative time (variation time) :=
  rfl

theorem norm_pointwiseCLMBetween_le (derivative : C(Icc a b, X →L[ℝ] Y)) :
    ‖pointwiseCLMBetween derivative‖ ≤ ‖derivative‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg derivative)
  exact norm_pointwiseLinearBetween_le derivative

noncomputable def pointwiseCLMBetweenLinear :
    C(Icc a b, X →L[ℝ] Y) →ₗ[ℝ]
      (IccPath a b X →L[ℝ] IccPath a b Y) where
  toFun := pointwiseCLMBetween (X := X) (Y := Y) (a := a) (b := b)
  map_add' first second := by
    ext variation time
    rfl
  map_smul' scalar derivative := by
    ext variation time
    rfl

noncomputable def pointwiseCLMBetweenCLM :
    C(Icc a b, X →L[ℝ] Y) →L[ℝ]
      (IccPath a b X →L[ℝ] IccPath a b Y) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
      (E := C(Icc a b, X →L[ℝ] Y))
      (F := IccPath a b X →L[ℝ] IccPath a b Y)
      (pointwiseCLMBetweenLinear (X := X) (Y := Y) (a := a) (b := b))
      (1 : ℝ) <| by
    intro derivative
    change ‖pointwiseCLMBetween (X := X) (Y := Y) derivative‖ ≤ 1 * ‖derivative‖
    simpa only [one_mul] using
      norm_pointwiseCLMBetween_le (X := X) (Y := Y) derivative

@[simp]
theorem pointwiseCLMBetweenCLM_apply (derivative : C(Icc a b, X →L[ℝ] Y)) :
    pointwiseCLMBetweenCLM (X := X) (Y := Y) (a := a) (b := b) derivative =
      pointwiseCLMBetween (X := X) (Y := Y) derivative :=
  rfl

end Between

/-- The continuous derivative field supplied by a globally `C¹` autonomous field. -/
noncomputable def continuousFDeriv (field : C(X, X)) (hfield : ContDiff ℝ 1 field) :
    C(X, X →L[ℝ] X) :=
  ⟨fderiv ℝ field, hfield.continuous_fderiv one_ne_zero⟩

@[simp]
theorem continuousFDeriv_apply (field : C(X, X)) (hfield : ContDiff ℝ 1 field) (state : X) :
    continuousFDeriv field hfield state = fderiv ℝ field state :=
  rfl

/-- The canonical derivative candidate for the Nemytskii map at a compact path. -/
noncomputable def compactNemytskiiDerivative (field : C(X, X))
    (hfield : ContDiff ℝ 1 field) (path : IccPath a b X) :
    IccPath a b X →L[ℝ] IccPath a b X :=
  pointwiseCLM ((continuousFDeriv field hfield).comp path)

@[simp]
theorem compactNemytskiiDerivative_apply_apply (field : C(X, X))
    (hfield : ContDiff ℝ 1 field) (path variation : IccPath a b X) (time : Icc a b) :
    compactNemytskiiDerivative field hfield path variation time =
      fderiv ℝ field (path time) (variation time) :=
  rfl

/-- A globally `C¹` field induces a Fréchet differentiable Nemytskii map on
compact continuous paths, with the expected pointwise derivative. -/
theorem hasFDerivAt_compactNemytskii (field : C(X, X))
    (hfield : ContDiff ℝ 1 field) (path : IccPath a b X) :
    HasFDerivAt (compactNemytskii field)
      (compactNemytskiiDerivative field hfield path) path := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcompact : IsCompact (Set.range path) := isCompact_range path.continuous
  have huniform := hcompact.uniformContinuousAt_of_continuousAt
    (fderiv ℝ field)
    (fun state _ => (hfield.continuous_fderiv one_ne_zero).continuousAt)
    (Metric.dist_mem_uniformity hε)
  rcases Metric.mem_uniformity_dist.mp huniform with ⟨δ, hδ, hcontrol⟩
  filter_upwards [Metric.ball_mem_nhds (0 : IccPath a b X) hδ] with variation hvariation
  have hvariationNorm : ‖variation‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hvariation
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg variation))).2 fun time => ?_
  let remainderField : X → X := fun state =>
    field state - fderiv ℝ field (path time) state
  have hderiv : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      HasFDerivWithinAt remainderField
        (fderiv ℝ field state - fderiv ℝ field (path time))
        (segment ℝ (path time) (path time + variation time)) state := by
    intro state _
    exact ((hfield.differentiable one_ne_zero state).hasFDerivAt.sub
      (fderiv ℝ field (path time)).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      ‖fderiv ℝ field state - fderiv ℝ field (path time)‖ ≤ ε := by
    intro state hstate
    have hstateDistance : dist (path time) state < δ := by
      refine lt_of_le_of_lt (Metric.mem_closedBall'.mp (segment_subset_closedBall_left
        (path time) (path time + variation time) hstate)) ?_
      simpa [dist_eq_norm] using
        lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm variation time) hvariationNorm
    have hnear := hcontrol hstateDistance
    have hrange : path time ∈ Set.range path := ⟨time, rfl⟩
    have hclose : dist (fderiv ℝ field (path time)) (fderiv ℝ field state) < ε :=
      hnear hrange
    simpa [dist_eq_norm, norm_sub_rev] using hclose.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv hbound (convex_segment (path time) (path time + variation time))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  calc
    ‖(compactNemytskii field (path + variation) - compactNemytskii field path -
        compactNemytskiiDerivative field hfield path variation) time‖ =
        ‖remainderField (path time + variation time) - remainderField (path time)‖ := by
      congr 1
      simp only [remainderField, compactNemytskii_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, compactNemytskiiDerivative_apply_apply, map_add]
      abel
    _ ≤ ε * ‖(path time + variation time) - path time‖ := hmvt
    _ ≤ ε * ‖variation‖ := by
      simp only [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm variation time) hε.le

theorem continuous_compactNemytskiiDerivative (field : C(X, X))
    (hfield : ContDiff ℝ 1 field) :
    Continuous (fun path : IccPath a b X =>
      compactNemytskiiDerivative field hfield path) := by
  have hpost : Continuous (fun path : IccPath a b X =>
      (continuousFDeriv field hfield).comp path) :=
    (continuousFDeriv field hfield).continuous_postcomp
  have hpointwise :=
    (pointwiseCLMCLM (X := X) (a := a) (b := b)).continuous.comp hpost
  refine hpointwise.congr fun path => ?_
  exact pointwiseCLMCLM_apply ((continuousFDeriv field hfield).comp path)

theorem compactNemytskii_contDiff (field : C(X, X))
    (hfield : ContDiff ℝ 1 field) :
    ContDiff ℝ 1 (compactNemytskii (a := a) (b := b) field) := by
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro path
    exact (hasFDerivAt_compactNemytskii field hfield path).differentiableAt
  · have hderivative : fderiv ℝ (compactNemytskii (a := a) (b := b) field) =
        fun path => compactNemytskiiDerivative field hfield path := by
      funext path
      exact (hasFDerivAt_compactNemytskii field hfield path).fderiv
    rw [hderivative]
    exact continuous_compactNemytskiiDerivative field hfield

/-- A continuous global field whose prescribed continuous derivative is valid
on an open neighborhood of a compact path induces the expected derivative on
path space.  No regularity is required away from that neighborhood. -/
theorem hasFDerivAt_compactNemytskii_of_localDerivative
    (field : C(X, X)) (derivativeField : C(X, X →L[ℝ] X))
    {domain : Set X} (hdomain : IsOpen domain)
    (hderivative : ∀ state ∈ domain,
      HasFDerivAt field (derivativeField state) state)
    (path : IccPath a b X) (hpath : Set.range path ⊆ domain) :
    HasFDerivAt (compactNemytskii field)
      (pointwiseCLM (derivativeField.comp path)) path := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcompact : IsCompact (Set.range path) := isCompact_range path.continuous
  obtain ⟨ρ, hρ, hρdomain⟩ :=
    hcompact.exists_cthickening_subset_open hdomain hpath
  have huniform := hcompact.uniformContinuousAt_of_continuousAt
    derivativeField (fun _ _ => derivativeField.continuous.continuousAt)
    (Metric.dist_mem_uniformity hε)
  rcases Metric.mem_uniformity_dist.mp huniform with ⟨δ, hδ, hcontrol⟩
  let η := min ρ δ
  have hη : 0 < η := lt_min hρ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : IccPath a b X) hη] with variation hvariation
  have hvariationNorm : ‖variation‖ < η := by
    simpa [Metric.mem_ball, dist_eq_norm] using hvariation
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg variation))).2 fun time => ?_
  let remainderField : X → X := fun state =>
    field state - derivativeField (path time) state
  have hsegmentDomain : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      state ∈ domain := by
    intro state hstate
    apply hρdomain
    apply Metric.mem_cthickening_of_dist_le state (path time) ρ (Set.range path)
      ⟨time, rfl⟩
    calc
      dist state (path time) = dist (path time) state := dist_comm _ _
      _ ≤ dist (path time) (path time + variation time) :=
        Metric.mem_closedBall'.mp
          (segment_subset_closedBall_left (path time) (path time + variation time) hstate)
      _ ≤ ‖variation‖ := by
        simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm variation time
      _ ≤ ρ := le_of_lt (lt_of_lt_of_le hvariationNorm (min_le_left ρ δ))
  have hderiv : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      HasFDerivWithinAt remainderField
        (derivativeField state - derivativeField (path time))
        (segment ℝ (path time) (path time + variation time)) state := by
    intro state hstate
    exact ((hderivative state (hsegmentDomain state hstate)).sub
      (derivativeField (path time)).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      ‖derivativeField state - derivativeField (path time)‖ ≤ ε := by
    intro state hstate
    have hstateDistance : dist (path time) state < δ := by
      calc
        dist (path time) state ≤
            dist (path time) (path time + variation time) :=
          Metric.mem_closedBall'.mp
            (segment_subset_closedBall_left (path time) (path time + variation time) hstate)
        _ ≤ ‖variation‖ := by
          simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm variation time
        _ < δ := lt_of_lt_of_le hvariationNorm (min_le_right ρ δ)
    have hnear := hcontrol hstateDistance
    have hrange : path time ∈ Set.range path := ⟨time, rfl⟩
    have hclose : dist (derivativeField (path time)) (derivativeField state) < ε :=
      hnear hrange
    simpa [dist_eq_norm, norm_sub_rev] using hclose.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv hbound (convex_segment (path time) (path time + variation time))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  calc
    ‖(compactNemytskii field (path + variation) - compactNemytskii field path -
        pointwiseCLM (derivativeField.comp path) variation) time‖ =
        ‖remainderField (path time + variation time) - remainderField (path time)‖ := by
      congr 1
      simp only [remainderField, compactNemytskii_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, pointwiseCLM_apply_apply, ContinuousMap.comp_apply, map_add]
      abel
    _ ≤ ε * ‖(path time + variation time) - path time‖ := hmvt
    _ ≤ ε * ‖variation‖ := by
      simp only [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm variation time) hε.le

/-- Local derivative theorem for pointwise postcomposition into a possibly
different normed target. -/
theorem hasFDerivAt_compactPostcomp_of_localDerivative
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (field : C(X, Y)) (derivativeField : C(X, X →L[ℝ] Y))
    {domain : Set X} (hdomain : IsOpen domain)
    (hderivative : ∀ state ∈ domain,
      HasFDerivAt field (derivativeField state) state)
    (path : IccPath a b X) (hpath : Set.range path ⊆ domain) :
    HasFDerivAt (compactPostcomp field)
      (pointwiseCLMBetween (derivativeField.comp path)) path := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcompact : IsCompact (Set.range path) := isCompact_range path.continuous
  obtain ⟨ρ, hρ, hρdomain⟩ :=
    hcompact.exists_cthickening_subset_open hdomain hpath
  have huniform := hcompact.uniformContinuousAt_of_continuousAt
    derivativeField (fun _ _ => derivativeField.continuous.continuousAt)
    (Metric.dist_mem_uniformity hε)
  rcases Metric.mem_uniformity_dist.mp huniform with ⟨δ, hδ, hcontrol⟩
  let η := min ρ δ
  have hη : 0 < η := lt_min hρ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : IccPath a b X) hη]
      with variation hvariation
  have hvariationNorm : ‖variation‖ < η := by
    simpa [Metric.mem_ball, dist_eq_norm] using hvariation
  refine (ContinuousMap.norm_le _
    (mul_nonneg hε.le (norm_nonneg variation))).2 fun time => ?_
  let remainderField : X → Y := fun state =>
    field state - derivativeField (path time) state
  have hsegmentDomain : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      state ∈ domain := by
    intro state hstate
    apply hρdomain
    apply Metric.mem_cthickening_of_dist_le state (path time) ρ (Set.range path)
      ⟨time, rfl⟩
    calc
      dist state (path time) = dist (path time) state := dist_comm _ _
      _ ≤ dist (path time) (path time + variation time) :=
        Metric.mem_closedBall'.mp
          (segment_subset_closedBall_left (path time) (path time + variation time) hstate)
      _ ≤ ‖variation‖ := by
        simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm variation time
      _ ≤ ρ := le_of_lt (lt_of_lt_of_le hvariationNorm (min_le_left ρ δ))
  have hderiv : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      HasFDerivWithinAt remainderField
        (derivativeField state - derivativeField (path time))
        (segment ℝ (path time) (path time + variation time)) state := by
    intro state hstate
    exact ((hderivative state (hsegmentDomain state hstate)).sub
      (derivativeField (path time)).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ state ∈ segment ℝ (path time) (path time + variation time),
      ‖derivativeField state - derivativeField (path time)‖ ≤ ε := by
    intro state hstate
    have hstateDistance : dist (path time) state < δ := by
      calc
        dist (path time) state ≤
            dist (path time) (path time + variation time) :=
          Metric.mem_closedBall'.mp
            (segment_subset_closedBall_left (path time) (path time + variation time) hstate)
        _ ≤ ‖variation‖ := by
          simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm variation time
        _ < δ := lt_of_lt_of_le hvariationNorm (min_le_right ρ δ)
    have hnear := hcontrol hstateDistance
    have hrange : path time ∈ Set.range path := ⟨time, rfl⟩
    have hclose : dist (derivativeField (path time)) (derivativeField state) < ε :=
      hnear hrange
    simpa [dist_eq_norm, norm_sub_rev] using hclose.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv hbound (convex_segment (path time) (path time + variation time))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  calc
    ‖(compactPostcomp field (path + variation) - compactPostcomp field path -
        pointwiseCLMBetween (derivativeField.comp path) variation) time‖ =
        ‖remainderField (path time + variation time) - remainderField (path time)‖ := by
      congr 1
      simp only [remainderField, compactPostcomp_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, pointwiseCLMBetween_apply_apply,
        ContinuousMap.comp_apply, map_add]
      abel
    _ ≤ ε * ‖(path time + variation time) - path time‖ := hmvt
    _ ≤ ε * ‖variation‖ := by
      simp only [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm variation time) hε.le

/-- Local `C¹` postcomposition theorem for a continuously extended map and
derivative near a compact path image. -/
theorem compactPostcomp_contDiffAt_of_localDerivative
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (field : C(X, Y)) (derivativeField : C(X, X →L[ℝ] Y))
    {domain : Set X} (hdomain : IsOpen domain)
    (hderivative : ∀ state ∈ domain,
      HasFDerivAt field (derivativeField state) state)
    (path : IccPath a b X) (hpath : Set.range path ⊆ domain) :
    ContDiffAt ℝ 1 (compactPostcomp field) path := by
  have hcompact : IsCompact (Set.range path) := isCompact_range path.continuous
  obtain ⟨ρ, hρ, hρdomain⟩ :=
    hcompact.exists_cthickening_subset_open hdomain hpath
  let derivativeOperator : IccPath a b X →
      IccPath a b X →L[ℝ] IccPath a b Y :=
    fun nearbyPath => pointwiseCLMBetween (derivativeField.comp nearbyPath)
  have hpost : Continuous (fun nearbyPath : IccPath a b X =>
      derivativeField.comp nearbyPath) :=
    derivativeField.continuous_postcomp
  have hoperatorContinuous : Continuous derivativeOperator := by
    refine ((pointwiseCLMBetweenCLM (X := X) (Y := Y) (a := a) (b := b)).continuous.comp
      hpost).congr fun nearbyPath => ?_
    exact pointwiseCLMBetweenCLM_apply (derivativeField.comp nearbyPath)
  apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).2
  refine ⟨derivativeOperator, ?_, (contDiff_zero.mpr hoperatorContinuous).contDiffAt⟩
  refine ⟨Metric.ball path ρ, Metric.ball_mem_nhds path hρ, ?_⟩
  intro nearbyPath hnearbyPath
  apply hasFDerivAt_compactPostcomp_of_localDerivative
    field derivativeField hdomain hderivative nearbyPath
  rintro state ⟨time, rfl⟩
  apply hρdomain
  apply Metric.mem_cthickening_of_dist_le (nearbyPath time) (path time) ρ
    (Set.range path) ⟨time, rfl⟩
  calc
    dist (nearbyPath time) (path time) ≤ dist nearbyPath path :=
      ContinuousMap.dist_apply_le_dist time
    _ ≤ ρ := le_of_lt hnearbyPath

/-- A continuously extended first and second derivative pair near a compact
path makes the Nemytskii operator `C²` at that path. -/
theorem compactNemytskii_contDiffAt_two_of_localSecondDerivative
    (field : C(X, X)) (derivativeField : C(X, X →L[ℝ] X))
    (secondDerivativeField : C(X, X →L[ℝ] X →L[ℝ] X))
    {domain : Set X} (hdomain : IsOpen domain)
    (hderivative : ∀ state ∈ domain,
      HasFDerivAt field (derivativeField state) state)
    (hsecondDerivative : ∀ state ∈ domain,
      HasFDerivAt derivativeField (secondDerivativeField state) state)
    (path : IccPath a b X) (hpath : Set.range path ⊆ domain) :
    ContDiffAt ℝ 2 (compactNemytskii field) path := by
  letI derivativeGroup : NormedAddCommGroup (X →L[ℝ] X) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI derivativeSpace : NormedSpace ℝ (X →L[ℝ] X) :=
    ContinuousLinearMap.toNormedSpace
  letI derivativePathGroup : NormedAddCommGroup (IccPath a b (X →L[ℝ] X)) :=
    ContinuousMap.instNormedAddCommGroup
  letI derivativePathSpace : NormedSpace ℝ (IccPath a b (X →L[ℝ] X)) :=
    ContinuousMap.normedSpace
  letI derivativePathTopology : TopologicalSpace (IccPath a b (X →L[ℝ] X)) :=
    derivativePathGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI derivativePathAdd : AddCommMonoid (IccPath a b (X →L[ℝ] X)) :=
    derivativePathGroup.toAddCommMonoid
  letI derivativePathModule : Module ℝ (IccPath a b (X →L[ℝ] X)) :=
    derivativePathSpace.toModule
  letI operatorGroup : NormedAddCommGroup
      (IccPath a b X →L[ℝ] IccPath a b X) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI operatorSpace : NormedSpace ℝ
      (IccPath a b X →L[ℝ] IccPath a b X) :=
    ContinuousLinearMap.toNormedSpace
  letI operatorTopology : TopologicalSpace
      (IccPath a b X →L[ℝ] IccPath a b X) :=
    operatorGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI operatorAdd : AddCommMonoid
      (IccPath a b X →L[ℝ] IccPath a b X) :=
    operatorGroup.toAddCommMonoid
  letI operatorModule : Module ℝ
      (IccPath a b X →L[ℝ] IccPath a b X) :=
    operatorSpace.toModule
  have hcompact : IsCompact (Set.range path) := isCompact_range path.continuous
  obtain ⟨ρ, hρ, hρdomain⟩ :=
    hcompact.exists_cthickening_subset_open hdomain hpath
  let derivativeOperator : IccPath a b X →
      IccPath a b X →L[ℝ] IccPath a b X :=
    fun nearbyPath => pointwiseCLM (derivativeField.comp nearbyPath)
  have hpost : ContDiffAt ℝ 1 (compactPostcomp derivativeField) path :=
    compactPostcomp_contDiffAt_of_localDerivative derivativeField secondDerivativeField
      hdomain hsecondDerivative path hpath
  let postLinearMap : IccPath a b (X →L[ℝ] X) →ₗ[ℝ]
      (IccPath a b X →L[ℝ] IccPath a b X) := {
    toFun := fun derivative => pointwiseCLM derivative
    map_add' := by
      intro first second
      ext variation time
      rfl
    map_smul' := by
      intro scalar derivative
      ext variation time
      rfl
  }
  let postLinear : IccPath a b (X →L[ℝ] X) →L[ℝ]
      (IccPath a b X →L[ℝ] IccPath a b X) :=
    LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
      (E := IccPath a b (X →L[ℝ] X))
      (F := IccPath a b X →L[ℝ] IccPath a b X)
      postLinearMap (1 : ℝ) (by
        intro derivative
        change ‖pointwiseCLM (X := X) (a := a) (b := b) derivative‖ ≤
          1 * ‖derivative‖
        simpa only [one_mul] using
          norm_pointwiseCLM_le (X := X) (a := a) (b := b) derivative)
  have hoperator : ContDiffAt ℝ 1 derivativeOperator path := by
    convert hpost.continuousLinearMap_comp postLinear using 1
    funext nearbyPath
    rfl
  apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).2
  refine ⟨derivativeOperator, ?_, hoperator⟩
  refine ⟨Metric.ball path ρ, Metric.ball_mem_nhds path hρ, ?_⟩
  intro nearbyPath hnearbyPath
  apply hasFDerivAt_compactNemytskii_of_localDerivative
    field derivativeField hdomain hderivative nearbyPath
  rintro state ⟨time, rfl⟩
  apply hρdomain
  apply Metric.mem_cthickening_of_dist_le (nearbyPath time) (path time) ρ
    (Set.range path) ⟨time, rfl⟩
  calc
    dist (nearbyPath time) (path time) ≤ dist nearbyPath path :=
      ContinuousMap.dist_apply_le_dist time
    _ ≤ ρ := le_of_lt hnearbyPath

/-- Local `C¹` Nemytskii theorem for a continuously extended field and
continuously extended derivative that form a genuine derivative pair near the
compact path image. -/
theorem compactNemytskii_contDiffAt_of_localDerivative
    (field : C(X, X)) (derivativeField : C(X, X →L[ℝ] X))
    {domain : Set X} (hdomain : IsOpen domain)
    (hderivative : ∀ state ∈ domain,
      HasFDerivAt field (derivativeField state) state)
    (path : IccPath a b X) (hpath : Set.range path ⊆ domain) :
    ContDiffAt ℝ 1 (compactNemytskii field) path := by
  have hcompact : IsCompact (Set.range path) := isCompact_range path.continuous
  obtain ⟨ρ, hρ, hρdomain⟩ :=
    hcompact.exists_cthickening_subset_open hdomain hpath
  let derivativeOperator : IccPath a b X →
      IccPath a b X →L[ℝ] IccPath a b X :=
    fun nearbyPath => pointwiseCLM (derivativeField.comp nearbyPath)
  have hpost : Continuous (fun nearbyPath : IccPath a b X =>
      derivativeField.comp nearbyPath) :=
    derivativeField.continuous_postcomp
  have hoperatorContinuous : Continuous derivativeOperator := by
    refine ((pointwiseCLMCLM (X := X) (a := a) (b := b)).continuous.comp hpost).congr
      fun nearbyPath => ?_
    exact pointwiseCLMCLM_apply (derivativeField.comp nearbyPath)
  apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).2
  refine ⟨derivativeOperator, ?_, (contDiff_zero.mpr hoperatorContinuous).contDiffAt⟩
  refine ⟨Metric.ball path ρ, Metric.ball_mem_nhds path hρ, ?_⟩
  intro nearbyPath hnearbyPath
  apply hasFDerivAt_compactNemytskii_of_localDerivative
    field derivativeField hdomain hderivative nearbyPath
  rintro state ⟨time, rfl⟩
  apply hρdomain
  apply Metric.mem_cthickening_of_dist_le (nearbyPath time) (path time) ρ
    (Set.range path) ⟨time, rfl⟩
  calc
    dist (nearbyPath time) (path time) ≤ dist nearbyPath path :=
      ContinuousMap.dist_apply_le_dist time
    _ ≤ ρ := le_of_lt hnearbyPath

/-- If the compact Nemytskii map is differentiable, its derivative is necessarily
the pointwise action of the derivative of the field. -/
theorem fderiv_compactNemytskii_eq (field : C(X, X))
    (hfield : ContDiff ℝ 1 field) {path : IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) path) :
    fderiv ℝ (compactNemytskii field) path =
      compactNemytskiiDerivative field hfield path := by
  apply ContinuousLinearMap.ext
  intro variation
  apply ContinuousMap.ext
  intro time
  let evaluation : IccPath a b X →L[ℝ] X := ContinuousMap.evalCLM ℝ time
  have hleft := evaluation.hasFDerivAt.comp path
    (hnemytskii.differentiableAt one_ne_zero).hasFDerivAt
  have hright :=
    (hfield.differentiable one_ne_zero (path time)).hasFDerivAt.comp path
      evaluation.hasFDerivAt
  have hright' : HasFDerivAt (evaluation ∘ compactNemytskii field)
      (fderiv ℝ field (path time) ∘L evaluation) path :=
    hright.congr_of_eventuallyEq (Filter.Eventually.of_forall fun curve => rfl)
  have hderivatives :
      evaluation ∘L fderiv ℝ (compactNemytskii field) path =
        fderiv ℝ field (path time) ∘L evaluation := by
    exact hleft.unique hright'
  have happly := congrArg (fun linear => linear variation) hderivatives
  simpa only [evaluation, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    compactNemytskiiDerivative_apply_apply] using happly

theorem compactPicardOperator_lipschitz_path [CompleteSpace X] (t₀ : Icc a b)
    (field : C(X, X))
    {lipschitzConstant : ℝ≥0} (hfield : LipschitzWith lipschitzConstant field)
    (initial : X) :
    LipschitzWith (intervalLength hab * lipschitzConstant)
      (fun path : IccPath a b X => compactPicardOperator hab t₀ field (initial, path)) := by
  have hintegral : LipschitzWith (intervalLength hab)
      (picardIntegralCLM (X := X) hab t₀) :=
    ContinuousLinearMap.lipschitzWith_of_opNorm_le (by
      simpa using norm_picardIntegralCLM_le (X := X) hab t₀)
  have hcomposite := hintegral.comp (compactNemytskii_lipschitz field hfield)
  have hconstant : LipschitzWith 0
      (fun _ : IccPath a b X => ContinuousMap.const (Icc a b) initial) :=
    LipschitzWith.const _
  simpa only [compactPicardOperator, Function.comp_apply, zero_add] using
    hconstant.add hcomposite

/-- Once the Nemytskii map is known to be `C¹` at a path, the corresponding
compact-interval Picard operator is `C¹` at the initial-state/path pair. -/
theorem compactPicardOperator_contDiffAt [CompleteSpace X] (t₀ : Icc a b)
    (field : C(X, X))
    {initial : X} {path : IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) path) :
    ContDiffAt ℝ 1 (compactPicardOperator hab t₀ field) (initial, path) := by
  have hinitial : ContDiffAt ℝ 1
      (fun initialPath : X × IccPath a b X =>
        ContinuousMap.const (Icc a b) initialPath.1) (initial, path) := by
    convert contDiffAt_fst.continuousLinearMap_comp
      (ContinuousLinearMap.const ℝ (Icc a b) : X →L[ℝ] IccPath a b X) using 1
    ext initialPath time
    exact ContinuousLinearMap.const_apply_apply ℝ (Icc a b) initialPath.1 time
  have hintegral : ContDiffAt ℝ 1
      (fun initialPath : X × IccPath a b X =>
        picardIntegralCLM hab t₀ (compactNemytskii field initialPath.2)) (initial, path) := by
    have hcomposition : ContDiffAt ℝ 1
        (fun initialPath : X × IccPath a b X => compactNemytskii field initialPath.2)
        (initial, path) :=
      hnemytskii.comp (initial, path) contDiffAt_snd
    convert hcomposition.continuousLinearMap_comp (picardIntegralCLM hab t₀) using 1
    rfl
  exact hinitial.add hintegral

/-- Picard's operator has every differentiability order carried by its
Nemytskii term. -/
theorem compactPicardOperator_contDiffAt_of_order [CompleteSpace X]
    (t₀ : Icc a b) (field : C(X, X)) {initial : X} {path : IccPath a b X}
    {n : ℕ∞ω} (hnemytskii : ContDiffAt ℝ n (compactNemytskii field) path) :
    ContDiffAt ℝ n (compactPicardOperator hab t₀ field) (initial, path) := by
  have hinitial : ContDiffAt ℝ n
      (fun initialPath : X × IccPath a b X =>
        ContinuousMap.const (Icc a b) initialPath.1) (initial, path) := by
    convert contDiffAt_fst.continuousLinearMap_comp
      (ContinuousLinearMap.const ℝ (Icc a b) : X →L[ℝ] IccPath a b X) using 1
    ext initialPath time
    exact ContinuousLinearMap.const_apply_apply ℝ (Icc a b) initialPath.1 time
  have hintegral : ContDiffAt ℝ n
      (fun initialPath : X × IccPath a b X =>
        picardIntegralCLM hab t₀ (compactNemytskii field initialPath.2))
      (initial, path) := by
    have hcomposition : ContDiffAt ℝ n
        (fun initialPath : X × IccPath a b X => compactNemytskii field initialPath.2)
        (initial, path) :=
      hnemytskii.comp (initial, path) contDiffAt_snd
    convert hcomposition.continuousLinearMap_comp (picardIntegralCLM hab t₀) using 1
    rfl
  exact hinitial.add hintegral

/-- The state derivative of the Picard operator is bounded by
`(b - a) * L` whenever the field is `L`-Lipschitz. -/
theorem norm_fderiv_compactPicardOperator_comp_inr_le [CompleteSpace X]
    (t₀ : Icc a b) (field : C(X, X)) {lipschitzConstant : ℝ≥0}
    (hfield : LipschitzWith lipschitzConstant field)
    {initial : X} {path : IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) path) :
    ‖fderiv ℝ (compactPicardOperator hab t₀ field) (initial, path) ∘L
        ContinuousLinearMap.inr ℝ X (IccPath a b X)‖ ≤
      (intervalLength hab * lipschitzConstant : ℝ≥0) := by
  have hproduct := (hasFDerivAt_const (𝕜 := ℝ) initial path).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) path)
  have hoperator : DifferentiableAt ℝ (compactPicardOperator hab t₀ field) (initial, path) :=
    (compactPicardOperator_contDiffAt hab t₀ field hnemytskii).differentiableAt one_ne_zero
  have hslice := hoperator.hasFDerivAt.comp path hproduct
  have hbound := hslice.le_of_lipschitz
    (compactPicardOperator_lipschitz_path hab t₀ field hfield initial)
  convert hbound using 1
  congr 1

/-- The path derivative of the compact Picard operator is Volterra
integration composed with the pointwise Nemytskii derivative. -/
theorem fderiv_compactPicardOperator_comp_inr_eq [CompleteSpace X]
    (t₀ : Icc a b) (field : C(X, X))
    {initial : X} {path : IccPath a b X}
    {nemytskiiDerivative : IccPath a b X →L[ℝ] IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) path)
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      nemytskiiDerivative path) :
    fderiv ℝ (compactPicardOperator hab t₀ field) (initial, path) ∘L
        ContinuousLinearMap.inr ℝ X (IccPath a b X) =
      picardIntegralCLM hab t₀ ∘L nemytskiiDerivative := by
  have hproduct := (hasFDerivAt_const (𝕜 := ℝ) initial path).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) path)
  have hoperator : DifferentiableAt ℝ (compactPicardOperator hab t₀ field) (initial, path) :=
    (compactPicardOperator_contDiffAt hab t₀ field hnemytskii).differentiableAt one_ne_zero
  have hleft := hoperator.hasFDerivAt.comp path hproduct
  have hconstant : HasFDerivAt
      (fun _ : IccPath a b X => ContinuousMap.const (Icc a b) initial) 0 path :=
    hasFDerivAt_const (𝕜 := ℝ) (ContinuousMap.const (Icc a b) initial) path
  have hintegral := (picardIntegralCLM hab t₀).hasFDerivAt.comp path hnemytskiiDerivative
  have hright := (hconstant.add hintegral).congr_of_eventuallyEq
    (f₁ := compactPicardOperator hab t₀ field ∘ Prod.mk initial)
    (Filter.Eventually.of_forall fun nearbyPath => by
      rfl)
  exact hleft.unique (by simpa only [zero_add] using hright)

/-- Differentiating a selected compact Picard fixed point gives the
linearized Volterra equation. -/
theorem fderiv_selected_compactPicard_fixedPoint_eq [CompleteSpace X]
    (t₀ : Icc a b) (field : C(X, X))
    {selected : X → IccPath a b X} {initial : X}
    {nemytskiiDerivative : IccPath a b X →L[ℝ] IccPath a b X}
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      nemytskiiDerivative (selected initial))
    (hselected : ContDiffAt ℝ 1 selected initial)
    (hfixed : ∀ᶠ nearbyInitial in 𝓝 initial,
      compactPicardOperator hab t₀ field (nearbyInitial, selected nearbyInitial) =
        selected nearbyInitial) (direction : X) :
    fderiv ℝ selected initial direction =
      ContinuousMap.const (Icc a b) direction +
        picardIntegralCLM hab t₀
          (nemytskiiDerivative (fderiv ℝ selected initial direction)) := by
  let constantDerivative : X × IccPath a b X →L[ℝ] IccPath a b X :=
    (ContinuousLinearMap.const ℝ (Icc a b)).comp
      (ContinuousLinearMap.fst ℝ X (IccPath a b X))
  let integralDerivative : X × IccPath a b X →L[ℝ] IccPath a b X :=
    picardIntegralCLM hab t₀ ∘L nemytskiiDerivative ∘L
      ContinuousLinearMap.snd ℝ X (IccPath a b X)
  have hconstant : HasFDerivAt
      (fun initialPath : X × IccPath a b X =>
        ContinuousMap.const (Icc a b) initialPath.1)
      constantDerivative (initial, selected initial) := by
    exact (ContinuousLinearMap.const ℝ (Icc a b)).hasFDerivAt.comp
      (initial, selected initial)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (initial, selected initial)))
  have hintegral : HasFDerivAt
      (fun initialPath : X × IccPath a b X =>
        picardIntegralCLM hab t₀ (compactNemytskii field initialPath.2))
      integralDerivative (initial, selected initial) := by
    have hcomposition := hnemytskiiDerivative.comp (initial, selected initial)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (initial, selected initial)))
    exact ((picardIntegralCLM hab t₀).hasFDerivAt.comp
      (initial, selected initial) hcomposition).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
  have hoperator : HasFDerivAt (compactPicardOperator hab t₀ field)
      (constantDerivative + integralDerivative) (initial, selected initial) := by
    exact (hconstant.add hintegral).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hselectedDerivative :=
    (hselected.differentiableAt one_ne_zero).hasFDerivAt
  have hgraph := (hasFDerivAt_id (𝕜 := ℝ) (x := initial)).prodMk hselectedDerivative
  have hcomposed := hoperator.comp initial hgraph
  have hfixedDerivative := hselectedDerivative.congr_of_eventuallyEq hfixed
  have hderivativeEq := (hcomposed.unique hfixedDerivative).symm
  have happly := DFunLike.congr_fun hderivativeEq direction
  change fderiv ℝ selected initial direction =
    (ContinuousLinearMap.const ℝ (Icc a b)) direction +
      picardIntegralCLM hab t₀
        (nemytskiiDerivative (fderiv ℝ selected initial direction)) at happly
  exact happly

/-- Curry a derivative with values in compact paths into a continuous path of
continuous linear maps.  Finite-dimensionality of the source upgrades
pointwise continuity to operator-norm continuity. -/
noncomputable def initialVariationPath [FiniteDimensional ℝ X]
    (selectedDerivative : X →L[ℝ] IccPath a b X) :
    C(Icc a b, X →L[ℝ] X) where
  toFun time := ContinuousMap.evalCLM ℝ time ∘L selectedDerivative
  continuous_toFun := by
    rw [continuous_clm_apply]
    intro direction
    simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using
      (selectedDerivative direction).continuous

@[simp]
theorem initialVariationPath_apply [FiniteDimensional ℝ X]
    (selectedDerivative : X →L[ℝ] IccPath a b X) (time : Icc a b)
    (direction : X) :
    initialVariationPath selectedDerivative time direction =
      selectedDerivative direction time :=
  rfl

/-- The initial-state derivative of a selected Picard fixed point satisfies
the operator-valued Volterra variational equation. -/
theorem initialVariationPath_integralEquation [CompleteSpace X]
    [FiniteDimensional ℝ X] (t₀ : Icc a b) (field : C(X, X))
    (derivativeField : C(X, X →L[ℝ] X))
    {selected : X → IccPath a b X} {initial : X}
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      (pointwiseCLM (derivativeField.comp (selected initial))) (selected initial))
    (hselected : ContDiffAt ℝ 1 selected initial)
    (hfixed : ∀ᶠ nearbyInitial in 𝓝 initial,
      compactPicardOperator hab t₀ field (nearbyInitial, selected nearbyInitial) =
        selected nearbyInitial) (time : Icc a b) :
    initialVariationPath (fderiv ℝ selected initial) time =
      1 + ∫ s : ℝ in (t₀ : ℝ)..time,
        derivativeField (extendIcc hab (selected initial) s) ∘L
          initialVariationPath (fderiv ℝ selected initial) (projIcc a b hab s) := by
  let variation := initialVariationPath (fderiv ℝ selected initial)
  let integrand : ℝ → X →L[ℝ] X := fun s =>
    derivativeField (extendIcc hab (selected initial) s) ∘L
      variation (projIcc a b hab s)
  have hintegrandContinuous : Continuous integrand := by
    apply ((ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
      ((derivativeField.continuous.comp (continuous_extendIcc hab (selected initial))).prodMk
        (variation.continuous.comp continuous_projIcc))).congr
    intro s
    rfl
  have hintegrandIntegrable : IntervalIntegrable integrand MeasureTheory.volume
      (t₀ : ℝ) time :=
    hintegrandContinuous.intervalIntegrable _ _
  ext direction
  have hlinearized := fderiv_selected_compactPicard_fixedPoint_eq
    hab t₀ field hnemytskiiDerivative hselected hfixed direction
  have happly := DFunLike.congr_fun hlinearized time
  change fderiv ℝ selected initial direction time =
    ((1 : X →L[ℝ] X) + ∫ s : ℝ in (t₀ : ℝ)..time, integrand s) direction
  rw [add_apply, one_apply_eq_self,
    ContinuousLinearMap.intervalIntegral_apply hintegrandIntegrable direction]
  change fderiv ℝ selected initial direction time = direction +
    ∫ s : ℝ in (t₀ : ℝ)..time, integrand s direction
  change fderiv ℝ selected initial direction time = direction +
    picardIntegralCLM hab t₀
      (pointwiseCLM (derivativeField.comp (selected initial))
        (fderiv ℝ selected initial direction)) time at happly
  rw [happly]
  congr 1

/-- Extend an initial-variation path to the real line by projection onto its
compact time interval. -/
noncomputable def initialVariationExtension [FiniteDimensional ℝ X]
    (selectedDerivative : X →L[ℝ] IccPath a b X) : ℝ → X →L[ℝ] X :=
  fun time => initialVariationPath selectedDerivative (projIcc a b hab time)

/-- The operator-valued initial variation differentiates in time to the
linearized vector field on the certified compact interval. -/
theorem initialVariationExtension_hasDerivWithinAt [CompleteSpace X]
    [FiniteDimensional ℝ X] (t₀ : Icc a b) (field : C(X, X))
    (derivativeField : C(X, X →L[ℝ] X))
    {selected : X → IccPath a b X} {initial : X}
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      (pointwiseCLM (derivativeField.comp (selected initial))) (selected initial))
    (hselected : ContDiffAt ℝ 1 selected initial)
    (hfixed : ∀ᶠ nearbyInitial in 𝓝 initial,
      compactPicardOperator hab t₀ field (nearbyInitial, selected nearbyInitial) =
        selected nearbyInitial) {time : ℝ} (htime : time ∈ Icc a b) :
    HasDerivWithinAt
      (initialVariationExtension hab (fderiv ℝ selected initial))
      (derivativeField (selected initial ⟨time, htime⟩) ∘L
        initialVariationPath (fderiv ℝ selected initial) ⟨time, htime⟩)
      (Icc a b) time := by
  let variation := initialVariationPath (fderiv ℝ selected initial)
  let integrand : ℝ → X →L[ℝ] X := fun s =>
    derivativeField (extendIcc hab (selected initial) s) ∘L
      variation (projIcc a b hab s)
  have hintegrandContinuous : Continuous integrand := by
    apply ((ContinuousLinearMap.compL ℝ X X X).continuous₂.comp
      ((derivativeField.continuous.comp (continuous_extendIcc hab (selected initial))).prodMk
        (variation.continuous.comp continuous_projIcc))).congr
    intro s
    rfl
  let primitive : ℝ → X →L[ℝ] X := fun upper =>
    1 + ∫ s : ℝ in (t₀ : ℝ)..upper, integrand s
  have hprimitive : HasDerivAt primitive (integrand time) time := by
    apply HasDerivAt.const_add (1 : X →L[ℝ] X)
    exact intervalIntegral.integral_hasDerivAt_right
      (hintegrandContinuous.intervalIntegrable _ _)
      hintegrandContinuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hintegrandContinuous.continuousAt
  have heq : ∀ point ∈ Icc a b,
      initialVariationExtension hab (fderiv ℝ selected initial) point = primitive point := by
    intro point hpoint
    rw [initialVariationExtension, Set.projIcc_of_mem hab hpoint]
    exact initialVariationPath_integralEquation hab t₀ field derivativeField
      hnemytskiiDerivative hselected hfixed ⟨point, hpoint⟩
  have hwithin := hprimitive.hasDerivWithinAt.congr heq (heq time htime)
  simpa only [integrand, variation, extendIcc, Set.projIcc_of_mem hab htime] using hwithin

theorem norm_fderiv_compactPicardOperator_comp_inr_le_of_localDerivative
    [CompleteSpace X] (t₀ : Icc a b) (field : C(X, X))
    {initial : X} {path : IccPath a b X}
    {nemytskiiDerivative : IccPath a b X →L[ℝ] IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) path)
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      nemytskiiDerivative path) :
    ‖fderiv ℝ (compactPicardOperator hab t₀ field) (initial, path) ∘L
        ContinuousLinearMap.inr ℝ X (IccPath a b X)‖ ≤
      (b - a) * ‖nemytskiiDerivative‖ := by
  rw [fderiv_compactPicardOperator_comp_inr_eq hab t₀ field
    hnemytskii hnemytskiiDerivative]
  calc
    ‖picardIntegralCLM hab t₀ ∘L nemytskiiDerivative‖ ≤
        ‖picardIntegralCLM (X := X) hab t₀‖ * ‖nemytskiiDerivative‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (b - a) * ‖nemytskiiDerivative‖ :=
      mul_le_mul_of_nonneg_right (norm_picardIntegralCLM_le (X := X) hab t₀)
        (norm_nonneg nemytskiiDerivative)

/-- Local-derivative version of the selected compact Picard fixed-point
theorem.  Its contraction hypothesis only bounds the derivative along the
chosen compact path. -/
theorem contDiffAt_selected_compactPicard_fixedPoint_of_localDerivative
    [CompleteSpace X] (t₀ : Icc a b) (field : C(X, X))
    {selected : X → IccPath a b X} {initial : X}
    {nemytskiiDerivative : IccPath a b X →L[ℝ] IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) (selected initial))
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      nemytskiiDerivative (selected initial))
    (hselected : ContinuousAt selected initial)
    (hfixed₀ : compactPicardOperator hab t₀ field (initial, selected initial) =
      selected initial)
    (hfixed : ∀ᶠ nearbyInitial in 𝓝 initial,
      compactPicardOperator hab t₀ field (nearbyInitial, selected nearbyInitial) =
        selected nearbyInitial)
    (hshort : (b - a) * ‖nemytskiiDerivative‖ < 1) :
    ContDiffAt ℝ 1 selected initial := by
  apply contDiffAt_selected_fixedPoint
    (compactPicardOperator_contDiffAt hab t₀ field hnemytskii)
    hselected hfixed₀ hfixed
  exact lt_of_le_of_lt
    (norm_fderiv_compactPicardOperator_comp_inr_le_of_localDerivative
      hab t₀ field hnemytskii hnemytskiiDerivative) hshort

/-- Second-order version of the selected compact Picard fixed-point theorem. -/
theorem contDiffAt_two_selected_compactPicard_fixedPoint_of_localDerivative
    [CompleteSpace X] (t₀ : Icc a b) (field : C(X, X))
    {selected : X → IccPath a b X} {initial : X}
    {nemytskiiDerivative : IccPath a b X →L[ℝ] IccPath a b X}
    (hnemytskii : ContDiffAt ℝ 2 (compactNemytskii field) (selected initial))
    (hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      nemytskiiDerivative (selected initial))
    (hselected : ContinuousAt selected initial)
    (hfixed₀ : compactPicardOperator hab t₀ field (initial, selected initial) =
      selected initial)
    (hfixed : ∀ᶠ nearbyInitial in 𝓝 initial,
      compactPicardOperator hab t₀ field (nearbyInitial, selected nearbyInitial) =
        selected nearbyInitial)
    (hshort : (b - a) * ‖nemytskiiDerivative‖ < 1) :
    ContDiffAt ℝ 2 selected initial := by
  apply contDiffAt_selected_fixedPoint_of_order
    (compactPicardOperator_contDiffAt_of_order hab t₀ field hnemytskii)
    (by norm_num) hselected hfixed₀ hfixed
  exact lt_of_le_of_lt
    (norm_fderiv_compactPicardOperator_comp_inr_le_of_localDerivative
      hab t₀ field (hnemytskii.of_le (by norm_num)) hnemytskiiDerivative) hshort

/-- A continuous selected family of compact-interval Picard fixed points is `C¹`
in its initial state once the Nemytskii map is `C¹` at the selected path and the
usual short-time contraction inequality holds. -/
theorem contDiffAt_selected_compactPicard_fixedPoint [CompleteSpace X]
    (t₀ : Icc a b) (field : C(X, X)) {lipschitzConstant : ℝ≥0}
    (hfield : LipschitzWith lipschitzConstant field)
    {selected : X → IccPath a b X} {initial : X}
    (hnemytskii : ContDiffAt ℝ 1 (compactNemytskii field) (selected initial))
    (hselected : ContinuousAt selected initial)
    (hfixed₀ : compactPicardOperator hab t₀ field (initial, selected initial) = selected initial)
    (hfixed : ∀ᶠ nearbyInitial in 𝓝 initial,
      compactPicardOperator hab t₀ field (nearbyInitial, selected nearbyInitial) =
        selected nearbyInitial)
    (hshort : (intervalLength hab * lipschitzConstant : ℝ≥0) < 1) :
    ContDiffAt ℝ 1 selected initial := by
  apply contDiffAt_selected_fixedPoint
    (compactPicardOperator_contDiffAt hab t₀ field hnemytskii) hselected hfixed₀ hfixed
  exact lt_of_le_of_lt
    (norm_fderiv_compactPicardOperator_comp_inr_le hab t₀ field hfield hnemytskii)
    (by exact_mod_cast hshort)

end CompactPicard

end Submission.DifferentiableFlow
