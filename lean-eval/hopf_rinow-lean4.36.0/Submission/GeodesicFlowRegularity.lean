import Submission.GeodesicFlowCompact
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial

open Bundle Metric Set
open scoped NNReal ContDiff Manifold Topology Interval

namespace Submission.GeodesicFlow

attribute [local irreducible] Real.instMul Real.instAdd Real.instNeg Real.instSub Real.instInv
  Real.instZero Real.instOne
attribute [local irreducible] fderiv fderivWithin


open Submission.DifferentiableFlow
open Submission.GeodesicFlowCompact

set_option synthInstance.maxHeartbeats 100000 in

/-- The chart-local geodesic flow has `C²` dependence on its initial state,
after shrinking the compact time interval.  The selected family is made total
by a closed-ball fallback, but agrees with the actual flow on a neighborhood
of the distinguished initial state. -/
theorem localFlow_contDiff_initial_core_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε), ∃ r : ℝ≥0, 0 < r ∧
      ∃ flow : (E × E) × ℝ → E × E,
      ∃ field : C(E × E, E × E),
      ∃ derivativeField : C(E × E, (E × E) →L[ℝ] (E × E)),
      ∃ secondDerivativeField :
        C(E × E, (E × E) →L[ℝ] (E × E) →L[ℝ] (E × E)),
      ∃ localDomain : Set (E × E),
      ∃ selected : (E × E) → IccPath (t₀ - ε) (t₀ + ε) (E × E),
        IsOpen localDomain ∧
        localDomain ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E) ∧
        (∀ state ∈ localDomain,
          field state = GeodesicODE.coordinateField I M p state) ∧
        (∀ state ∈ localDomain,
          HasFDerivAt field (derivativeField state) state) ∧
        (∀ state ∈ localDomain,
          HasFDerivAt derivativeField (secondDerivativeField state) state) ∧
        ContDiffAt ℝ 2 selected state₀ ∧
        (∀ time : Icc (t₀ - ε) (t₀ + ε),
          selected state₀ time ∈ localDomain) ∧
        ∀ᶠ initial in 𝓝 state₀,
          flow (initial, t₀) = initial ∧
          (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (initial, s))
              (GeodesicODE.coordinateField I M p (flow (initial, time)))
              (Icc (t₀ - ε) (t₀ + ε)) time) ∧
          (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (initial, s))
              (field (flow (initial, time)))
              (Icc (t₀ - ε) (t₀ + ε)) time) ∧
          (∀ time : Icc (t₀ - ε) (t₀ + ε),
            selected initial time ∈ localDomain) ∧
          (∀ time : Icc (t₀ - ε) (t₀ + ε),
            selected initial time = flow (initial, time)) ∧
          compactPicardOperator (by linarith)
              ⟨t₀, by constructor <;> linarith⟩ field
              (initial, selected initial) = selected initial := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨εBig, hεBig, r, hr, flow, field, derivativeField, secondDerivativeField,
      localDomain,
      selectedBig, hflow, hcontinuous, hselectedBig, hselectedContinuous,
      hfieldSelected, hlocalOpen, hlocalChart, hfieldLocal, hselectedLocal, hfieldDerivative,
      hsecondFieldDerivative, hnemytskiiBig, hfixedBig⟩ :=
    exists_actualCoordinate_selected_compactPicard_two I M p state₀ hstate₀ t₀
  let center : closedBall state₀ r :=
    ⟨state₀, mem_closedBall_self r.coe_nonneg⟩
  let derivativeBound : ℝ := ‖derivativeField.comp (selectedBig center)‖
  let denominator : ℝ := 4 * (εBig + 1) * (derivativeBound + 1)
  let ε : ℝ := εBig / denominator
  have hderivativeBound : 0 ≤ derivativeBound := by
    exact norm_nonneg (derivativeField.comp (selectedBig center))
  have hdenominator : 0 < denominator := by
    dsimp [denominator]
    positivity
  have hdenominatorOne : 1 ≤ denominator := by
    dsimp [denominator]
    nlinarith
  have hε : 0 < ε := div_pos hεBig hdenominator
  have hεle : ε ≤ εBig := by
    dsimp [ε]
    exact div_le_self hεBig.le hdenominatorOne
  have hab : t₀ - ε ≤ t₀ + ε := by linarith
  let time₀ : Icc (t₀ - ε) (t₀ + ε) :=
    ⟨t₀, by constructor <;> linarith⟩
  let includeTime : Icc (t₀ - ε) (t₀ + ε) → Icc (t₀ - εBig) (t₀ + εBig) :=
    fun time => ⟨time, by constructor <;> linarith [time.2.1, time.2.2]⟩
  have htimeSubset : Icc (t₀ - ε) (t₀ + ε) ⊆
      Icc (t₀ - εBig) (t₀ + εBig) := by
    intro time htime
    constructor <;> linarith [htime.1, htime.2]
  have hcontinuousSmall : ContinuousOn flow
      (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) :=
    hcontinuous.mono fun stateTime hstateTime =>
      ⟨hstateTime.1, htimeSubset hstateTime.2⟩
  let selectedSmall : closedBall state₀ r →
      IccPath (t₀ - ε) (t₀ + ε) (E × E) :=
    selectedPath flow state₀ r hcontinuousSmall
  have hselectedSmallContinuous : Continuous selectedSmall :=
    continuous_selectedPath hab flow state₀ r hcontinuousSmall
  have hselectedSmallApply (initial : closedBall state₀ r)
      (time : Icc (t₀ - ε) (t₀ + ε)) :
      selectedSmall initial time = flow (initial, time) :=
    rfl
  have hselectedSmallLocal (initial : closedBall state₀ r)
      (time : Icc (t₀ - ε) (t₀ + ε)) :
      selectedSmall initial time ∈ localDomain := by
    rw [hselectedSmallApply, ← hselectedBig initial (includeTime time)]
    exact hselectedLocal initial (includeTime time)
  have hnemytskiiSmall (initial : closedBall state₀ r) :
      ContDiffAt ℝ 2 (compactNemytskii field) (selectedSmall initial) := by
    apply compactNemytskii_contDiffAt_two_of_localSecondDerivative
      field derivativeField secondDerivativeField hlocalOpen
      hfieldDerivative hsecondFieldDerivative
    rintro point ⟨time, rfl⟩
    exact hselectedSmallLocal initial time
  have hnemytskiiDerivativeSmall (initial : closedBall state₀ r) :
      HasFDerivAt (compactNemytskii field)
        (pointwiseCLM (derivativeField.comp (selectedSmall initial)))
        (selectedSmall initial) := by
    apply hasFDerivAt_compactNemytskii_of_localDerivative
      field derivativeField hlocalOpen hfieldDerivative
    rintro point ⟨time, rfl⟩
    exact hselectedSmallLocal initial time
  have hfixedSmall (initial : closedBall state₀ r) :
      compactPicardOperator hab time₀ field (initial, selectedSmall initial) =
        selectedSmall initial := by
    apply compactPicardOperator_selectedPath_fixed hab time₀ field
      flow state₀ r hcontinuousSmall initial (hflow initial).1
    intro time htime
    have htimeBig := htimeSubset htime
    have hderiv := ((hflow initial).2 time htimeBig).mono htimeSubset
    have hfieldFlow : field (flow (initial, time)) =
        GeodesicODE.coordinateField I M p (flow (initial, time)) := by
      rw [← hselectedBig initial ⟨time, htimeBig⟩]
      exact hfieldSelected initial ⟨time, htimeBig⟩
    rw [hfieldFlow]
    exact hderiv
  have hderivativePathNorm :
      ‖derivativeField.comp (selectedSmall center)‖ ≤ derivativeBound := by
    refine (ContinuousMap.norm_le (derivativeField.comp (selectedSmall center))
      hderivativeBound).2 fun time => ?_
    have hpathValue : selectedSmall center time = selectedBig center (includeTime time) := by
      rw [hselectedSmallApply, hselectedBig center (includeTime time)]
    rw [ContinuousMap.comp_apply, hpathValue]
    exact ContinuousMap.norm_coe_le_norm
      (derivativeField.comp (selectedBig center)) (includeTime time)
  have hnemytskiiDerivativeNorm :
      ‖pointwiseCLM (derivativeField.comp (selectedSmall center))‖ ≤
        derivativeBound :=
    (norm_pointwiseCLM_le (derivativeField.comp (selectedSmall center))).trans
      hderivativePathNorm
  have hshortBound : 2 * ε * derivativeBound < 1 := by
    have hratio : 2 * εBig * derivativeBound / denominator < 1 := by
      rw [div_lt_one hdenominator]
      dsimp [denominator]
      nlinarith
    calc
      2 * ε * derivativeBound = 2 * εBig * derivativeBound / denominator := by
        dsimp [ε]
        field_simp [ne_of_gt hdenominator]
      _ < 1 := hratio
  have hshort : ((t₀ + ε) - (t₀ - ε)) *
      ‖pointwiseCLM (derivativeField.comp (selectedSmall center))‖ < 1 := by
    rw [show (t₀ + ε) - (t₀ - ε) = 2 * ε by ring]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hnemytskiiDerivativeNorm (by positivity)) hshortBound
  let selected : (E × E) → IccPath (t₀ - ε) (t₀ + ε) (E × E) :=
    fun initial => selectedSmall (closedBallFallback state₀ r initial)
  have hselected_of_mem (initial : E × E) (hinitial : initial ∈ closedBall state₀ r) :
      selected initial = selectedSmall (⟨initial, hinitial⟩ : closedBall state₀ r) := by
    simp only [selected]
    rw [closedBallFallback_of_mem state₀ r initial hinitial]
  have hstate₀Ball : state₀ ∈ ball state₀ r := by
    simpa [Metric.mem_ball] using hr
  have hstate₀Closed : state₀ ∈ closedBall state₀ r :=
    mem_closedBall_self r.coe_nonneg
  have hselectedContinuousAt : ContinuousAt selected state₀ :=
    hselectedSmallContinuous.continuousAt.comp'
      (continuousAt_closedBallFallback state₀ r hstate₀Ball)
  have hselectedCenter : selected state₀ = selectedSmall center := by
    rw [hselected_of_mem state₀ hstate₀Closed]
  have hfixedAt : compactPicardOperator hab time₀ field (state₀, selected state₀) =
      selected state₀ := by
    rw [hselectedCenter]
    exact hfixedSmall center
  have hfixedEventually : ∀ᶠ initial in 𝓝 state₀,
      compactPicardOperator hab time₀ field (initial, selected initial) =
        selected initial := by
    filter_upwards [isOpen_ball.mem_nhds hstate₀Ball] with initial hinitial
    have hinitialClosed : initial ∈ closedBall state₀ r :=
      Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hinitial))
    rw [hselected_of_mem initial hinitialClosed]
    exact hfixedSmall (⟨initial, hinitialClosed⟩ : closedBall state₀ r)
  have hnemytskiiAt : ContDiffAt ℝ 2 (compactNemytskii field) (selected state₀) := by
    rw [hselectedCenter]
    exact hnemytskiiSmall center
  have hnemytskiiDerivativeAt : HasFDerivAt (compactNemytskii field)
      (pointwiseCLM (derivativeField.comp (selectedSmall center)))
      (selected state₀) := by
    rw [hselectedCenter]
    exact hnemytskiiDerivativeSmall center
  have hselectedContDiff : ContDiffAt ℝ 2 selected state₀ :=
    contDiffAt_two_selected_compactPicard_fixedPoint_of_localDerivative
      hab time₀ field hnemytskiiAt hnemytskiiDerivativeAt
      hselectedContinuousAt hfixedAt hfixedEventually hshort
  refine ⟨ε, hε, r, hr, flow, field, derivativeField, secondDerivativeField,
    localDomain, selected, hlocalOpen, hlocalChart, hfieldLocal, hfieldDerivative,
    hsecondFieldDerivative, hselectedContDiff, ?_, ?_⟩
  · intro time
    rw [hselectedCenter]
    exact hselectedSmallLocal center time
  · filter_upwards [isOpen_ball.mem_nhds hstate₀Ball] with initial hinitial
    have hinitialClosed : initial ∈ closedBall state₀ r :=
      Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hinitial))
    let initial' : closedBall state₀ r := ⟨initial, hinitialClosed⟩
    refine ⟨(hflow initial').1, ?_, ?_, ?_, ?_, ?_⟩
    · intro time htime
      exact ((hflow initial').2 time (htimeSubset htime)).mono htimeSubset
    · intro time htime
      have hactual := ((hflow initial').2 time (htimeSubset htime)).mono htimeSubset
      have hfieldFlow : field (flow (initial, time)) =
          GeodesicODE.coordinateField I M p (flow (initial, time)) := by
        rw [← hselectedBig initial' (includeTime ⟨time, htime⟩)]
        exact hfieldSelected initial' (includeTime ⟨time, htime⟩)
      rw [hfieldFlow]
      exact hactual
    · intro time
      rw [hselected_of_mem initial hinitialClosed]
      exact hselectedSmallLocal initial' time
    · intro time
      rw [hselected_of_mem initial hinitialClosed]
      exact hselectedSmallApply initial' time
    · rw [hselected_of_mem initial hinitialClosed]
      exact hfixedSmall initial'

/-- The lower-order local-flow core, retained with its original existential
result shape. -/
theorem localFlow_contDiff_initial_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε), ∃ r : ℝ≥0, 0 < r ∧
      ∃ flow : (E × E) × ℝ → E × E,
      ∃ field : C(E × E, E × E),
      ∃ derivativeField : C(E × E, (E × E) →L[ℝ] (E × E)),
      ∃ localDomain : Set (E × E),
      ∃ selected : (E × E) → IccPath (t₀ - ε) (t₀ + ε) (E × E),
        IsOpen localDomain ∧
        localDomain ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E) ∧
        (∀ state ∈ localDomain,
          field state = GeodesicODE.coordinateField I M p state) ∧
        (∀ state ∈ localDomain,
          HasFDerivAt field (derivativeField state) state) ∧
        ContDiffAt ℝ 1 selected state₀ ∧
        (∀ time : Icc (t₀ - ε) (t₀ + ε),
          selected state₀ time ∈ localDomain) ∧
        ∀ᶠ initial in 𝓝 state₀,
          flow (initial, t₀) = initial ∧
          (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (initial, s))
              (GeodesicODE.coordinateField I M p (flow (initial, time)))
              (Icc (t₀ - ε) (t₀ + ε)) time) ∧
          (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (initial, s))
              (field (flow (initial, time)))
              (Icc (t₀ - ε) (t₀ + ε)) time) ∧
          (∀ time : Icc (t₀ - ε) (t₀ + ε),
            selected initial time ∈ localDomain) ∧
          (∀ time : Icc (t₀ - ε) (t₀ + ε),
            selected initial time = flow (initial, time)) ∧
          compactPicardOperator (by linarith)
              ⟨t₀, by constructor <;> linarith⟩ field
              (initial, selected initial) = selected initial := by
  obtain ⟨ε, hε, r, hr, flow, field, derivativeField, secondDerivativeField,
      localDomain, selected, hlocalOpen, hlocalChart, hfieldLocal,
      hfieldDerivative, hsecondFieldDerivative, hselected, hselectedLocal, hflow⟩ :=
    localFlow_contDiff_initial_core_two I M p state₀ hstate₀ t₀
  exact ⟨ε, hε, r, hr, flow, field, derivativeField, localDomain, selected,
    hlocalOpen, hlocalChart, hfieldLocal, hfieldDerivative,
    hselected.of_le (by norm_num), hselectedLocal, hflow⟩

set_option synthInstance.maxHeartbeats 100000 in

structure ChartLocalVariationPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ) where
  ε : ℝ
  ε_pos : 0 < ε
  radius : ℝ≥0
  radius_pos : 0 < radius
  flow : (E × E) × ℝ → E × E
  field : C(E × E, E × E)
  derivativeField : C(E × E, (E × E) →L[ℝ] (E × E))
  localDomain : Set (E × E)
  selected : (E × E) → IccPath (t₀ - ε) (t₀ + ε) (E × E)
  initialVariation : ℝ → (E × E) →L[ℝ] (E × E)
  localDomain_open : IsOpen localDomain
  localDomain_subset_chart :
    localDomain ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E)
  field_eq_coordinate : ∀ state ∈ localDomain,
    field state = GeodesicODE.coordinateField I M p state
  field_hasFDerivAt : ∀ state ∈ localDomain,
    HasFDerivAt field (derivativeField state) state
  selected_contDiffAt : ContDiffAt ℝ 1 selected state₀
  selected_center_mem : ∀ time : Icc (t₀ - ε) (t₀ + ε),
    selected state₀ time ∈ localDomain
  flow_eventually : ∀ᶠ initial in 𝓝 state₀,
    flow (initial, t₀) = initial ∧
    (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
      HasDerivWithinAt (fun s => flow (initial, s))
        (GeodesicODE.coordinateField I M p (flow (initial, time)))
        (Icc (t₀ - ε) (t₀ + ε)) time) ∧
    (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
      HasDerivWithinAt (fun s => flow (initial, s))
        (field (flow (initial, time)))
        (Icc (t₀ - ε) (t₀ + ε)) time) ∧
    (∀ time : Icc (t₀ - ε) (t₀ + ε),
      selected initial time ∈ localDomain) ∧
    (∀ time : Icc (t₀ - ε) (t₀ + ε),
      selected initial time = flow (initial, time)) ∧
    compactPicardOperator (by linarith)
      ⟨t₀, by constructor <;> linarith⟩ field
      (initial, selected initial) = selected initial
  variation_eq : ∀ time : Icc (t₀ - ε) (t₀ + ε),
    initialVariation time = initialVariationPath (fderiv ℝ selected state₀) time
  variation_anchor : initialVariation t₀ = 1
  variation_hasDerivWithinAt :
    ∀ (time : ℝ) (htime : time ∈ Icc (t₀ - ε) (t₀ + ε)),
      HasDerivWithinAt initialVariation
        (fderiv ℝ (GeodesicODE.coordinateField I M p)
            (selected state₀ ⟨time, htime⟩) ∘L initialVariation time)
        (Icc (t₀ - ε) (t₀ + ε)) time
  variation_unique : ∀ candidate : ℝ → (E × E) →L[ℝ] (E × E),
    candidate t₀ = 1 →
    ContinuousOn candidate (Icc (t₀ - ε) (t₀ + ε)) →
    (∀ (time : ℝ) (htime : time ∈ Ioo (t₀ - ε) (t₀ + ε)),
      HasDerivAt candidate
        (fderiv ℝ (GeodesicODE.coordinateField I M p)
          (selected state₀ ⟨time, Ioo_subset_Icc_self htime⟩) ∘L
          candidate time) time) →
    Set.EqOn candidate initialVariation (Icc (t₀ - ε) (t₀ + ε))

structure ChartLocalVariationC2Package
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    extends ChartLocalVariationPackage I M p state₀ t₀ where
  secondDerivativeField :
    C(E × E, (E × E) →L[ℝ] (E × E) →L[ℝ] (E × E))
  derivativeField_hasFDerivAt : ∀ state ∈ localDomain,
    HasFDerivAt derivativeField (secondDerivativeField state) state
  selected_contDiffAt_two : ContDiffAt ℝ 2 selected state₀

/-- The initial-state derivative of the chart-local geodesic flow is the
unique solution of the linearized equation, anchored by the identity map. -/
theorem exists_chartLocalVariationPackage_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) : Nonempty (ChartLocalVariationC2Package I M p state₀ t₀) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ε, hε, r, hr, flow, field, derivativeField, secondDerivativeField,
      localDomain, selected, hlocalOpen, hlocalChart, hfieldLocal, hfieldDerivative,
      hsecondFieldDerivative, hselected, hselectedLocal, hflow⟩ :=
    localFlow_contDiff_initial_core_two I M p state₀ hstate₀ t₀
  have hab : t₀ - ε ≤ t₀ + ε := by linarith
  let time₀ : Icc (t₀ - ε) (t₀ + ε) :=
    ⟨t₀, by constructor <;> linarith⟩
  have hnemytskiiDerivative : HasFDerivAt (compactNemytskii field)
      (pointwiseCLM (derivativeField.comp (selected state₀))) (selected state₀) := by
    apply hasFDerivAt_compactNemytskii_of_localDerivative
      field derivativeField hlocalOpen hfieldDerivative
    rintro point ⟨time, rfl⟩
    exact hselectedLocal time
  have hflowCenter := hflow.self_of_nhds
  have hactualDerivative (state : E × E) (hstate : state ∈ localDomain) :
      HasFDerivAt (GeodesicODE.coordinateField I M p)
        (derivativeField state) state := by
    apply (hfieldDerivative state hstate).congr_of_eventuallyEq
    filter_upwards [hlocalOpen.mem_nhds hstate] with nearby hnearby
    exact (hfieldLocal nearby hnearby).symm
  have hfixed : ∀ᶠ initial in 𝓝 state₀,
      compactPicardOperator hab time₀ field (initial, selected initial) =
        selected initial := by
    filter_upwards [hflow] with initial hinitial
    exact hinitial.2.2.2.2.2
  let variation := initialVariationPath (fderiv ℝ selected state₀)
  let initialVariation : ℝ → (E × E) →L[ℝ] (E × E) :=
    initialVariationExtension hab (fderiv ℝ selected state₀)
  have hinitialVariationApply (time : Icc (t₀ - ε) (t₀ + ε)) :
      initialVariation time = variation time := by
    change variation (projIcc (t₀ - ε) (t₀ + ε) hab time) = variation time
    rw [Set.projIcc_of_mem hab time.2]
  have hvariationIntegral (time : Icc (t₀ - ε) (t₀ + ε)) :=
    initialVariationPath_integralEquation hab time₀ field derivativeField
      hnemytskiiDerivative (hselected.of_le (by norm_num)) hfixed time
  have hvariationAnchor : variation time₀ = 1 := by
    simpa only [variation, intervalIntegral.integral_same, add_zero] using
      hvariationIntegral time₀
  have hinitialVariationAnchor : initialVariation t₀ = 1 := by
    change variation (projIcc (t₀ - ε) (t₀ + ε) hab t₀) = 1
    rw [Set.projIcc_of_mem hab time₀.2]
    exact hvariationAnchor
  have hinitialVariationDerivative (time : ℝ)
      (htime : time ∈ Icc (t₀ - ε) (t₀ + ε)) :
      HasDerivWithinAt initialVariation
        (fderiv ℝ (GeodesicODE.coordinateField I M p)
          (selected state₀ ⟨time, htime⟩) ∘L initialVariation time)
        (Icc (t₀ - ε) (t₀ + ε)) time := by
    have hderivative := initialVariationExtension_hasDerivWithinAt
      hab time₀ field derivativeField hnemytskiiDerivative
      (hselected.of_le (by norm_num))
      hfixed htime
    have hactualFDeriv := (hactualDerivative (selected state₀ ⟨time, htime⟩)
      (hselectedLocal ⟨time, htime⟩)).fderiv
    rw [hactualFDeriv]
    simpa only [initialVariation, hinitialVariationApply ⟨time, htime⟩] using hderivative
  let derivativeBound : ℝ≥0 := ‖derivativeField.comp (selected state₀)‖₊
  let linearField : ℝ → ((E × E) →L[ℝ] (E × E)) →
      ((E × E) →L[ℝ] (E × E)) := fun time =>
    (ContinuousLinearMap.compL ℝ (E × E) (E × E) (E × E))
      (derivativeField (selected state₀
        (projIcc (t₀ - ε) (t₀ + ε) hab time)))
  have hlinearFieldLipschitz (time : ℝ) :
      LipschitzWith derivativeBound (linearField time) := by
    let coefficient := derivativeField (selected state₀
      (projIcc (t₀ - ε) (t₀ + ε) hab time))
    let composition :=
      (ContinuousLinearMap.compL ℝ (E × E) (E × E) (E × E)) coefficient
    have hcompositionNorm : ‖composition‖ ≤ ‖coefficient‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg coefficient)
      intro linear
      exact coefficient.opNorm_comp_le linear
    have hcoefficientNorm : ‖coefficient‖ ≤
        ‖derivativeField.comp (selected state₀)‖ :=
      ContinuousMap.norm_coe_le_norm (derivativeField.comp (selected state₀))
        (projIcc (t₀ - ε) (t₀ + ε) hab time)
    have hnorm : ‖composition‖₊ ≤ derivativeBound := by
      exact_mod_cast hcompositionNorm.trans hcoefficientNorm
    exact composition.lipschitz.weaken hnorm
  have hinitialVariationContinuous : Continuous initialVariation :=
    variation.continuous.comp continuous_projIcc
  have hvariationUnique : ∀ candidate : ℝ → (E × E) →L[ℝ] (E × E),
      candidate t₀ = 1 →
      ContinuousOn candidate (Icc (t₀ - ε) (t₀ + ε)) →
      (∀ (time : ℝ) (htime : time ∈ Ioo (t₀ - ε) (t₀ + ε)),
        HasDerivAt candidate
          (fderiv ℝ (GeodesicODE.coordinateField I M p)
            (selected state₀ ⟨time, Ioo_subset_Icc_self htime⟩) ∘L
            candidate time) time) →
      Set.EqOn candidate initialVariation (Icc (t₀ - ε) (t₀ + ε)) := by
    intro candidate hcandidateAnchor hcandidateContinuous hcandidateDerivative
    apply ODE_solution_unique_of_mem_Icc
      (v := linearField) (s := fun _ => Set.univ) (K := derivativeBound)
    · intro time _
      exact (hlinearFieldLipschitz time).lipschitzOnWith
    · constructor <;> linarith
    · exact hcandidateContinuous
    · intro time htime
      have htimeIcc : time ∈ Icc (t₀ - ε) (t₀ + ε) := Ioo_subset_Icc_self htime
      have hactualFDeriv := (hactualDerivative (selected state₀ ⟨time, htimeIcc⟩)
        (hselectedLocal ⟨time, htimeIcc⟩)).fderiv
      simpa only [linearField, ContinuousLinearMap.compL_apply,
        Set.projIcc_of_mem hab htimeIcc, hactualFDeriv] using
        hcandidateDerivative time htime
    · intro _ _
      trivial
    · exact hinitialVariationContinuous.continuousOn
    · intro time htime
      have htimeIcc : time ∈ Icc (t₀ - ε) (t₀ + ε) := Ioo_subset_Icc_self htime
      have hderivative := (hinitialVariationDerivative time htimeIcc).hasDerivAt
        (Icc_mem_nhds htime.1 htime.2)
      have hactualFDeriv := (hactualDerivative (selected state₀ ⟨time, htimeIcc⟩)
        (hselectedLocal ⟨time, htimeIcc⟩)).fderiv
      simpa only [linearField, ContinuousLinearMap.compL_apply,
        Set.projIcc_of_mem hab htimeIcc, hactualFDeriv] using hderivative
    · intro _ _
      trivial
    · rw [hcandidateAnchor, hinitialVariationAnchor]
  let lowerPackage : ChartLocalVariationPackage I M p state₀ t₀ := {
    ε := ε
    ε_pos := hε
    radius := r
    radius_pos := hr
    flow := flow
    field := field
    derivativeField := derivativeField
    localDomain := localDomain
    selected := selected
    initialVariation := initialVariation
    localDomain_open := hlocalOpen
    localDomain_subset_chart := hlocalChart
    field_eq_coordinate := hfieldLocal
    field_hasFDerivAt := hfieldDerivative
    selected_contDiffAt := hselected.of_le (by norm_num)
    selected_center_mem := hselectedLocal
    flow_eventually := hflow
    variation_eq := hinitialVariationApply
    variation_anchor := hinitialVariationAnchor
    variation_hasDerivWithinAt := hinitialVariationDerivative
    variation_unique := hvariationUnique
  }
  exact ⟨{
    toChartLocalVariationPackage := lowerPackage
    secondDerivativeField := secondDerivativeField
    derivativeField_hasFDerivAt := hsecondFieldDerivative
    selected_contDiffAt_two := hselected
  }⟩

/-- The lower-order chart-local variation package. -/
theorem exists_chartLocalVariationPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) : Nonempty (ChartLocalVariationPackage I M p state₀ t₀) := by
  obtain ⟨package⟩ := exists_chartLocalVariationPackage_two I M p state₀ hstate₀ t₀
  exact ⟨package.toChartLocalVariationPackage⟩

structure ChartLocalFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ) where
  variation : ChartLocalVariationPackage I M p state₀ t₀
  stateDomain : Set (E × E)
  jointFlow : (E × E) × ℝ → E × E
  stateDomain_open : IsOpen stateDomain
  state₀_mem : state₀ ∈ stateDomain
  selected_contDiffOn : ContDiffOn ℝ 1 variation.selected stateDomain
  jointFlow_contDiffOn : ContDiffOn ℝ 1 jointFlow
    (stateDomain ×ˢ Ioo (t₀ - variation.ε) (t₀ + variation.ε))
  jointFlow_eq_selected : ∀ stateTime,
    jointFlow stateTime = variation.selected stateTime.1
      (projIcc (t₀ - variation.ε) (t₀ + variation.ε)
        (by linarith [variation.ε_pos]) stateTime.2)
  jointFlow_eq_flow : ∀ stateTime ∈
      stateDomain ×ˢ Icc (t₀ - variation.ε) (t₀ + variation.ε),
    jointFlow stateTime = variation.flow stateTime
  flow_initial : ∀ initial ∈ stateDomain,
    variation.flow (initial, t₀) = initial
  flow_hasDerivWithinAt : ∀ initial ∈ stateDomain,
    ∀ time ∈ Icc (t₀ - variation.ε) (t₀ + variation.ε),
      HasDerivWithinAt (fun s => variation.flow (initial, s))
        (GeodesicODE.coordinateField I M p (variation.flow (initial, time)))
        (Icc (t₀ - variation.ε) (t₀ + variation.ε)) time
  selected_mem_localDomain : ∀ initial ∈ stateDomain,
    ∀ time : Icc (t₀ - variation.ε) (t₀ + variation.ε),
      variation.selected initial time ∈ variation.localDomain
  selected_picard : ∀ initial ∈ stateDomain,
    compactPicardOperator (by linarith [variation.ε_pos])
      ⟨t₀, by constructor <;> linarith [variation.ε_pos]⟩ variation.field
      (initial, variation.selected initial) = variation.selected initial
  selected_mem_chart : ∀ initial ∈ stateDomain,
    ∀ time : Icc (t₀ - variation.ε) (t₀ + variation.ε),
      variation.selected initial time ∈
        (extChartAt I p).target ×ˢ (Set.univ : Set E)

structure ChartLocalFlowC2Package
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    extends ChartLocalFlowPackage I M p state₀ t₀ where
  variationC2 : ChartLocalVariationC2Package I M p state₀ t₀
  variationC2_toVariation : variationC2.toChartLocalVariationPackage = variation
  selected_contDiffOn_two : ContDiffOn ℝ 2 variation.selected stateDomain

set_option synthInstance.maxHeartbeats 100000 in

/-- The selected chart-local flow is `C²` in its initial state and `C¹`
jointly in initial state and time on
a neighborhood of the distinguished state-time pair. -/
theorem exists_chartLocalFlowPackage_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) : Nonempty (ChartLocalFlowC2Package I M p state₀ t₀) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨variationPackageC2⟩ :=
    exists_chartLocalVariationPackage_two I M p state₀ hstate₀ t₀
  rcases variationPackageC2 with
    ⟨variationPackage, secondDerivativeField, hsecondFieldDerivative, hselectedTwo⟩
  rcases variationPackage with
    ⟨ε, hε, r, hr, flow, field, derivativeField,
      localDomain, selected, initialVariation, hlocalOpen, hlocalChart, hfieldLocal,
      hfieldDerivative, hselected, hselectedLocal, hflow,
      hvariationEq, hvariationAnchor,
      hvariationDerivative, hvariationUnique⟩
  have hab : t₀ - ε ≤ t₀ + ε := by linarith
  let jointCurried : (E × E) → ℝ → E × E := fun initial time =>
    selected initial (projIcc (t₀ - ε) (t₀ + ε) hab time)
  let firstPartial : (E × E) → ℝ → (E × E) →L[ℝ] (E × E) :=
    fun initial time =>
      ContinuousMap.evalCLM ℝ (projIcc (t₀ - ε) (t₀ + ε) hab time) ∘L
        fderiv ℝ selected initial
  let secondPartial : (E × E) → ℝ → ℝ →L[ℝ] (E × E) :=
    fun initial time => ContinuousLinearMap.toSpanSingleton ℝ (field (jointCurried initial time))
  let jointDerivative : ((E × E) × ℝ) →
      ((E × E) × ℝ) →L[ℝ] (E × E) := fun stateTime =>
    (firstPartial stateTime.1 stateTime.2).coprod
      (secondPartial stateTime.1 stateTime.2)
  have hselectedEventually : ∀ᶠ initial in 𝓝 state₀,
      ContDiffAt ℝ 2 selected initial :=
    hselectedTwo.eventually (by norm_num)
  have hgood := hselectedEventually.and hflow
  obtain ⟨stateOpen, hstateOpenSubset, hstateOpenOpen, hstate₀Open⟩ :=
    _root_.mem_nhds_iff.mp hgood
  let jointOpen : Set ((E × E) × ℝ) :=
    stateOpen ×ˢ Ioo (t₀ - ε) (t₀ + ε)
  have hjointOpenOpen : IsOpen jointOpen :=
    hstateOpenOpen.prod isOpen_Ioo
  have hcenterJointOpen : (state₀, t₀) ∈ jointOpen := by
    exact ⟨hstate₀Open, by constructor <;> linarith⟩
  have hjointOpenNhd : jointOpen ∈ 𝓝 (state₀, t₀) :=
    hjointOpenOpen.mem_nhds hcenterJointOpen
  have hfirstPartialContinuousAt (stateTime : (E × E) × ℝ)
      (hstate : stateTime.1 ∈ stateOpen) :
      ContinuousAt (Function.uncurry firstPartial) stateTime := by
    rw [continuousAt_clm_apply]
    intro direction
    have hsmooth := (hstateOpenSubset hstate).1
    have hfderivContinuous := hsmooth.continuousAt_fderiv (by norm_num)
    have hpath : ContinuousAt
        (fun nearby : (E × E) × ℝ =>
          fderiv ℝ selected nearby.1 direction) stateTime :=
      (ContinuousLinearMap.apply ℝ (IccPath (t₀ - ε) (t₀ + ε) (E × E)) direction).continuous
        |>.continuousAt.comp
          (hfderivContinuous.comp continuousAt_fst)
    have htime : ContinuousAt
        (fun nearby : (E × E) × ℝ =>
          projIcc (t₀ - ε) (t₀ + ε) hab nearby.2) stateTime :=
      continuous_projIcc.continuousAt.comp continuousAt_snd
    exact hpath.eval htime
  have hjointCurriedContinuousAt (stateTime : (E × E) × ℝ)
      (hstate : stateTime.1 ∈ stateOpen) :
      ContinuousAt (Function.uncurry jointCurried) stateTime := by
    have hsmooth := (hstateOpenSubset hstate).1
    have hpath : ContinuousAt
        (fun nearby : (E × E) × ℝ => selected nearby.1) stateTime :=
      hsmooth.continuousAt.comp continuousAt_fst
    have htime : ContinuousAt
        (fun nearby : (E × E) × ℝ =>
          projIcc (t₀ - ε) (t₀ + ε) hab nearby.2) stateTime :=
      continuous_projIcc.continuousAt.comp continuousAt_snd
    exact hpath.eval htime
  have hsecondPartialContinuousAt (stateTime : (E × E) × ℝ)
      (hstate : stateTime.1 ∈ stateOpen) :
      ContinuousAt (Function.uncurry secondPartial) stateTime := by
    exact ContinuousLinearEquiv.continuous
      ContinuousLinearMap.toSpanSingletonCLE |>.continuousAt.comp
        (field.continuous.continuousAt.comp
          (hjointCurriedContinuousAt stateTime hstate))
  have hjointDerivativeContinuousOn : ContinuousOn jointDerivative jointOpen := by
    intro stateTime hstateTime
    exact (hfirstPartialContinuousAt stateTime hstateTime.1).continuousLinearMapCoprod
      (hsecondPartialContinuousAt stateTime hstateTime.1) |>.continuousWithinAt
  have hhasJointDerivative (stateTime : (E × E) × ℝ)
      (hstateTime : stateTime ∈ jointOpen) :
      HasFDerivAt (Function.uncurry jointCurried) (jointDerivative stateTime) stateTime := by
    have hsmooth := (hstateOpenSubset hstateTime.1).1
    have hproperties := (hstateOpenSubset hstateTime.1).2
    apply (hasStrictFDerivAt_uncurry_coprod
      (f := jointCurried) (f₁ := firstPartial) (f₂ := secondPartial) ?_ ?_
      (hfirstPartialContinuousAt stateTime hstateTime.1)
      (hsecondPartialContinuousAt stateTime hstateTime.1)).hasFDerivAt
    · filter_upwards [Filter.Tendsto.eventually continuousAt_fst
        (hsmooth.eventually (by norm_num))] with
        nearby hnearby
      have hselectedDerivative :=
        (hnearby.differentiableAt (by norm_num)).hasFDerivAt
      exact (ContinuousMap.evalCLM ℝ
        (projIcc (t₀ - ε) (t₀ + ε) hab nearby.2)).hasFDerivAt.comp
          nearby.1 hselectedDerivative
    · have hpropertiesNhd : ∀ᶠ initial in 𝓝 stateTime.1,
          flow (initial, t₀) = initial ∧
          (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (initial, s))
              (GeodesicODE.coordinateField I M p (flow (initial, time)))
              (Icc (t₀ - ε) (t₀ + ε)) time) ∧
          (∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
            HasDerivWithinAt (fun s => flow (initial, s))
              (field (flow (initial, time)))
              (Icc (t₀ - ε) (t₀ + ε)) time) ∧
          (∀ time : Icc (t₀ - ε) (t₀ + ε),
            selected initial time = flow (initial, time)) ∧
          compactPicardOperator hab
              ⟨t₀, by constructor <;> linarith⟩ field
              (initial, selected initial) = selected initial := by
        filter_upwards [hstateOpenOpen.mem_nhds hstateTime.1] with
          initial hinitial
        have hproperties := (hstateOpenSubset hinitial).2
        exact ⟨hproperties.1, hproperties.2.1, hproperties.2.2.1,
          hproperties.2.2.2.2.1, hproperties.2.2.2.2.2⟩
      filter_upwards [Filter.Tendsto.eventually continuousAt_fst hpropertiesNhd,
        Filter.Tendsto.eventually continuousAt_snd
          (Ioo_mem_nhds hstateTime.2.1 hstateTime.2.2)] with
          nearby hnearbyProperties hnearbyTime
      have hnearbyIcc : nearby.2 ∈ Icc (t₀ - ε) (t₀ + ε) :=
        Ioo_subset_Icc_self hnearbyTime
      have hflowDerivative :=
        (hnearbyProperties.2.2.1 nearby.2 hnearbyIcc).hasDerivAt
          (Icc_mem_nhds hnearbyTime.1 hnearbyTime.2)
      have heq : (jointCurried nearby.1) =ᶠ[𝓝 nearby.2]
          (fun time => flow (nearby.1, time)) := by
        filter_upwards [Ioo_mem_nhds hnearbyTime.1 hnearbyTime.2] with time htime
        have htimeIcc : time ∈ Icc (t₀ - ε) (t₀ + ε) := Ioo_subset_Icc_self htime
        change selected nearby.1 (projIcc (t₀ - ε) (t₀ + ε) hab time) =
          flow (nearby.1, time)
        rw [Set.projIcc_of_mem hab htimeIcc]
        exact hnearbyProperties.2.2.2.1 ⟨time, htimeIcc⟩
      have hjointDerivative := hflowDerivative.congr_of_eventuallyEq heq
      have hpointEq := heq.self_of_nhds
      change HasFDerivAt (jointCurried nearby.1)
        (ContinuousLinearMap.toSpanSingleton ℝ
          (field (jointCurried nearby.1 nearby.2))) nearby.2
      rw [hpointEq]
      exact hjointDerivative.hasFDerivAt
  have hselectedContDiffOn : ContDiffOn ℝ 2 selected stateOpen :=
    hstateOpenOpen.contDiffOn_iff.mpr fun _ hstate => (hstateOpenSubset hstate).1
  have hjointContDiffOn : ContDiffOn ℝ 1 (Function.uncurry jointCurried) jointOpen :=
    hjointOpenOpen.contDiffOn_iff.mpr fun stateTime hstateTime => by
      apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).2
      refine ⟨jointDerivative,
        ⟨jointOpen, hjointOpenOpen.mem_nhds hstateTime, hhasJointDerivative⟩, ?_⟩
      apply (contDiffAt_zero (𝕜 := ℝ)).2
      exact ⟨jointOpen, hjointOpenOpen.mem_nhds hstateTime,
        hjointDerivativeContinuousOn⟩
  let variationPackage : ChartLocalVariationPackage I M p state₀ t₀ := {
    ε := ε
    ε_pos := hε
    radius := r
    radius_pos := hr
    flow := flow
    field := field
    derivativeField := derivativeField
    localDomain := localDomain
    selected := selected
    initialVariation := initialVariation
    localDomain_open := hlocalOpen
    localDomain_subset_chart := hlocalChart
    field_eq_coordinate := hfieldLocal
    field_hasFDerivAt := hfieldDerivative
    selected_contDiffAt := hselected
    selected_center_mem := hselectedLocal
    flow_eventually := hflow
    variation_eq := hvariationEq
    variation_anchor := hvariationAnchor
    variation_hasDerivWithinAt := hvariationDerivative
    variation_unique := hvariationUnique
  }
  let variationPackageC2 : ChartLocalVariationC2Package I M p state₀ t₀ := {
    toChartLocalVariationPackage := variationPackage
    secondDerivativeField := secondDerivativeField
    derivativeField_hasFDerivAt := hsecondFieldDerivative
    selected_contDiffAt_two := hselectedTwo
  }
  refine ⟨{
    toChartLocalFlowPackage := {
      variation := variationPackage
      stateDomain := stateOpen
      jointFlow := Function.uncurry jointCurried
      stateDomain_open := hstateOpenOpen
      state₀_mem := hstate₀Open
      selected_contDiffOn := hselectedContDiffOn.of_le (by norm_num)
      jointFlow_contDiffOn := hjointContDiffOn
      jointFlow_eq_selected := ?_
      jointFlow_eq_flow := ?_
      flow_initial := ?_
      flow_hasDerivWithinAt := ?_
      selected_mem_localDomain := ?_
      selected_picard := ?_
      selected_mem_chart := ?_
    }
    variationC2 := variationPackageC2
    variationC2_toVariation := rfl
    selected_contDiffOn_two := hselectedContDiffOn
  }⟩
  · intro stateTime
    rfl
  · intro stateTime hstateTime
    change selected stateTime.1
        (projIcc (t₀ - ε) (t₀ + ε) hab stateTime.2) = flow stateTime
    rw [Set.projIcc_of_mem hab hstateTime.2]
    exact (hstateOpenSubset hstateTime.1).2.2.2.2.2.1
      ⟨stateTime.2, hstateTime.2⟩
  · intro initial hinitial
    exact (hstateOpenSubset hinitial).2.1
  · intro initial hinitial time htime
    exact (hstateOpenSubset hinitial).2.2.1 time htime
  · intro initial hinitial time
    exact (hstateOpenSubset hinitial).2.2.2.2.1 time
  · intro initial hinitial
    exact (hstateOpenSubset hinitial).2.2.2.2.2.2
  · intro initial hinitial time
    exact hlocalChart ((hstateOpenSubset hinitial).2.2.2.2.1 time)

/-- The lower-order selected chart-local flow package. -/
theorem exists_chartLocalFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) : Nonempty (ChartLocalFlowPackage I M p state₀ t₀) := by
  obtain ⟨package⟩ := exists_chartLocalFlowPackage_two I M p state₀ hstate₀ t₀
  exact ⟨package.toChartLocalFlowPackage⟩

/-- The derivative of one shared selected flow with respect to its initial
state, based at any point of the package's common state domain. -/
noncomputable def ChartLocalFlowPackage.initialVariationAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) : ℝ → (E × E) →L[ℝ] (E × E) :=
  initialVariationExtension (by linarith [package.variation.ε_pos])
    (fderiv ℝ package.variation.selected initial)

private theorem ChartLocalFlowPackage.initialVariationAt_integralEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : Icc (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :
    package.initialVariationAt I M p initial time =
      1 + ∫ s : ℝ in t₀..time,
        package.variation.derivativeField
            (extendIcc (by linarith [package.variation.ε_pos])
              (package.variation.selected initial) s) ∘L
          package.initialVariationAt I M p initial s := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnemytskiiDerivative :
      HasFDerivAt (compactNemytskii package.variation.field)
        (pointwiseCLM (package.variation.derivativeField.comp
          (package.variation.selected initial)))
        (package.variation.selected initial) := by
    apply hasFDerivAt_compactNemytskii_of_localDerivative
      package.variation.field package.variation.derivativeField
      package.variation.localDomain_open package.variation.field_hasFDerivAt
    rintro point ⟨time, rfl⟩
    exact package.selected_mem_localDomain initial hinitial time
  have hselected : ContDiffAt ℝ 1 package.variation.selected initial :=
    ((package.selected_contDiffOn initial hinitial).contDiffAt
      (package.stateDomain_open.mem_nhds hinitial)).of_le (by norm_num)
  have hfixed : ∀ᶠ nearby in 𝓝 initial,
      compactPicardOperator (by linarith [package.variation.ε_pos])
          ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
          package.variation.field (nearby, package.variation.selected nearby) =
        package.variation.selected nearby := by
    filter_upwards [package.stateDomain_open.mem_nhds hinitial] with nearby hnearby
    exact package.selected_picard nearby hnearby
  have h := initialVariationPath_integralEquation
    (by linarith [package.variation.ε_pos])
    ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
    package.variation.field package.variation.derivativeField
    hnemytskiiDerivative hselected hfixed time
  simpa only [ChartLocalFlowPackage.initialVariationAt,
    initialVariationExtension, Set.projIcc_of_mem
      (by linarith [package.variation.ε_pos]) time.2,
    initialVariationPath] using h

/-- Every arbitrary-state initial variation is anchored by the identity. -/
@[simp]
theorem ChartLocalFlowPackage.initialVariationAt_anchor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) :
    package.initialVariationAt I M p initial t₀ = 1 := by
  let time : Icc (t₀ - package.variation.ε) (t₀ + package.variation.ε) :=
    ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
  have h := package.initialVariationAt_integralEquation I M p initial hinitial time
  simpa only [time, intervalIntegral.integral_same, add_zero] using h

set_option maxHeartbeats 1000000 in
/-- The arbitrary-state initial variation solves the linearized coordinate
geodesic equation along the same selected flow. -/
theorem ChartLocalFlowPackage.initialVariationAt_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : ℝ) (htime : time ∈
      Icc (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :
    HasDerivWithinAt (package.initialVariationAt I M p initial)
      (fderiv ℝ (GeodesicODE.coordinateField I M p)
          (package.variation.selected initial ⟨time, htime⟩) ∘L
        package.initialVariationAt I M p initial time)
      (Icc (t₀ - package.variation.ε)
        (t₀ + package.variation.ε)) time := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnemytskiiDerivative :
      HasFDerivAt (compactNemytskii package.variation.field)
        (pointwiseCLM (package.variation.derivativeField.comp
          (package.variation.selected initial)))
        (package.variation.selected initial) := by
    apply hasFDerivAt_compactNemytskii_of_localDerivative
      package.variation.field package.variation.derivativeField
      package.variation.localDomain_open package.variation.field_hasFDerivAt
    rintro point ⟨nearby, rfl⟩
    exact package.selected_mem_localDomain initial hinitial nearby
  have hselected : ContDiffAt ℝ 1 package.variation.selected initial :=
    ((package.selected_contDiffOn initial hinitial).contDiffAt
      (package.stateDomain_open.mem_nhds hinitial)).of_le (by norm_num)
  have hfixed : ∀ᶠ nearby in 𝓝 initial,
      compactPicardOperator (by linarith [package.variation.ε_pos])
          ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
          package.variation.field (nearby, package.variation.selected nearby) =
        package.variation.selected nearby := by
    filter_upwards [package.stateDomain_open.mem_nhds hinitial] with nearby hnearby
    exact package.selected_picard nearby hnearby
  have hderivative := initialVariationExtension_hasDerivWithinAt
    (by linarith [package.variation.ε_pos])
    ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
    package.variation.field package.variation.derivativeField
    hnemytskiiDerivative hselected hfixed htime
  have hstate := package.selected_mem_localDomain initial hinitial ⟨time, htime⟩
  have hactualDerivative : HasFDerivAt (GeodesicODE.coordinateField I M p)
      (package.variation.derivativeField
        (package.variation.selected initial ⟨time, htime⟩))
      (package.variation.selected initial ⟨time, htime⟩) := by
    apply (package.variation.field_hasFDerivAt _ hstate).congr_of_eventuallyEq
    filter_upwards [package.variation.localDomain_open.mem_nhds hstate] with nearby hnearby
    exact (package.variation.field_eq_coordinate nearby hnearby).symm
  rw [hactualDerivative.fderiv]
  simpa only [ChartLocalFlowPackage.initialVariationAt,
    initialVariationExtension, Set.projIcc_of_mem
      (by linarith [package.variation.ε_pos]) htime] using hderivative

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
/-- At an interior time, the initial-state derivative of the shared joint
flow is the corresponding arbitrary-state initial variation. -/
theorem ChartLocalFlowPackage.jointFlow_initial_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :
    HasFDerivAt (fun nearby => package.jointFlow (nearby, time))
      (package.initialVariationAt I M p initial time) initial := by
  have hjoint : ContDiffAt ℝ 1 package.jointFlow (initial, time) :=
    (package.jointFlow_contDiffOn (initial, time) ⟨hinitial, time.2⟩).contDiffAt
      ((package.stateDomain_open.prod isOpen_Ioo).mem_nhds ⟨hinitial, time.2⟩)
  have hembed : HasFDerivAt (fun nearby : E × E => (nearby, (time : ℝ)))
      ((1 : (E × E) →L[ℝ] (E × E)).prod 0) initial :=
    (hasFDerivAt_id initial).prodMk (hasFDerivAt_const (time : ℝ) initial)
  have hcomp := (hjoint.differentiableAt one_ne_zero).hasFDerivAt.comp initial hembed
  have hselected : HasFDerivAt
      (fun nearby => package.variation.selected nearby
        ⟨time, Ioo_subset_Icc_self time.2⟩)
      (initialVariationPath (fderiv ℝ package.variation.selected initial)
        ⟨time, Ioo_subset_Icc_self time.2⟩) initial := by
    have hsmooth : ContDiffAt ℝ 1 package.variation.selected initial :=
      ((package.selected_contDiffOn initial hinitial).contDiffAt
        (package.stateDomain_open.mem_nhds hinitial)).of_le (by norm_num)
    exact (ContinuousMap.evalCLM ℝ
      ⟨time, Ioo_subset_Icc_self time.2⟩).hasFDerivAt.comp initial
        (hsmooth.differentiableAt one_ne_zero).hasFDerivAt
  have heq : (fun nearby => package.jointFlow (nearby, time)) =
      (fun nearby => package.variation.selected nearby
        ⟨time, Ioo_subset_Icc_self time.2⟩) := by
    funext nearby
    rw [package.jointFlow_eq_selected]
    congr 1
    exact Set.projIcc_of_mem _ (Ioo_subset_Icc_self time.2)
  have hunique := (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun nearby => (congrFun heq nearby).symm)).unique hselected
  apply hcomp.congr_fderiv
  rw [hunique]
  simp only [ChartLocalFlowPackage.initialVariationAt,
    initialVariationExtension, Set.projIcc_of_mem
      (by linarith [package.variation.ε_pos]) (Ioo_subset_Icc_self time.2)]

/-- At an interior time, the time derivative of the shared joint flow is the
coordinate geodesic field along that flow. -/
theorem ChartLocalFlowPackage.jointFlow_time_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :
    HasDerivAt (fun nearby => package.jointFlow (initial, nearby))
      (GeodesicODE.coordinateField I M p (package.jointFlow (initial, time))) time := by
  have htimeIcc : (time : ℝ) ∈ Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := Ioo_subset_Icc_self time.2
  have hflow := (package.flow_hasDerivWithinAt initial hinitial time htimeIcc).hasDerivAt
    (Icc_mem_nhds time.2.1 time.2.2)
  have heq : (fun nearby => package.jointFlow (initial, nearby)) =ᶠ[𝓝 (time : ℝ)]
      (fun nearby => package.variation.flow (initial, nearby)) := by
    filter_upwards [Ioo_mem_nhds time.2.1 time.2.2] with nearby hnearby
    exact package.jointFlow_eq_flow (initial, nearby)
      ⟨hinitial, Ioo_subset_Icc_self hnearby⟩
  have hpoint : package.jointFlow (initial, (time : ℝ)) =
      package.variation.flow (initial, (time : ℝ)) := heq.self_of_nhds
  rw [hpoint]
  exact hflow.congr_of_eventuallyEq heq

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
/-- Applying the arbitrary-state initial variation to a fixed direction gives
a `C¹` function jointly in the initial state and time. -/
theorem ChartLocalFlowC2Package.initialVariationAt_apply_contDiffOn_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowC2Package I M p state₀ t₀)
    (direction : E × E) :
    ContDiffOn ℝ 1
      (fun stateTime =>
        package.toChartLocalFlowPackage.initialVariationAt I M p
          stateTime.1 stateTime.2 direction)
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) := by
  let c2Package := package
  let package := c2Package.toChartLocalFlowPackage
  let domain : Set ((E × E) × ℝ) := package.stateDomain ×ˢ
    Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)
  have hdomainOpen : IsOpen domain := package.stateDomain_open.prod isOpen_Ioo
  have hab : t₀ - package.variation.ε ≤ t₀ + package.variation.ε := by
    linarith [package.variation.ε_pos]
  let selectedVariation : (E × E) →
      IccPath (t₀ - package.variation.ε) (t₀ + package.variation.ε) (E × E) :=
    fun initial => fderiv ℝ package.variation.selected initial direction
  let initialPartial : ((E × E) × ℝ) → (E × E) →L[ℝ] (E × E) :=
    fun stateTime =>
      ContinuousMap.evalCLM ℝ
          (projIcc (t₀ - package.variation.ε)
            (t₀ + package.variation.ε) hab stateTime.2) ∘L
        fderiv ℝ selectedVariation stateTime.1
  let timePartial : ((E × E) × ℝ) → ℝ →L[ℝ] (E × E) :=
    fun stateTime => ContinuousLinearMap.toSpanSingleton ℝ
      (fderiv ℝ (GeodesicODE.coordinateField I M p)
        (package.jointFlow stateTime)
        (package.initialVariationAt I M p stateTime.1 stateTime.2 direction))
  let appliedDerivative : ((E × E) × ℝ) →
      ((E × E) × ℝ) →L[ℝ] (E × E) :=
    fun stateTime => (initialPartial stateTime).coprod (timePartial stateTime)
  have hselectedVariationContDiffOn : ContDiffOn ℝ 1 selectedVariation package.stateDomain := by
    exact (c2Package.selected_contDiffOn_two.fderiv_of_isOpen package.stateDomain_open
      (by norm_num)).clm_apply contDiffOn_const
  have hvariationContinuousAt (stateTime : (E × E) × ℝ)
      (hstateTime : stateTime ∈ domain) :
      ContinuousAt
        (fun nearby => package.initialVariationAt I M p nearby.1 nearby.2 direction)
        stateTime := by
    have hpath : ContinuousAt (fun nearby : (E × E) × ℝ =>
        selectedVariation nearby.1) stateTime :=
      ((hselectedVariationContDiffOn stateTime.1 hstateTime.1).contDiffAt
        (package.stateDomain_open.mem_nhds hstateTime.1)).continuousAt.comp continuousAt_fst
    have htime : ContinuousAt (fun nearby : (E × E) × ℝ =>
        projIcc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε) hab nearby.2) stateTime :=
      continuous_projIcc.continuousAt.comp continuousAt_snd
    change ContinuousAt (fun nearby =>
      selectedVariation nearby.1
        (projIcc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε) hab nearby.2)) stateTime
    exact hpath.eval htime
  have hinitialPartialContinuousAt (stateTime : (E × E) × ℝ)
      (hstateTime : stateTime ∈ domain) : ContinuousAt initialPartial stateTime := by
    rw [continuousAt_clm_apply]
    intro variationDirection
    have hsmooth : ContDiffAt ℝ 1 selectedVariation stateTime.1 :=
      (hselectedVariationContDiffOn stateTime.1 hstateTime.1).contDiffAt
        (package.stateDomain_open.mem_nhds hstateTime.1)
    have hpath : ContinuousAt (fun nearby : (E × E) × ℝ =>
        fderiv ℝ selectedVariation nearby.1 variationDirection) stateTime :=
      (ContinuousLinearMap.apply ℝ
          (IccPath (t₀ - package.variation.ε)
            (t₀ + package.variation.ε) (E × E)) variationDirection).continuous
        |>.continuousAt.comp
          ((hsmooth.continuousAt_fderiv (by norm_num)).comp continuousAt_fst)
    have htime : ContinuousAt (fun nearby : (E × E) × ℝ =>
        projIcc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε) hab nearby.2) stateTime :=
      continuous_projIcc.continuousAt.comp continuousAt_snd
    change ContinuousAt (fun nearby =>
      (fderiv ℝ selectedVariation nearby.1 variationDirection)
        (projIcc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε) hab nearby.2)) stateTime
    exact hpath.eval htime
  have htimePartialContinuousAt (stateTime : (E × E) × ℝ)
      (hstateTime : stateTime ∈ domain) : ContinuousAt timePartial stateTime := by
    have hjoint : ContDiffAt ℝ 1 package.jointFlow stateTime :=
      (package.jointFlow_contDiffOn stateTime hstateTime).contDiffAt
        (hdomainOpen.mem_nhds hstateTime)
    have hjointChart : package.jointFlow stateTime ∈
        (extChartAt I p).target ×ˢ (Set.univ : Set E) := by
      rw [package.jointFlow_eq_selected]
      exact package.selected_mem_chart stateTime.1 hstateTime.1 _
    have hfieldDerivative : ContinuousAt
        (fun nearby => fderiv ℝ (GeodesicODE.coordinateField I M p)
          (package.jointFlow nearby)) stateTime :=
      (((GeodesicODE.coordinateField_fderiv_contDiffOn I M p) _ hjointChart).contDiffAt
        ((isOpen_extChartAt_target p).prod isOpen_univ |>.mem_nhds hjointChart)).continuousAt.comp
          hjoint.continuousAt
    have happly := hfieldDerivative.clm_apply
      (hvariationContinuousAt stateTime hstateTime)
    exact ContinuousLinearEquiv.continuous
      ContinuousLinearMap.toSpanSingletonCLE |>.continuousAt.comp happly
  have hhasAppliedDerivative (stateTime : (E × E) × ℝ)
      (hstateTime : stateTime ∈ domain) :
      HasFDerivAt
        (fun nearby => package.initialVariationAt I M p nearby.1 nearby.2 direction)
        (appliedDerivative stateTime) stateTime := by
    apply (hasStrictFDerivAt_uncurry_coprod
      (f := fun initial time => package.initialVariationAt I M p initial time direction)
      (f₁ := fun initial time => initialPartial (initial, time))
      (f₂ := fun initial time => timePartial (initial, time)) ?_ ?_
      (hinitialPartialContinuousAt stateTime hstateTime)
      (htimePartialContinuousAt stateTime hstateTime)).hasFDerivAt
    · filter_upwards [hdomainOpen.mem_nhds hstateTime] with nearby hnearby
      have hsmooth : ContDiffAt ℝ 1 selectedVariation nearby.1 :=
        (hselectedVariationContDiffOn nearby.1 hnearby.1).contDiffAt
          (package.stateDomain_open.mem_nhds hnearby.1)
      have hderivative := (ContinuousMap.evalCLM ℝ
        (projIcc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε) hab nearby.2)).hasFDerivAt.comp nearby.1
            (hsmooth.differentiableAt one_ne_zero).hasFDerivAt
      change HasFDerivAt
        (fun initial => selectedVariation initial
          (projIcc (t₀ - package.variation.ε)
            (t₀ + package.variation.ε) hab nearby.2))
        (initialPartial nearby) nearby.1
      exact hderivative
    · filter_upwards [hdomainOpen.mem_nhds hstateTime] with nearby hnearby
      have htimeIcc : nearby.2 ∈ Icc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε) := Ioo_subset_Icc_self hnearby.2
      have hvariation := (package.initialVariationAt_hasDerivWithinAt I M p
        nearby.1 hnearby.1 nearby.2 htimeIcc).hasDerivAt
          (Icc_mem_nhds hnearby.2.1 hnearby.2.2)
      have happly := hvariation.clm_apply (hasDerivAt_const nearby.2 direction)
      apply HasDerivAt.hasFDerivAt
      change HasDerivAt
        (fun time => package.initialVariationAt I M p nearby.1 time direction)
        (fderiv ℝ (GeodesicODE.coordinateField I M p)
          (package.jointFlow nearby)
          (package.initialVariationAt I M p nearby.1 nearby.2 direction)) nearby.2
      rw [package.jointFlow_eq_selected, Set.projIcc_of_mem hab htimeIcc]
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using happly
  have happliedDerivativeContinuousOn : ContinuousOn appliedDerivative domain := by
    intro stateTime hstateTime
    exact (hinitialPartialContinuousAt stateTime hstateTime).continuousLinearMapCoprod
      (htimePartialContinuousAt stateTime hstateTime) |>.continuousWithinAt
  apply hdomainOpen.contDiffOn_iff.mpr
  intro stateTime hstateTime
  apply (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).2
  refine ⟨appliedDerivative,
    ⟨domain, hdomainOpen.mem_nhds hstateTime, hhasAppliedDerivative⟩, ?_⟩
  apply (contDiffAt_zero (𝕜 := ℝ)).2
  exact ⟨domain, hdomainOpen.mem_nhds hstateTime, happliedDerivativeContinuousOn⟩

/-- The arbitrary-state initial variation is `C¹` jointly in initial state
and time as a family of continuous linear maps. -/
theorem ChartLocalFlowC2Package.initialVariationAt_contDiffOn_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowC2Package I M p state₀ t₀) :
    ContDiffOn ℝ 1
      (fun stateTime => package.toChartLocalFlowPackage.initialVariationAt
        I M p stateTime.1 stateTime.2)
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) := by
  rw [contDiffOn_clm_apply]
  exact package.initialVariationAt_apply_contDiffOn_one I M p

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
/-- The shared chart-local flow is `C²` jointly in initial state and time on
its common open state-time domain. -/
theorem ChartLocalFlowC2Package.jointFlow_contDiffOn_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowC2Package I M p state₀ t₀) :
    ContDiffOn ℝ 2 package.jointFlow
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) := by
  let c2Package := package
  let package := c2Package.toChartLocalFlowPackage
  let domain : Set ((E × E) × ℝ) := package.stateDomain ×ˢ
    Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)
  have hdomainOpen : IsOpen domain := package.stateDomain_open.prod isOpen_Ioo
  let initialPartial : ((E × E) × ℝ) → (E × E) →L[ℝ] (E × E) :=
    fun stateTime => package.initialVariationAt I M p stateTime.1 stateTime.2
  let timePartial : ((E × E) × ℝ) → ℝ →L[ℝ] (E × E) :=
    fun stateTime => ContinuousLinearMap.toSpanSingleton ℝ
      (GeodesicODE.coordinateField I M p (package.jointFlow stateTime))
  let jointDerivative : ((E × E) × ℝ) →
      ((E × E) × ℝ) →L[ℝ] (E × E) :=
    fun stateTime => (initialPartial stateTime).coprod (timePartial stateTime)
  have hinitialPartial : ContDiffOn ℝ 1 initialPartial domain :=
    c2Package.initialVariationAt_contDiffOn_one I M p
  have hjointChart : MapsTo package.jointFlow domain
      ((extChartAt I p).target ×ˢ (Set.univ : Set E)) := by
    intro stateTime hstateTime
    rw [package.jointFlow_eq_selected]
    exact package.selected_mem_chart stateTime.1 hstateTime.1 _
  have hcoordinateFlow : ContDiffOn ℝ 1
      (fun stateTime => GeodesicODE.coordinateField I M p (package.jointFlow stateTime))
      domain :=
    (GeodesicODE.coordinateField_contDiffOn I M p).comp package.jointFlow_contDiffOn hjointChart
  have htimePartial : ContDiffOn ℝ 1 timePartial domain := by
    exact ContinuousLinearMap.toSpanSingletonCLE.contDiff.comp_contDiffOn hcoordinateFlow
  have hjointDerivative : ContDiffOn ℝ 1 jointDerivative domain := by
    exact (ContinuousLinearMap.coprodEquivL ℝ).contDiff.comp_contDiffOn
      (hinitialPartial.prodMk htimePartial)
  have hhasJointDerivative (stateTime : (E × E) × ℝ)
      (hstateTime : stateTime ∈ domain) :
      HasFDerivAt package.jointFlow (jointDerivative stateTime) stateTime := by
    apply (hasStrictFDerivAt_uncurry_coprod
      (f := fun initial time => package.jointFlow (initial, time))
      (f₁ := fun initial time => initialPartial (initial, time))
      (f₂ := fun initial time => timePartial (initial, time)) ?_ ?_ ?_ ?_).hasFDerivAt
    · filter_upwards [hdomainOpen.mem_nhds hstateTime] with nearby hnearby
      exact package.jointFlow_initial_hasFDerivAt I M p nearby.1 hnearby.1
        ⟨nearby.2, hnearby.2⟩
    · filter_upwards [hdomainOpen.mem_nhds hstateTime] with nearby hnearby
      exact (package.jointFlow_time_hasDerivAt I M p nearby.1 hnearby.1
        ⟨nearby.2, hnearby.2⟩).hasFDerivAt
    · exact ((hinitialPartial stateTime hstateTime).contDiffAt
        (hdomainOpen.mem_nhds hstateTime)).continuousAt
    · exact ((htimePartial stateTime hstateTime).contDiffAt
        (hdomainOpen.mem_nhds hstateTime)).continuousAt
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ package.jointFlow) domain :=
    hjointDerivative.congr fun stateTime hstateTime =>
      (hhasJointDerivative stateTime hstateTime).fderiv
  change ContDiffOn ℝ 2 package.jointFlow domain
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hdomainOpen]
  exact ⟨package.jointFlow_contDiffOn.differentiableOn one_ne_zero, by simp, hfderiv⟩

/-- The joint flow of one chart-local package is `C²` on its common open
state-time domain. -/
theorem localFlow_contDiff_initial_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : ChartLocalFlowC2Package I M p state₀ t₀) :
    ContDiffOn ℝ 2 package.jointFlow
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :=
  package.jointFlow_contDiffOn_two I M p

/-- The joint flow of one chart-local package is `C¹` on its common open
state-time domain. -/
theorem localFlow_contDiff_initial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : ChartLocalFlowPackage I M p state₀ t₀) :
    ContDiffOn ℝ 1 package.jointFlow
      (package.stateDomain ×ˢ
        Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :=
  package.jointFlow_contDiffOn

/-- The initial-state variation and its uniqueness are fields of the same
chart-contained package as joint flow regularity. -/
theorem localFlow_variationalEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : ChartLocalFlowPackage I M p state₀ t₀) :
    (∀ time : Icc (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
      package.variation.initialVariation time =
        initialVariationPath
          (fderiv ℝ package.variation.selected state₀) time) ∧
      package.variation.initialVariation t₀ = 1 ∧
      (∀ (time : ℝ)
          (htime : time ∈ Icc (t₀ - package.variation.ε)
            (t₀ + package.variation.ε)),
        HasDerivWithinAt package.variation.initialVariation
          (fderiv ℝ (GeodesicODE.coordinateField I M p)
              (package.variation.selected state₀ ⟨time, htime⟩) ∘L
            package.variation.initialVariation time)
          (Icc (t₀ - package.variation.ε)
            (t₀ + package.variation.ε)) time) ∧
      ∀ candidate : ℝ → (E × E) →L[ℝ] (E × E),
        candidate t₀ = 1 →
        ContinuousOn candidate
          (Icc (t₀ - package.variation.ε) (t₀ + package.variation.ε)) →
        (∀ (time : ℝ)
            (htime : time ∈ Ioo (t₀ - package.variation.ε)
              (t₀ + package.variation.ε)),
          HasDerivAt candidate
            (fderiv ℝ (GeodesicODE.coordinateField I M p)
                (package.variation.selected state₀
                  ⟨time, Ioo_subset_Icc_self htime⟩) ∘L
              candidate time) time) →
        Set.EqOn candidate package.variation.initialVariation
          (Icc (t₀ - package.variation.ε)
            (t₀ + package.variation.ε)) :=
  ⟨package.variation.variation_eq,
    package.variation.variation_anchor,
    package.variation.variation_hasDerivWithinAt,
    package.variation.variation_unique⟩

/-- Every selected orbit in the common state neighborhood remains in the
coordinate rectangle for the whole certified interval. -/
theorem localFlow_mem_chartTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : ChartLocalFlowPackage I M p state₀ t₀) :
    ∀ initial ∈ package.stateDomain,
      ∀ time : Icc (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
        package.variation.selected initial time ∈
          (extChartAt I p).target ×ˢ (Set.univ : Set E) :=
  package.selected_mem_chart

end Submission.GeodesicFlow
