import Submission.Leading

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter
open LeanEval.Analysis.WignerSemicircleProblem

namespace Submission.Moments

noncomputable def semicircleProbability : ProbabilityMeasure ℝ :=
  ⟨semicircleLaw, IsProbabilityMeasure.mk Helpers.semicircleLaw_apply_univ⟩

noncomputable def adaptiveESDProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ProbabilityMeasure ℝ :=
  if nPos : 0 < n then
    ⟨Helpers.adaptiveNormalizedESD μ X n ω,
      IsProbabilityMeasure.mk (Helpers.adaptiveNormalizedESD_apply_univ μ X ω nPos)⟩
  else semicircleProbability

theorem coe_adaptiveESDProbability_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (nPos : 0 < n) (ω : Ω) :
    (adaptiveESDProbability μ X n ω : Measure ℝ) =
      Helpers.adaptiveNormalizedESD μ X n ω := by
  simp [adaptiveESDProbability, nPos]

theorem coe_semicircleProbability :
    (semicircleProbability : Measure ℝ) = semicircleLaw := rfl

noncomputable def adaptiveRandomMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (length n : ℕ) (ω : Ω) : ℝ :=
  ∫ x, x ^ length ∂(adaptiveESDProbability μ X n ω : Measure ℝ)

theorem adaptiveRandomMoment_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (length : ℕ)
    {n : ℕ} (nPos : 0 < n) (ω : Ω) :
    adaptiveRandomMoment μ X length n ω =
      (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
        ((Helpers.adaptiveNormalizedWignerMatrix μ X n ω ^ length).trace).re := by
  rw [adaptiveRandomMoment, coe_adaptiveESDProbability_of_pos μ X nPos]
  exact Helpers.integral_pow_adaptiveNormalizedESD μ X n length ω

noncomputable def descFactorialRatio (order n : ℕ) : ℝ :=
  (n.descFactorial order : ℝ) / (n : ℝ) ^ order

theorem tendsto_nat_sub_div_nat_one (offset : ℕ) :
    Tendsto (fun n : ℕ => ((n - offset : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  have inverseLimit : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have offsetLimit : Tendsto (fun n : ℕ => (offset : ℝ) * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using inverseLimit.const_mul (offset : ℝ)
  have oneLimit : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have oneMinus := oneLimit.sub offsetLimit
  have oneMinus' : Tendsto (fun n : ℕ => 1 - (offset : ℝ) * (n : ℝ)⁻¹)
      atTop (𝓝 1) := by simpa using oneMinus
  refine Tendsto.congr' ?_ oneMinus'
  filter_upwards [eventually_ge_atTop offset, eventually_gt_atTop 0] with n offsetLe nPos
  rw [Nat.cast_sub offsetLe]
  field_simp

theorem tendsto_descFactorialRatio_one (order : ℕ) :
    Tendsto (descFactorialRatio order) atTop (𝓝 1) := by
  induction order with
  | zero =>
      have ratioZero : descFactorialRatio 0 = fun _ : ℕ => (1 : ℝ) := by
        funext n
        simp [descFactorialRatio]
      rw [ratioZero]
      exact tendsto_const_nhds
  | succ order inductionHypothesis =>
      have productLimit := (tendsto_nat_sub_div_nat_one order).mul inductionHypothesis
      have productLimit' : Tendsto
          (fun n : ℕ => ((n - order : ℕ) : ℝ) / (n : ℝ) *
            descFactorialRatio order n) atTop (𝓝 1) := by
        simpa using productLimit
      refine Tendsto.congr' ?_ productLimit'
      filter_upwards [eventually_gt_atTop 0] with n nPos
      simp only [descFactorialRatio, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      field_simp

theorem leading_normalization_identity (nodeCount n : ℕ) (nPos : 0 < n) :
    (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * nodeCount) *
        (catalan nodeCount * n.descFactorial (nodeCount + 1) : ℕ) =
      (catalan nodeCount : ℝ) * descFactorialRatio (nodeCount + 1) n := by
  have nNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nPos.ne'
  have sqrtSquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have sqrtPower : (Real.sqrt n)⁻¹ ^ (2 * nodeCount) =
      ((n : ℝ)⁻¹) ^ nodeCount := by
    rw [pow_mul, inv_pow, sqrtSquare]
  rw [sqrtPower, Nat.cast_mul]
  unfold descFactorialRatio
  rw [inv_pow]
  field_simp
  rw [pow_succ]
  ring

theorem tendsto_adaptiveProfileContribution_leading
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {nodeCount : ℕ} (nodesPos : 0 < nodeCount) :
    Tendsto
      (Walks.adaptiveProfileContribution μ X (2 * nodeCount)
        (nodeCount + 1) nodeCount)
      atTop (𝓝 (catalan nodeCount : ℝ)) := by
  have pairedEventually :=
    Walks.eventually_adaptiveProfileContribution_eq_card_of_paired h
      (length := 2 * nodeCount) (vertexCount := nodeCount + 1)
      (edgeCount := nodeCount) (lengthPos := by omega) (twiceEdges := by omega)
  have exactEventually : ∀ᶠ n : ℕ in atTop,
      Walks.adaptiveProfileContribution μ X (2 * nodeCount)
          (nodeCount + 1) nodeCount n =
        (catalan nodeCount : ℝ) *
          descFactorialRatio (nodeCount + 1) n := by
    filter_upwards [pairedEventually, eventually_gt_atTop 0] with n contributionEq nPos
    rw [contributionEq, Leading.card_walksWithProfile_leading nodesPos]
    exact leading_normalization_identity nodeCount n nPos
  have scaledLimit : Tendsto
      (fun n => (catalan nodeCount : ℝ) * descFactorialRatio (nodeCount + 1) n)
      atTop (𝓝 (catalan nodeCount : ℝ)) := by
    simpa using (tendsto_descFactorialRatio_one (nodeCount + 1)).const_mul
      (catalan nodeCount : ℝ)
  exact (tendsto_congr' exactEventually).2 scaledLimit

noncomputable def adaptiveExpectedMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (length n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
    ∫ ω, ((Helpers.adaptiveNormalizedWignerMatrix μ X n ω ^ length).trace).re ∂μ

theorem eventually_adaptiveExpectedMoment_eq_sum_profiles
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    ∀ᶠ n : ℕ in atTop,
      adaptiveExpectedMoment μ X length n =
        ∑ vertexCount ∈ Finset.range (length + 1),
          ∑ edgeCount ∈ Finset.range (length + 1),
            Walks.adaptiveProfileContribution μ X length vertexCount edgeCount n := by
  filter_upwards [h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
    with n varianceLower
  rw [adaptiveExpectedMoment]
  simp only [Helpers.adaptiveNormalizedWignerMatrix]
  have traceEq := Walks.integral_trace_pow_succ_re_eq_singletonFree h
    (Helpers.adaptiveCutoff_nonneg μ X n) n (length - 1) varianceLower
  rw [Nat.sub_add_cancel lengthPos] at traceEq
  rw [traceEq]
  rw [Walks.sum_singletonFreeWalks_eq_sum_profiles]
  have rangeEq : length - 1 + 2 = length + 1 := by omega
  rw [rangeEq]
  simp_rw [Walks.adaptiveProfileContribution]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro vertexCount _
  rw [Finset.mul_sum]

theorem integral_adaptiveRandomMoment_eq_expected
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → ℕ → Ω → ℝ) (length : ℕ) {n : ℕ} (nPos : 0 < n) :
    (∫ ω, adaptiveRandomMoment μ X length n ω ∂μ) =
      adaptiveExpectedMoment μ X length n := by
  rw [adaptiveExpectedMoment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [adaptiveRandomMoment_eq_trace μ X length nPos]

noncomputable def limitingMoment (length : ℕ) : ℝ :=
  if Even length then (catalan (length / 2) : ℝ) else 0

theorem tendsto_sum_adaptiveProfileContribution
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    Tendsto
      (fun n : ℕ =>
        ∑ vertexCount ∈ Finset.range (length + 1),
          ∑ edgeCount ∈ Finset.range (length + 1),
            Walks.adaptiveProfileContribution μ X length vertexCount edgeCount n)
      atTop (𝓝 (limitingMoment length)) := by
  by_cases lengthEven : Even length
  · obtain ⟨nodeCount, lengthEq⟩ := even_iff_exists_two_mul.mp lengthEven
    subst length
    have nodesPos : 0 < nodeCount := by omega
    have componentLimits : ∀ vertexCount ∈ Finset.range (2 * nodeCount + 1),
        ∀ edgeCount ∈ Finset.range (2 * nodeCount + 1),
          Tendsto (Walks.adaptiveProfileContribution μ X (2 * nodeCount)
            vertexCount edgeCount) atTop
            (𝓝 (if vertexCount = nodeCount + 1 ∧ edgeCount = nodeCount then
              (catalan nodeCount : ℝ) else 0)) := by
      intro vertexCount _ edgeCount _
      by_cases leading : vertexCount = nodeCount + 1 ∧ edgeCount = nodeCount
      · rcases leading with ⟨rfl, rfl⟩
        simpa using tendsto_adaptiveProfileContribution_leading h nodesPos
      · simpa [leading] using
          Walks.tendsto_adaptiveProfileContribution_zero_of_nonleading h
            (lengthPos := by omega) (by omega)
    have summed := tendsto_finsetSum (Finset.range (2 * nodeCount + 1)) fun vertexCount _ =>
      tendsto_finsetSum (Finset.range (2 * nodeCount + 1))
        (componentLimits vertexCount (by assumption))
    have vertexMem : nodeCount + 1 ∈ Finset.range (2 * nodeCount + 1) := by
      simp
      omega
    have edgeMem : nodeCount ∈ Finset.range (2 * nodeCount + 1) := by
      simp
      omega
    have sumEq :
        (∑ vertexCount ∈ Finset.range (2 * nodeCount + 1),
          ∑ edgeCount ∈ Finset.range (2 * nodeCount + 1),
            if vertexCount = nodeCount + 1 ∧ edgeCount = nodeCount then
              (catalan nodeCount : ℝ) else 0) = (catalan nodeCount : ℝ) := by
      rw [Finset.sum_eq_single (nodeCount + 1)]
      · rw [Finset.sum_eq_single nodeCount]
        · simp
        · intro edge edgeIn edgeNe
          simp [edgeNe]
        · exact fun edgeNotIn => (edgeNotIn edgeMem).elim
      · intro vertex vertexIn vertexNe
        simp [vertexNe]
      · exact fun vertexNotIn => (vertexNotIn vertexMem).elim
    rw [sumEq] at summed
    have halfEq : 2 * nodeCount / 2 = nodeCount := by omega
    simpa [limitingMoment, show Even (2 * nodeCount) from
      (even_iff_exists_two_mul.mpr ⟨nodeCount, rfl⟩), halfEq] using summed
  · have componentLimits : ∀ vertexCount ∈ Finset.range (length + 1),
        ∀ edgeCount ∈ Finset.range (length + 1),
          Tendsto (Walks.adaptiveProfileContribution μ X length
            vertexCount edgeCount) atTop (𝓝 0) := by
      intro vertexCount _ edgeCount _
      exact Walks.tendsto_adaptiveProfileContribution_zero_of_nonleading h
        lengthPos (by
          intro leading
          apply lengthEven
          exact even_iff_exists_two_mul.mpr ⟨edgeCount, leading.1.symm⟩)
    have summed := tendsto_finsetSum (Finset.range (length + 1)) fun vertexCount vertexMem =>
      tendsto_finsetSum (Finset.range (length + 1))
        (componentLimits vertexCount vertexMem)
    simpa [limitingMoment, lengthEven] using summed

theorem tendsto_adaptiveExpectedMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    Tendsto (adaptiveExpectedMoment μ X length) atTop
      (𝓝 (limitingMoment length)) := by
  exact (tendsto_congr'
    (eventually_adaptiveExpectedMoment_eq_sum_profiles h lengthPos)).2
      (tendsto_sum_adaptiveProfileContribution h lengthPos)

end Submission.Moments
