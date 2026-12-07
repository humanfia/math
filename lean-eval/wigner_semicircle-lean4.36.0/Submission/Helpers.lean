import ChallengeDeps

open LeanEval.Analysis.WignerSemicircleProblem
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open Unitary

namespace Submission.Helpers

abbrev UpperIndex := {pair : ℕ × ℕ // pair.1 ≤ pair.2}

def referenceUpperIndex : UpperIndex := ⟨(0, 0), le_rfl⟩

def symmetricUpperIndex (i j : ℕ) : UpperIndex :=
  ⟨(min i j, max i j), min_le_max⟩

abbrev SizeUpperIndex (n : ℕ) := {pair : Fin n × Fin n // pair.1 ≤ pair.2}

def SizeUpperIndex.toUpperIndex {n : ℕ} (index : SizeUpperIndex n) : UpperIndex :=
  ⟨((index.val.1 : ℕ), (index.val.2 : ℕ)), by exact_mod_cast index.property⟩

theorem SizeUpperIndex.toUpperIndex_injective {n : ℕ} :
    Function.Injective (SizeUpperIndex.toUpperIndex : SizeUpperIndex n → UpperIndex) := by
  intro index index' equal
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg (fun value => value.val.1) equal
  · exact congrArg (fun value => value.val.2) equal

def upperEntry {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (index : UpperIndex) : Ω → ℝ :=
  X index.val.1 index.val.2

structure WignerEntryFamily {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : Prop where
  measurable : ∀ index, Measurable (upperEntry X index)
  independent : iIndepFun (upperEntry X) μ
  identDistrib : ∀ index index', IdentDistrib (upperEntry X index) (upperEntry X index') μ μ
  integrable : ∀ index, Integrable (upperEntry X index) μ
  squareIntegrable : ∀ index, Integrable (fun ω => (upperEntry X index ω) ^ 2) μ
  mean : ∀ index, ∫ ω, upperEntry X index ω ∂μ = 0
  secondMoment : ∀ index, ∫ ω, (upperEntry X index ω) ^ 2 ∂μ = 1

theorem wignerEntryFamily_of_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hXMeas : ∀ i j, Measurable (X i j))
    (hXIndep : iIndepFun (fun index : UpperIndex => X index.val.1 index.val.2) μ)
    (hXIid : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hXInt : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (hXSqInt : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 2) μ)
    (hXMean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hXVar : ∀ i j, i ≤ j → ∫ ω, (X i j ω) ^ 2 ∂μ = 1) :
    WignerEntryFamily μ X where
  measurable index := hXMeas index.val.1 index.val.2
  independent := hXIndep
  identDistrib index index' :=
    hXIid index.val.1 index.val.2 index'.val.1 index'.val.2 index.property index'.property
  integrable index := hXInt index.val.1 index.val.2 index.property
  squareIntegrable index := hXSqInt index.val.1 index.val.2 index.property
  mean index := hXMean index.val.1 index.val.2 index.property
  secondMoment index := hXVar index.val.1 index.val.2 index.property

noncomputable def truncateAt (cutoff x : ℝ) : ℝ :=
  if |x| ≤ cutoff then x else 0

noncomputable def tailFirst (cutoff x : ℝ) : ℝ :=
  if cutoff < |x| then x else 0

noncomputable def tailSquare (cutoff x : ℝ) : ℝ :=
  if cutoff < |x| then x ^ 2 else 0

theorem truncateAt_add_tailFirst (cutoff x : ℝ) :
    truncateAt cutoff x + tailFirst cutoff x = x := by
  unfold truncateAt tailFirst
  by_cases kept : |x| ≤ cutoff
  · simp [kept, not_lt_of_ge kept]
  · simp [kept, lt_of_not_ge kept]

theorem truncateAt_sq_add_tailSquare (cutoff x : ℝ) :
    truncateAt cutoff x ^ 2 + tailSquare cutoff x = x ^ 2 := by
  unfold truncateAt tailSquare
  by_cases kept : |x| ≤ cutoff
  · simp [kept, not_lt_of_ge kept]
  · simp [kept, lt_of_not_ge kept]

theorem measurable_truncateAt (cutoff : ℝ) : Measurable (truncateAt cutoff) := by
  unfold truncateAt
  exact measurable_id.ite (measurableSet_le measurable_abs measurable_const) measurable_const

theorem measurable_tailFirst (cutoff : ℝ) : Measurable (tailFirst cutoff) := by
  unfold tailFirst
  exact measurable_id.ite (measurableSet_lt measurable_const measurable_abs) measurable_const

theorem measurable_tailSquare (cutoff : ℝ) : Measurable (tailSquare cutoff) := by
  unfold tailSquare
  exact (measurable_id.pow_const 2).ite
    (measurableSet_lt measurable_const measurable_abs) measurable_const

theorem tailSquare_nonneg (cutoff x : ℝ) : 0 ≤ tailSquare cutoff x := by
  unfold tailSquare
  split <;> positivity

theorem tailSquare_le_sq (cutoff x : ℝ) : tailSquare cutoff x ≤ x ^ 2 := by
  unfold tailSquare
  split
  · exact le_rfl
  · positivity

theorem tailSquare_antitone {lower upper x : ℝ} (cutoffOrder : lower ≤ upper) :
    tailSquare upper x ≤ tailSquare lower x := by
  unfold tailSquare
  by_cases hUpper : upper < |x|
  · have hLower : lower < |x| := lt_of_le_of_lt cutoffOrder hUpper
    simp [hUpper, hLower]
  · by_cases hLower : lower < |x|
    · simp [hUpper, hLower, sq_nonneg]
    · simp [hUpper, hLower]

theorem integrable_tailSquare_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ) (cutoff : ℝ) :
    Integrable (fun ω => tailSquare cutoff (Y ω)) μ := by
  apply hY2.mono ((measurable_tailSquare cutoff).comp hY).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Function.comp_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (tailSquare_nonneg _ _), abs_of_nonneg (sq_nonneg _)]
  exact tailSquare_le_sq cutoff (Y ω)

theorem identDistrib_comp_truncateAt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {Y : Ω → ℝ} {Y' : Ω' → ℝ}
    (h : IdentDistrib Y Y' μ μ') (cutoff : ℝ) :
    IdentDistrib (truncateAt cutoff ∘ Y) (truncateAt cutoff ∘ Y') μ μ' :=
  h.comp (measurable_truncateAt cutoff)

theorem integral_truncateAt_eq_of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {Y : Ω → ℝ} {Y' : Ω' → ℝ} (h : IdentDistrib Y Y' μ μ') (cutoff : ℝ) :
    ∫ ω, truncateAt cutoff (Y ω) ∂μ = ∫ ω, truncateAt cutoff (Y' ω) ∂μ' := by
  simpa [Function.comp_def] using (identDistrib_comp_truncateAt h cutoff).integral_eq

theorem integral_tailFirst_eq_of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {Y : Ω → ℝ} {Y' : Ω' → ℝ} (h : IdentDistrib Y Y' μ μ') (cutoff : ℝ) :
    ∫ ω, tailFirst cutoff (Y ω) ∂μ = ∫ ω, tailFirst cutoff (Y' ω) ∂μ' := by
  simpa [Function.comp_def] using (h.comp (measurable_tailFirst cutoff)).integral_eq

theorem integral_tailSquare_eq_of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {Y : Ω → ℝ} {Y' : Ω' → ℝ} (h : IdentDistrib Y Y' μ μ') (cutoff : ℝ) :
    ∫ ω, tailSquare cutoff (Y ω) ∂μ = ∫ ω, tailSquare cutoff (Y' ω) ∂μ' := by
  simpa [Function.comp_def] using (h.comp (measurable_tailSquare cutoff)).integral_eq

theorem tendsto_integral_tailFirst_nat_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y) (hYInt : Integrable Y μ) :
    Tendsto (fun n : ℕ => ∫ ω, tailFirst n (Y ω) ∂μ) atTop (𝓝 0) := by
  let tail : ℕ → Set Ω := fun n => {ω | (n : ℝ) < |Y ω|}
  have tailMeasurable : ∀ n, MeasurableSet (tail n) := fun n =>
    measurableSet_lt measurable_const hY.abs
  have tailAntitone : Antitone tail := by
    intro a b hab ω hω
    change (a : ℝ) < |Y ω|
    change (b : ℝ) < |Y ω| at hω
    exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hω
  have tailInter : ⋂ n, tail n = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    push Not
    refine ⟨Nat.ceil |Y ω|, ?_⟩
    change ¬(Nat.ceil |Y ω| : ℝ) < |Y ω|
    exact not_lt_of_ge (Nat.le_ceil |Y ω|)
  have convergence := tendsto_setIntegral_of_antitone tailMeasurable tailAntitone
    ⟨0, hYInt.integrableOn⟩
  rw [tailInter] at convergence
  have integralEq : ∀ n : ℕ,
      ∫ ω, tailFirst n (Y ω) ∂μ = ∫ ω in tail n, Y ω ∂μ := by
    intro n
    rw [← integral_indicator (tailMeasurable n)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [tailFirst, tail, Set.indicator_apply]
  simpa only [integralEq, setIntegral_empty] using convergence

theorem tendsto_integral_tailSquare_nat_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (hY2 : Integrable (fun ω => (Y ω) ^ 2) μ) :
    Tendsto (fun n : ℕ => ∫ ω, tailSquare n (Y ω) ∂μ) atTop (𝓝 0) := by
  let tail : ℕ → Set Ω := fun n => {ω | (n : ℝ) < |Y ω|}
  have tailMeasurable : ∀ n, MeasurableSet (tail n) := fun n =>
    measurableSet_lt measurable_const hY.abs
  have tailAntitone : Antitone tail := by
    intro a b hab ω hω
    change (a : ℝ) < |Y ω|
    change (b : ℝ) < |Y ω| at hω
    exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hω
  have tailInter : ⋂ n, tail n = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    push Not
    refine ⟨Nat.ceil |Y ω|, ?_⟩
    change ¬(Nat.ceil |Y ω| : ℝ) < |Y ω|
    exact not_lt_of_ge (Nat.le_ceil |Y ω|)
  have convergence := tendsto_setIntegral_of_antitone tailMeasurable tailAntitone
    ⟨0, hY2.integrableOn⟩
  rw [tailInter] at convergence
  have integralEq : ∀ n : ℕ,
      ∫ ω, tailSquare n (Y ω) ∂μ =
        ∫ ω in tail n, (Y ω) ^ 2 ∂μ := by
    intro n
    rw [← integral_indicator (tailMeasurable n)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [tailSquare, tail, Set.indicator_apply]
  simpa only [integralEq, setIntegral_empty] using convergence

theorem tendsto_integral_tailSquare_real_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ) :
    Tendsto (fun cutoff : ℝ => ∫ ω, tailSquare cutoff (Y ω) ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro lower lowerNeg
    filter_upwards [] with cutoff
    have integralNonneg : 0 ≤ ∫ ω, tailSquare cutoff (Y ω) ∂μ :=
      integral_nonneg fun ω => tailSquare_nonneg cutoff (Y ω)
    linarith
  · intro upper upperPos
    have natConvergence := tendsto_integral_tailSquare_nat_of_integrable μ Y hY hY2
    have eventuallySmall : ∀ᶠ n : ℕ in atTop,
        (∫ ω, tailSquare n (Y ω) ∂μ) < upper :=
      natConvergence.eventually (Iio_mem_nhds upperPos)
    rcases (eventually_atTop.1 eventuallySmall) with ⟨threshold, thresholdBound⟩
    filter_upwards [eventually_ge_atTop (threshold : ℝ)] with cutoff cutoffLower
    have integralOrder : (∫ ω, tailSquare cutoff (Y ω) ∂μ) ≤
        ∫ ω, tailSquare threshold (Y ω) ∂μ := by
      apply integral_mono
      · exact integrable_tailSquare_of_integrable_sq hY hY2 cutoff
      · exact integrable_tailSquare_of_integrable_sq hY hY2 threshold
      · intro ω
        exact tailSquare_antitone cutoffLower
    exact lt_of_le_of_lt integralOrder (thresholdBound threshold le_rfl)

theorem WignerEntryFamily.integral_tailFirst_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (index index' : UpperIndex) (cutoff : ℝ) :
    ∫ ω, tailFirst cutoff (upperEntry X index ω) ∂μ =
      ∫ ω, tailFirst cutoff (upperEntry X index' ω) ∂μ :=
  integral_tailFirst_eq_of_identDistrib (h.identDistrib index index') cutoff

theorem WignerEntryFamily.integral_tailSquare_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (index index' : UpperIndex) (cutoff : ℝ) :
    ∫ ω, tailSquare cutoff (upperEntry X index ω) ∂μ =
      ∫ ω, tailSquare cutoff (upperEntry X index' ω) ∂μ :=
  integral_tailSquare_eq_of_identDistrib (h.identDistrib index index') cutoff

theorem WignerEntryFamily.tendsto_integral_tailFirst_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (index : UpperIndex) :
    Tendsto (fun n : ℕ => ∫ ω, tailFirst n (upperEntry X index ω) ∂μ)
      atTop (𝓝 0) :=
  tendsto_integral_tailFirst_nat_of_integrable μ (upperEntry X index) (h.measurable index)
    (h.integrable index)

theorem WignerEntryFamily.tendsto_integral_tailSquare_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (index : UpperIndex) :
    Tendsto (fun n : ℕ => ∫ ω, tailSquare n (upperEntry X index ω) ∂μ)
      atTop (𝓝 0) :=
  tendsto_integral_tailSquare_nat_of_integrable μ (upperEntry X index) (h.measurable index)
    (h.squareIntegrable index)

noncomputable def commonTailSquareEnergy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, tailSquare cutoff (upperEntry X referenceUpperIndex ω) ∂μ

theorem WignerEntryFamily.commonTailSquareEnergy_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (_h : WignerEntryFamily μ X) (cutoff : ℝ) :
    0 ≤ commonTailSquareEnergy μ cutoff X := by
  exact integral_nonneg fun ω => tailSquare_nonneg cutoff (upperEntry X referenceUpperIndex ω)

theorem WignerEntryFamily.tendsto_commonTailSquareEnergy_real {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) :
    Tendsto (fun cutoff : ℝ => commonTailSquareEnergy μ cutoff X) atTop (𝓝 0) :=
  tendsto_integral_tailSquare_real_of_integrable μ (upperEntry X referenceUpperIndex)
    (h.measurable referenceUpperIndex) (h.squareIntegrable referenceUpperIndex)

noncomputable def cutoffBaseline (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt n)

noncomputable def cutoffEpsilon {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  max (cutoffBaseline n)⁻¹
    (Real.sqrt (Real.sqrt (commonTailSquareEnergy μ (cutoffBaseline n) X)))

noncomputable def adaptiveCutoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt n * cutoffEpsilon μ X n

noncomputable def commonTailProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) : ℝ :=
  μ.real {ω | cutoff < |upperEntry X referenceUpperIndex ω|}

noncomputable def tailProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (index : UpperIndex) : ℝ :=
  μ.real {ω | cutoff < |upperEntry X index ω|}

noncomputable def tailIndicator {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (index : UpperIndex) (ω : Ω) : ℝ :=
  if cutoff < |upperEntry X index ω| then 1 else 0

noncomputable def centeredTailIndicator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    (index : UpperIndex) (ω : Ω) : ℝ :=
  tailIndicator cutoff X index ω - tailProbability μ cutoff X index

theorem WignerEntryFamily.tailProbability_eq_common {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    tailProbability μ cutoff X index = commonTailProbability μ cutoff X := by
  rw [tailProbability, commonTailProbability, measureReal_def, measureReal_def]
  congr 1
  have absoluteLaw := (h.identDistrib index referenceUpperIndex).comp measurable_abs
  change μ ((fun ω => |upperEntry X index ω|) ⁻¹' Set.Ioi cutoff) =
    μ ((fun ω => |upperEntry X referenceUpperIndex ω|) ⁻¹' Set.Ioi cutoff)
  simpa only [Function.comp_def] using
    absoluteLaw.measure_preimage_eq (measurableSet_Ioi : MeasurableSet (Set.Ioi cutoff))

theorem WignerEntryFamily.tailIndicator_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) : Measurable (tailIndicator cutoff X index) := by
  unfold tailIndicator
  exact measurable_const.ite
    (measurableSet_lt measurable_const (h.measurable index).abs) measurable_const

theorem WignerEntryFamily.centeredTailIndicator_measurable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    Measurable (centeredTailIndicator μ cutoff X index) :=
  (h.tailIndicator_measurable cutoff index).sub measurable_const

theorem WignerEntryFamily.integral_tailIndicator {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    ∫ ω, tailIndicator cutoff X index ω ∂μ = tailProbability μ cutoff X index := by
  let tail : Set Ω := {ω | cutoff < |upperEntry X index ω|}
  have tailMeasurable : MeasurableSet tail :=
    measurableSet_lt measurable_const (h.measurable index).abs
  rw [tailProbability, ← integral_indicator_one tailMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp [tailIndicator, tail, Set.indicator_apply]

theorem WignerEntryFamily.centeredTailIndicator_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    Integrable (centeredTailIndicator μ cutoff X index) μ := by
  apply Integrable.sub _ (integrable_const _)
  apply Integrable.of_mem_Icc (a := (0 : ℝ)) (b := 1)
  · exact (h.tailIndicator_measurable cutoff index).aemeasurable
  · filter_upwards [] with ω
    show tailIndicator cutoff X index ω ∈ Set.Icc (0 : ℝ) 1
    unfold tailIndicator
    split <;> simp

theorem WignerEntryFamily.tailIndicator_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    Integrable (tailIndicator cutoff X index) μ := by
  apply ((h.centeredTailIndicator_integrable cutoff index).add
    (integrable_const (tailProbability μ cutoff X index))).congr
  filter_upwards [] with ω
  simp [centeredTailIndicator]

theorem WignerEntryFamily.integral_centeredTailIndicator {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    ∫ ω, centeredTailIndicator μ cutoff X index ω ∂μ = 0 := by
  change (∫ ω, tailIndicator cutoff X index ω - tailProbability μ cutoff X index ∂μ) = 0
  rw [integral_sub]
  · rw [h.integral_tailIndicator]
    simp
  · apply ((h.centeredTailIndicator_integrable cutoff index).add
      (integrable_const (tailProbability μ cutoff X index))).congr
    filter_upwards [] with ω
    simp [centeredTailIndicator]
  · exact integrable_const _

theorem WignerEntryFamily.centeredTailIndicator_independent {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) :
    iIndepFun (centeredTailIndicator μ cutoff X) μ := by
  let transform : UpperIndex → ℝ → ℝ := fun index x =>
    (if cutoff < |x| then 1 else 0) - tailProbability μ cutoff X index
  have transformMeasurable : ∀ index, Measurable (transform index) := fun _ => by
    unfold transform
    exact (measurable_const.ite
      (measurableSet_lt measurable_const measurable_abs) measurable_const).sub measurable_const
  have independence := h.independent.comp transform transformMeasurable
  change iIndepFun (fun index ω =>
    (if cutoff < |upperEntry X index ω| then 1 else 0) -
      tailProbability μ cutoff X index) μ
  simpa only [transform, Function.comp_def] using independence

theorem WignerEntryFamily.centeredTailIndicator_size_independent {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (n : ℕ) :
    iIndepFun (fun index : SizeUpperIndex n =>
      centeredTailIndicator μ cutoff X index.toUpperIndex) μ :=
  h.centeredTailIndicator_independent cutoff |>.precomp
    SizeUpperIndex.toUpperIndex_injective

theorem abs_centeredTailIndicator_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (index : UpperIndex) (ω : Ω) :
    |centeredTailIndicator μ cutoff X index ω| ≤ 1 := by
  have probabilityNonneg : 0 ≤ tailProbability μ cutoff X index := measureReal_nonneg
  have probabilityLeOne : tailProbability μ cutoff X index ≤ 1 := measureReal_le_one
  unfold centeredTailIndicator tailIndicator
  split <;> simp_all [abs_of_nonneg, abs_of_nonpos]

theorem WignerEntryFamily.centeredTailIndicator_pow_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) (exponent : ℕ) :
    Integrable (fun ω => centeredTailIndicator μ cutoff X index ω ^ exponent) μ := by
  apply Integrable.of_mem_Icc (a := (-1 : ℝ)) (b := 1)
  · exact (h.centeredTailIndicator_measurable cutoff index).pow_const exponent |>.aemeasurable
  · filter_upwards [] with ω
    have absoluteBound := abs_centeredTailIndicator_le_one (μ := μ) cutoff X index ω
    have powerBound : |centeredTailIndicator μ cutoff X index ω| ^ exponent ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) absoluteBound exponent
    rw [← abs_pow] at powerBound
    exact (abs_le.mp powerBound)

theorem WignerEntryFamily.integral_centeredTailIndicator_sq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    (∫ ω, centeredTailIndicator μ cutoff X index ω ^ 2 ∂μ) =
      tailProbability μ cutoff X index - tailProbability μ cutoff X index ^ 2 := by
  let probability := tailProbability μ cutoff X index
  have expanded : (fun ω => centeredTailIndicator μ cutoff X index ω ^ 2) =
      fun ω => (1 - 2 * probability) * tailIndicator cutoff X index ω + probability ^ 2 := by
    funext ω
    unfold centeredTailIndicator tailIndicator
    by_cases bad : cutoff < |upperEntry X index ω|
    · simp [bad, probability]
      ring
    · simp [bad, probability]
  rw [expanded, integral_add, integral_const_mul, h.integral_tailIndicator, integral_const]
  · simp [probability]
    ring
  · exact (h.tailIndicator_integrable cutoff index).const_mul (1 - 2 * probability)
  · exact integrable_const _

theorem WignerEntryFamily.abs_integral_centeredTailIndicator_pow_le_probability
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) {exponent : ℕ} (exponentLower : 2 ≤ exponent) :
    |∫ ω, centeredTailIndicator μ cutoff X index ω ^ exponent ∂μ| ≤
      tailProbability μ cutoff X index := by
  let centered := centeredTailIndicator μ cutoff X index
  let probability := tailProbability μ cutoff X index
  have pointwise : ∀ ω, |centered ω ^ exponent| ≤ centered ω ^ 2 := by
    intro ω
    have absoluteBound : |centered ω| ≤ 1 :=
      abs_centeredTailIndicator_le_one (μ := μ) cutoff X index ω
    calc
      |centered ω ^ exponent| = |centered ω| ^ exponent := abs_pow _ _
      _ ≤ |centered ω| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) absoluteBound exponentLower
      _ = centered ω ^ 2 := sq_abs _
  calc
    |∫ ω, centered ω ^ exponent ∂μ| ≤ ∫ ω, |centered ω ^ exponent| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, centered ω ^ 2 ∂μ := by
      apply integral_mono
      · exact (h.centeredTailIndicator_pow_integrable cutoff index exponent).abs
      · exact h.centeredTailIndicator_pow_integrable cutoff index 2
      · exact pointwise
    _ = probability - probability ^ 2 := by
      simpa [centered, probability] using h.integral_centeredTailIndicator_sq cutoff index
    _ ≤ probability := by nlinarith [sq_nonneg probability]

theorem integral_product_fin_four_eq_product_power_integrals
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ)
    (hZ : ∀ index, Measurable (Z index)) (hIndep : iIndepFun Z μ)
    (indices : Fin 4 → ι) :
    (∫ ω, ∏ position : Fin 4, Z (indices position) ω ∂μ) =
      ∏ index : ι, ∫ ω, Z index ω ^
        Fintype.card {position : Fin 4 // indices position = index} ∂μ := by
  have grouped (ω : Ω) :
      (∏ position : Fin 4, Z (indices position) ω) =
        ∏ index : ι, Z index ω ^
          Fintype.card {position : Fin 4 // indices position = index} := by
    rw [← Fintype.prod_fiberwise indices (fun position => Z (indices position) ω)]
    apply Fintype.prod_congr
    intro index
    simp_rw [show ∀ position : {position : Fin 4 // indices position = index},
      indices position = index from fun position => position.property]
    simp
  rw [integral_congr_ae (ae_of_all _ grouped)]
  let exponent : ι → ℕ := fun index =>
    Fintype.card {position : Fin 4 // indices position = index}
  have poweredIndependent : iIndepFun (fun index ω => Z index ω ^ exponent index) μ := by
    have transformed := hIndep.comp (fun index x => x ^ exponent index)
      (fun index => measurable_id.pow_const (exponent index))
    simpa [Function.comp_def] using transformed
  exact poweredIndependent.integral_fun_prod_eq_prod_integral
    (fun index => ((hZ index).pow_const (exponent index)).aestronglyMeasurable)

theorem fiber_card_eq_one_of_unique {ι : Type*} [DecidableEq ι]
    (indices : Fin 4 → ι) (position : Fin 4)
    (unique : ∀ other, indices other = indices position → other = position) :
    Fintype.card {other : Fin 4 // indices other = indices position} = 1 := by
  let equivalence : {other : Fin 4 // indices other = indices position} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨position, rfl⟩
      left_inv := by
        intro other
        apply Subtype.ext
        exact (unique other.val other.property).symm
      right_inv := by intro _; rfl }
  simpa using Fintype.card_congr equivalence

theorem four_values_pairing_or_unique {ι : Type*} [DecidableEq ι]
    (a b c d : ι) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
      (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨ (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨
      (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨ (d ≠ a ∧ d ≠ b ∧ d ≠ c) := by
  grind

theorem WignerEntryFamily.integral_centeredTailIndicator_product_zero_of_unique
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (toIndex : ι → UpperIndex)
    (toIndexInjective : Function.Injective toIndex) (cutoff : ℝ)
    (indices : Fin 4 → ι) (position : Fin 4)
    (unique : ∀ other, indices other = indices position → other = position) :
    ∫ ω, ∏ t : Fin 4, centeredTailIndicator μ cutoff X (toIndex (indices t)) ω ∂μ = 0 := by
  let Z : ι → Ω → ℝ := fun index => centeredTailIndicator μ cutoff X (toIndex index)
  have independent : iIndepFun Z μ :=
    h.centeredTailIndicator_independent cutoff |>.precomp toIndexInjective
  rw [integral_product_fin_four_eq_product_power_integrals Z
    (fun index => h.centeredTailIndicator_measurable cutoff (toIndex index)) independent indices]
  apply Finset.prod_eq_zero (Finset.mem_univ (indices position))
  rw [fiber_card_eq_one_of_unique indices position unique]
  simpa [Z] using h.integral_centeredTailIndicator cutoff (toIndex (indices position))

theorem WignerEntryFamily.abs_integral_centeredTailIndicator_sq_mul_sq_le_common
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) {index index' : UpperIndex} (distinct : index ≠ index') :
    |∫ ω, centeredTailIndicator μ cutoff X index ω ^ 2 *
      centeredTailIndicator μ cutoff X index' ω ^ 2 ∂μ| ≤
        commonTailProbability μ cutoff X ^ 2 := by
  let first := centeredTailIndicator μ cutoff X index
  let second := centeredTailIndicator μ cutoff X index'
  have squaredIndependent : IndepFun (fun ω => first ω ^ 2) (fun ω => second ω ^ 2) μ := by
    have independence := (h.centeredTailIndicator_independent cutoff).indepFun distinct
    have transformed := independence.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    simpa [first, second, Function.comp_def] using transformed
  have factorization : (∫ ω, first ω ^ 2 * second ω ^ 2 ∂μ) =
      (∫ ω, first ω ^ 2 ∂μ) * ∫ ω, second ω ^ 2 ∂μ := by
    simpa [Pi.mul_apply] using squaredIndependent.integral_mul_eq_mul_integral
      ((h.centeredTailIndicator_measurable cutoff index).pow_const 2).aestronglyMeasurable
      ((h.centeredTailIndicator_measurable cutoff index').pow_const 2).aestronglyMeasurable
  let probability := commonTailProbability μ cutoff X
  have probabilityNonneg : 0 ≤ probability := measureReal_nonneg
  have probabilityLeOne : probability ≤ 1 := measureReal_le_one
  have firstMoment : (∫ ω, first ω ^ 2 ∂μ) = probability - probability ^ 2 := by
    rw [show (∫ ω, first ω ^ 2 ∂μ) =
      tailProbability μ cutoff X index - tailProbability μ cutoff X index ^ 2 by
        simpa [first] using h.integral_centeredTailIndicator_sq cutoff index]
    rw [h.tailProbability_eq_common]
  have secondMoment : (∫ ω, second ω ^ 2 ∂μ) = probability - probability ^ 2 := by
    rw [show (∫ ω, second ω ^ 2 ∂μ) =
      tailProbability μ cutoff X index' - tailProbability μ cutoff X index' ^ 2 by
        simpa [second] using h.integral_centeredTailIndicator_sq cutoff index']
    rw [h.tailProbability_eq_common]
  have varianceNonneg : 0 ≤ probability - probability ^ 2 := by
    nlinarith
  have varianceLe : probability - probability ^ 2 ≤ probability := by
    nlinarith [sq_nonneg probability]
  rw [factorization, firstMoment, secondMoment, abs_of_nonneg (mul_nonneg varianceNonneg varianceNonneg)]
  simpa [probability, pow_two] using
    (mul_le_mul varianceLe varianceLe varianceNonneg probabilityNonneg)

theorem WignerEntryFamily.abs_integral_centeredTailIndicator_four_le_pattern
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (toIndex : ι → UpperIndex)
    (toIndexInjective : Function.Injective toIndex) (cutoff : ℝ)
    (a b c d : ι) :
    |∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω *
      centeredTailIndicator μ cutoff X (toIndex b) ω *
      centeredTailIndicator μ cutoff X (toIndex c) ω *
      centeredTailIndicator μ cutoff X (toIndex d) ω ∂μ| ≤
      if a = b ∧ a = c ∧ a = d then commonTailProbability μ cutoff X
      else if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
      then commonTailProbability μ cutoff X ^ 2 else 0 := by
  let Z : ι → Ω → ℝ := fun index => centeredTailIndicator μ cutoff X (toIndex index)
  let probability := commonTailProbability μ cutoff X
  by_cases allEqual : a = b ∧ a = c ∧ a = d
  · rcases allEqual with ⟨rfl, rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    have fourthMoment := h.abs_integral_centeredTailIndicator_pow_le_probability
      cutoff (toIndex a) (by norm_num : 2 ≤ 4)
    have integralEquality : (∫ ω, Z a ω * Z a ω * Z a ω * Z a ω ∂μ) =
        ∫ ω, Z a ω ^ 4 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      ring
    calc
      |∫ ω, Z a ω * Z a ω * Z a ω * Z a ω ∂μ| =
          |∫ ω, Z a ω ^ 4 ∂μ| := congrArg abs integralEquality
      _ ≤ tailProbability μ cutoff X (toIndex a) := by simpa [Z] using fourthMoment
      _ = probability := h.tailProbability_eq_common cutoff (toIndex a)
  · rw [if_neg allEqual]
    by_cases paired : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · rw [if_pos paired]
      rcases paired with firstPair | secondPair | thirdPair
      · rcases firstPair with ⟨rfl, rfl⟩
        have distinct : a ≠ c := by
          intro equal
          apply allEqual
          exact ⟨rfl, equal, equal⟩
        have pairBound := h.abs_integral_centeredTailIndicator_sq_mul_sq_le_common
          cutoff (index := toIndex a) (index' := toIndex c)
          (fun equal => distinct (toIndexInjective equal))
        have integralEquality : (∫ ω, Z a ω * Z a ω * Z c ω * Z c ω ∂μ) =
            ∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω ^ 2 *
              centeredTailIndicator μ cutoff X (toIndex c) ω ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with ω
          simp only [Z]
          ring
        calc
          |∫ ω, Z a ω * Z a ω * Z c ω * Z c ω ∂μ| =
              |∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω ^ 2 *
                centeredTailIndicator μ cutoff X (toIndex c) ω ^ 2 ∂μ| :=
            congrArg abs integralEquality
          _ ≤ probability ^ 2 := by simpa [probability] using pairBound
      · rcases secondPair with ⟨rfl, rfl⟩
        have distinct : a ≠ b := by
          intro equal
          apply allEqual
          exact ⟨equal, rfl, equal⟩
        have pairBound := h.abs_integral_centeredTailIndicator_sq_mul_sq_le_common
          cutoff (index := toIndex a) (index' := toIndex b)
          (fun equal => distinct (toIndexInjective equal))
        have integralEquality : (∫ ω, Z a ω * Z b ω * Z a ω * Z b ω ∂μ) =
            ∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω ^ 2 *
              centeredTailIndicator μ cutoff X (toIndex b) ω ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with ω
          simp only [Z]
          ring
        calc
          |∫ ω, Z a ω * Z b ω * Z a ω * Z b ω ∂μ| =
              |∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω ^ 2 *
                centeredTailIndicator μ cutoff X (toIndex b) ω ^ 2 ∂μ| :=
            congrArg abs integralEquality
          _ ≤ probability ^ 2 := by simpa [probability] using pairBound
      · rcases thirdPair with ⟨rfl, rfl⟩
        have distinct : a ≠ b := by
          intro equal
          apply allEqual
          exact ⟨equal, equal, rfl⟩
        have pairBound := h.abs_integral_centeredTailIndicator_sq_mul_sq_le_common
          cutoff (index := toIndex a) (index' := toIndex b)
          (fun equal => distinct (toIndexInjective equal))
        have integralEquality : (∫ ω, Z a ω * Z b ω * Z b ω * Z a ω ∂μ) =
            ∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω ^ 2 *
              centeredTailIndicator μ cutoff X (toIndex b) ω ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with ω
          simp only [Z]
          ring
        calc
          |∫ ω, Z a ω * Z b ω * Z b ω * Z a ω ∂μ| =
              |∫ ω, centeredTailIndicator μ cutoff X (toIndex a) ω ^ 2 *
                centeredTailIndicator μ cutoff X (toIndex b) ω ^ 2 ∂μ| :=
            congrArg abs integralEquality
          _ ≤ probability ^ 2 := by simpa [probability] using pairBound
    · rw [if_neg paired]
      have alternatives := four_values_pairing_or_unique a b c d
      rcases alternatives with firstPair | secondPair | thirdPair |
        aUnique | bUnique | cUnique | dUnique
      · exact False.elim (paired (Or.inl firstPair))
      · exact False.elim (paired (Or.inr (Or.inl secondPair)))
      · exact False.elim (paired (Or.inr (Or.inr thirdPair)))
      · have unique : ∀ other, ![a, b, c, d] other = ![a, b, c, d] 0 → other = 0 := by
          intro other equal
          fin_cases other <;> simp_all
        have integralZero := h.integral_centeredTailIndicator_product_zero_of_unique
          toIndex toIndexInjective cutoff ![a, b, c, d] 0 unique
        have productZero : (∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ) = 0 := by
          rw [← integralZero]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [Z, Fin.prod_univ_succ]
          ring
        change |∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ| ≤ 0
        rw [productZero]
        simp

      · have unique : ∀ other, ![a, b, c, d] other = ![a, b, c, d] 1 → other = 1 := by
          intro other equal
          fin_cases other <;> simp_all
        have integralZero := h.integral_centeredTailIndicator_product_zero_of_unique
          toIndex toIndexInjective cutoff ![a, b, c, d] 1 unique
        have productZero : (∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ) = 0 := by
          rw [← integralZero]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [Z, Fin.prod_univ_succ]
          ring
        change |∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ| ≤ 0
        rw [productZero]
        simp
      · have unique : ∀ other, ![a, b, c, d] other = ![a, b, c, d] 2 → other = 2 := by
          intro other equal
          fin_cases other <;> simp_all
        have integralZero := h.integral_centeredTailIndicator_product_zero_of_unique
          toIndex toIndexInjective cutoff ![a, b, c, d] 2 unique
        have productZero : (∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ) = 0 := by
          rw [← integralZero]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [Z, Fin.prod_univ_succ]
          ring
        change |∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ| ≤ 0
        rw [productZero]
        simp
      · have unique : ∀ other, ![a, b, c, d] other = ![a, b, c, d] 3 → other = 3 := by
          intro other equal
          fin_cases other <;> simp_all
        have integralZero := h.integral_centeredTailIndicator_product_zero_of_unique
          toIndex toIndexInjective cutoff ![a, b, c, d] 3 unique
        have productZero : (∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ) = 0 := by
          rw [← integralZero]
          apply integral_congr_ae
          filter_upwards [] with ω
          simp [Z, Fin.prod_univ_succ]
          ring
        change |∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ| ≤ 0
        rw [productZero]
        simp

theorem sum_four_if_all_equal {ι : Type*} [Fintype ι] [DecidableEq ι] (value : ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = d ∧ a = c ∧ a = b then value else 0) = Fintype.card ι * value := by
  calc
    _ = ∑ _a : ι, value := by
      apply Fintype.sum_congr _ _
      intro a
      rw [Fintype.sum_eq_single a]
      · rw [Fintype.sum_eq_single a]
        · rw [Fintype.sum_eq_single a]
          · simp
          · intro d hda
            simp [Ne.symm hda]
        · intro c hca
          simp [Ne.symm hca]
      · intro b hba
        simp [Ne.symm hba]
    _ = Fintype.card ι * value := by simp

theorem sum_four_if_pair_ad_cb {ι : Type*} [Fintype ι] [DecidableEq ι] (value : ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = d ∧ c = b then value else 0) = Fintype.card ι ^ 2 * value := by
  calc
    _ = ∑ _a : ι, ∑ _b : ι, value := by
      apply Fintype.sum_congr _ _
      intro a
      apply Fintype.sum_congr _ _
      intro b
      rw [Fintype.sum_eq_single b]
      · rw [Fintype.sum_eq_single a]
        · simp
        · intro d hda
          simp [Ne.symm hda]
      · intro c hcb
        simp [hcb]
    _ = Fintype.card ι ^ 2 * value := by simp; ring

theorem sum_four_if_pair_ac_db {ι : Type*} [Fintype ι] [DecidableEq ι] (value : ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = c ∧ d = b then value else 0) = Fintype.card ι ^ 2 * value := by
  calc
    _ = ∑ _a : ι, ∑ _b : ι, value := by
      apply Fintype.sum_congr _ _
      intro a
      apply Fintype.sum_congr _ _
      intro b
      rw [Fintype.sum_eq_single a]
      · rw [Fintype.sum_eq_single b]
        · simp
        · intro d hdb
          simp [hdb]
      · intro c hca
        simp [Ne.symm hca]
    _ = Fintype.card ι ^ 2 * value := by simp; ring

theorem sum_four_if_pair_ab_dc {ι : Type*} [Fintype ι] [DecidableEq ι] (value : ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = b ∧ d = c then value else 0) = Fintype.card ι ^ 2 * value := by
  calc
    _ = ∑ _a : ι, ∑ _c : ι, value := by
      apply Fintype.sum_congr _ _
      intro a
      rw [Fintype.sum_eq_single a]
      · apply Fintype.sum_congr _ _
        intro c
        rw [Fintype.sum_eq_single c]
        · simp
        · intro d hdc
          simp [hdc]
      · intro b hba
        simp [Ne.symm hba]
    _ = Fintype.card ι ^ 2 * value := by simp; ring

noncomputable def centeredBadEntrySum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ index : SizeUpperIndex n,
    centeredTailIndicator μ cutoff X index.toUpperIndex ω

noncomputable def badEntryCount {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.univ : Finset (SizeUpperIndex n)).filter fun index =>
    cutoff < |upperEntry X index.toUpperIndex ω|).card

noncomputable def badRowFinset {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Finset (Fin n) :=
  ((Finset.univ : Finset (SizeUpperIndex n)).filter fun index =>
    cutoff < |upperEntry X index.toUpperIndex ω|).biUnion fun index =>
      {index.val.1, index.val.2}

noncomputable def badRowCount {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  (badRowFinset cutoff X n ω).card

theorem badRowCount_le_two_mul_badEntryCount {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    badRowCount cutoff X n ω ≤ 2 * badEntryCount cutoff X n ω := by
  rw [badRowCount, badRowFinset, badEntryCount, mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro index _
  simpa [add_comm] using
    (Finset.card_insert_le index.val.1 ({index.val.2} : Finset (Fin n)))

def symmetricSizeUpperIndex {n : ℕ} (i j : Fin n) : SizeUpperIndex n :=
  ⟨(min i j, max i j), min_le_max⟩

theorem symmetricSizeUpperIndex_toUpperIndex {n : ℕ} (i j : Fin n) :
    (symmetricSizeUpperIndex i j).toUpperIndex = symmetricUpperIndex i j := by
  apply Subtype.ext
  simp [symmetricSizeUpperIndex, SizeUpperIndex.toUpperIndex, symmetricUpperIndex]

theorem mem_badRowFinset_of_bad {Ω : Type*} {cutoff : ℝ}
    {X : ℕ → ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {i j : Fin n}
    (bad : cutoff < |upperEntry X (symmetricUpperIndex i j) ω|) :
    i ∈ badRowFinset cutoff X n ω := by
  rw [badRowFinset, Finset.mem_biUnion]
  refine ⟨symmetricSizeUpperIndex i j, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [symmetricSizeUpperIndex_toUpperIndex]
    exact bad
  · rcases le_total i j with order | order
    · simp [symmetricSizeUpperIndex, min_eq_left order, max_eq_right order]
    · simp [symmetricSizeUpperIndex, min_eq_right order, max_eq_left order]

theorem not_bad_of_not_mem_badRowFinset {Ω : Type*} {cutoff : ℝ}
    {X : ℕ → ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {i j : Fin n}
    (rowGood : i ∉ badRowFinset cutoff X n ω) :
    ¬cutoff < |upperEntry X (symmetricUpperIndex i j) ω| :=
  fun bad => rowGood (mem_badRowFinset_of_bad bad)

theorem matrix_rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  calc
    Module.finrank ℂ ↥(A.mulVecLin + B.mulVecLin).range ≤
        Module.finrank ℂ ↥(A.mulVecLin.range ⊔ B.mulVecLin.range) :=
      Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ Module.finrank ℂ ↥A.mulVecLin.range +
        Module.finrank ℂ ↥B.mulVecLin.range :=
      Submodule.finrank_add_le_finrank_add_finrank _ _

noncomputable def rowProjection {n : ℕ} (rows : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if i ∈ rows then 1 else 0

noncomputable def rowComplementProjection {n : ℕ} (rows : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if i ∈ rows then 0 else 1

theorem rank_rowProjection {n : ℕ} (rows : Finset (Fin n)) :
    (rowProjection rows).rank = rows.card := by
  rw [rowProjection, Matrix.rank_diagonal]
  let equivalence : {i // (if i ∈ rows then (1 : ℂ) else 0) ≠ 0} ≃ ↥rows :=
    Equiv.subtypeEquivRight (fun i => by
      by_cases mem : i ∈ rows <;> simp [mem])
  rw [Fintype.card_congr equivalence, Fintype.card_coe]

theorem matrix_rank_le_two_mul_card_of_support {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (rows : Finset (Fin n))
    (support : ∀ i j, i ∉ rows → j ∉ rows → A i j = 0) :
    A.rank ≤ 2 * rows.card := by
  let first := rowProjection rows * A
  let second := rowComplementProjection rows * A * rowProjection rows
  have decomposition : A = first + second := by
    ext i j
    by_cases rowMem : i ∈ rows
    · simp [first, second, rowProjection, rowComplementProjection,
        Matrix.diagonal_mul, Matrix.mul_diagonal, rowMem]
    · by_cases columnMem : j ∈ rows
      · simp [first, second, rowProjection, rowComplementProjection,
          Matrix.diagonal_mul, Matrix.mul_diagonal, rowMem, columnMem]
      · simp [first, second, rowProjection, rowComplementProjection,
          Matrix.diagonal_mul, Matrix.mul_diagonal, rowMem, columnMem,
          support i j rowMem columnMem]
  have firstRank : first.rank ≤ rows.card := by
    exact (Matrix.rank_mul_le_left (rowProjection rows) A).trans_eq
      (rank_rowProjection rows)
  have secondRank : second.rank ≤ rows.card := by
    exact (Matrix.rank_mul_le_right
      (rowComplementProjection rows * A) (rowProjection rows)).trans_eq
        (rank_rowProjection rows)
  rw [decomposition]
  exact (matrix_rank_add_le first second).trans (by omega)

theorem card_sizeUpperIndex_le_sq (n : ℕ) : Fintype.card (SizeUpperIndex n) ≤ n ^ 2 := by
  simpa [SizeUpperIndex, Fintype.card_prod, pow_two] using
    (Fintype.card_subtype_le (fun pair : Fin n × Fin n => pair.1 ≤ pair.2))

theorem sum_tailIndicator_eq_badEntryCount {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∑ index : SizeUpperIndex n, tailIndicator cutoff X index.toUpperIndex ω) =
      badEntryCount cutoff X n ω := by
  rw [badEntryCount]
  simp only [tailIndicator, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem WignerEntryFamily.centeredBadEntrySum_eq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (n : ℕ) (ω : Ω) :
    centeredBadEntrySum μ cutoff X n ω = badEntryCount cutoff X n ω -
      Fintype.card (SizeUpperIndex n) * commonTailProbability μ cutoff X := by
  rw [centeredBadEntrySum]
  simp_rw [centeredTailIndicator, h.tailProbability_eq_common]
  rw [Finset.sum_sub_distrib, sum_tailIndicator_eq_badEntryCount]
  simp

theorem WignerEntryFamily.centeredBadEntrySum_measurable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (n : ℕ) :
    Measurable (centeredBadEntrySum μ cutoff X n) := by
  unfold centeredBadEntrySum
  exact Finset.measurable_sum Finset.univ fun index _ =>
    h.centeredTailIndicator_measurable cutoff index.toUpperIndex

theorem WignerEntryFamily.centeredBadEntrySum_four_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) (cutoff : ℝ) (n : ℕ) :
    Integrable (fun ω => centeredBadEntrySum μ cutoff X n ω ^ 4) μ := by
  apply Integrable.of_mem_Icc (a := (0 : ℝ))
    (b := (Fintype.card (SizeUpperIndex n) : ℝ) ^ 4)
  · exact (h.centeredBadEntrySum_measurable cutoff n).pow_const 4 |>.aemeasurable
  · filter_upwards [] with ω
    have sumBound : |centeredBadEntrySum μ cutoff X n ω| ≤
        Fintype.card (SizeUpperIndex n) := by
      calc
        |centeredBadEntrySum μ cutoff X n ω| ≤
            ∑ index : SizeUpperIndex n,
              |centeredTailIndicator μ cutoff X index.toUpperIndex ω| := by
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _index : SizeUpperIndex n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro index _
          exact abs_centeredTailIndicator_le_one (μ := μ) cutoff X index.toUpperIndex ω
        _ = Fintype.card (SizeUpperIndex n) := by simp
    constructor
    · positivity
    · calc
        centeredBadEntrySum μ cutoff X n ω ^ 4 =
            |centeredBadEntrySum μ cutoff X n ω| ^ 4 := by
          rw [show centeredBadEntrySum μ cutoff X n ω ^ 4 =
              (centeredBadEntrySum μ cutoff X n ω ^ 2) ^ 2 by ring,
            show |centeredBadEntrySum μ cutoff X n ω| ^ 4 =
              (|centeredBadEntrySum μ cutoff X n ω| ^ 2) ^ 2 by ring,
            sq_abs]
        _ ≤ (Fintype.card (SizeUpperIndex n) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) sumBound 4

theorem WignerEntryFamily.centeredTailIndicator_four_product_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (toIndex : ι → UpperIndex) (cutoff : ℝ)
    (a b c d : ι) : Integrable (fun ω =>
      centeredTailIndicator μ cutoff X (toIndex a) ω *
      centeredTailIndicator μ cutoff X (toIndex b) ω *
      centeredTailIndicator μ cutoff X (toIndex c) ω *
      centeredTailIndicator μ cutoff X (toIndex d) ω) μ := by
  apply Integrable.of_mem_Icc (a := (-1 : ℝ)) (b := 1)
  · exact ((((h.centeredTailIndicator_measurable cutoff (toIndex a)).mul
      (h.centeredTailIndicator_measurable cutoff (toIndex b))).mul
      (h.centeredTailIndicator_measurable cutoff (toIndex c))).mul
      (h.centeredTailIndicator_measurable cutoff (toIndex d))).aemeasurable
  · filter_upwards [] with ω
    have aBound := abs_centeredTailIndicator_le_one (μ := μ) cutoff X (toIndex a) ω
    have bBound := abs_centeredTailIndicator_le_one (μ := μ) cutoff X (toIndex b) ω
    have cBound := abs_centeredTailIndicator_le_one (μ := μ) cutoff X (toIndex c) ω
    have dBound := abs_centeredTailIndicator_le_one (μ := μ) cutoff X (toIndex d) ω
    have abBound : |centeredTailIndicator μ cutoff X (toIndex a) ω| *
        |centeredTailIndicator μ cutoff X (toIndex b) ω| ≤ 1 :=
      mul_le_one₀ aBound (abs_nonneg _) bBound
    have abcBound : (|centeredTailIndicator μ cutoff X (toIndex a) ω| *
        |centeredTailIndicator μ cutoff X (toIndex b) ω|) *
        |centeredTailIndicator μ cutoff X (toIndex c) ω| ≤ 1 :=
      mul_le_one₀ abBound (abs_nonneg _) cBound
    have productBound : |centeredTailIndicator μ cutoff X (toIndex a) ω| *
        |centeredTailIndicator μ cutoff X (toIndex b) ω| *
        |centeredTailIndicator μ cutoff X (toIndex c) ω| *
        |centeredTailIndicator μ cutoff X (toIndex d) ω| ≤ 1 :=
      mul_le_one₀ abcBound (abs_nonneg _) dBound
    rw [← abs_mul, ← abs_mul, ← abs_mul] at productBound
    exact abs_le.mp productBound

theorem WignerEntryFamily.integral_centeredBadEntrySum_four_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) (cutoff : ℝ) (n : ℕ) :
    (∫ ω, centeredBadEntrySum μ cutoff X n ω ^ 4 ∂μ) ≤
      Fintype.card (SizeUpperIndex n) * commonTailProbability μ cutoff X +
        3 * Fintype.card (SizeUpperIndex n) ^ 2 * commonTailProbability μ cutoff X ^ 2 := by
  let Z : SizeUpperIndex n → Ω → ℝ := fun index =>
    centeredTailIndicator μ cutoff X index.toUpperIndex
  let term : SizeUpperIndex n → SizeUpperIndex n → SizeUpperIndex n →
      SizeUpperIndex n → Ω → ℝ := fun a b c d ω => Z a ω * Z d ω * Z c ω * Z b ω
  let probability := commonTailProbability μ cutoff X
  have probabilityNonneg : 0 ≤ probability := measureReal_nonneg
  have expansion : (fun ω => centeredBadEntrySum μ cutoff X n ω ^ 4) =
      fun ω => ∑ a, ∑ b, ∑ c, ∑ d, term a b c d ω := by
    funext ω
    change (∑ index, Z index ω) ^ 4 = ∑ a, ∑ b, ∑ c, ∑ d, term a b c d ω
    simp only [term]
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Fintype.sum_congr _ _
    intro a
    apply Fintype.sum_congr _ _
    intro b
    rw [Finset.sum_mul]
    apply Fintype.sum_congr _ _
    intro c
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have termIntegrable : ∀ a b c d, Integrable (term a b c d) μ := fun a b c d => by
    simpa [term, Z] using h.centeredTailIndicator_four_product_integrable
      SizeUpperIndex.toUpperIndex cutoff a d c b
  have sumDIntegrable : ∀ a b c,
      Integrable (fun ω => ∑ d, term a b c d ω) μ := fun a b c =>
    integrable_finsetSum Finset.univ fun d _ => termIntegrable a b c d
  have sumCIntegrable : ∀ a b,
      Integrable (fun ω => ∑ c, ∑ d, term a b c d ω) μ := fun a b =>
    integrable_finsetSum Finset.univ fun c _ => sumDIntegrable a b c
  have sumBIntegrable : ∀ a,
      Integrable (fun ω => ∑ b, ∑ c, ∑ d, term a b c d ω) μ := fun a =>
    integrable_finsetSum Finset.univ fun b _ => sumCIntegrable a b
  have integralD (a b c) : (∫ ω, ∑ d, term a b c d ω ∂μ) =
      ∑ d, ∫ ω, term a b c d ω ∂μ :=
    integral_finsetSum Finset.univ fun d _ => termIntegrable a b c d
  have integralC (a b) : (∫ ω, ∑ c, ∑ d, term a b c d ω ∂μ) =
      ∑ c, ∑ d, ∫ ω, term a b c d ω ∂μ := by
    rw [integral_finsetSum Finset.univ (fun c _ => sumDIntegrable a b c)]
    apply Fintype.sum_congr _ _
    exact integralD a b
  have integralB (a) : (∫ ω, ∑ b, ∑ c, ∑ d, term a b c d ω ∂μ) =
      ∑ b, ∑ c, ∑ d, ∫ ω, term a b c d ω ∂μ := by
    rw [integral_finsetSum Finset.univ (fun b _ => sumCIntegrable a b)]
    apply Fintype.sum_congr _ _
    exact integralC a
  have integralExpansion : (∫ ω, centeredBadEntrySum μ cutoff X n ω ^ 4 ∂μ) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∫ ω, term a b c d ω ∂μ := by
    rw [expansion, integral_finsetSum Finset.univ (fun a _ => sumBIntegrable a)]
    apply Fintype.sum_congr _ _
    exact integralB
  rw [integralExpansion]
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∫ ω, term a b c d ω ∂μ) ≤
        ∑ a, ∑ b, ∑ c, ∑ d, |∫ ω, term a b c d ω ∂μ| := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro d _
      exact le_abs_self _
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, (
        (if a = d ∧ a = c ∧ a = b then probability else 0) +
        (if a = d ∧ c = b then probability ^ 2 else 0) +
        (if a = c ∧ d = b then probability ^ 2 else 0) +
        (if a = b ∧ d = c then probability ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro d _
      have patternBound := h.abs_integral_centeredTailIndicator_four_le_pattern
        SizeUpperIndex.toUpperIndex SizeUpperIndex.toUpperIndex_injective cutoff a d c b
      have majorant :
          (if a = d ∧ a = c ∧ a = b then probability
            else if (a = d ∧ c = b) ∨ (a = c ∧ d = b) ∨ (a = b ∧ d = c)
            then probability ^ 2 else 0) ≤
          (if a = d ∧ a = c ∧ a = b then probability else 0) +
          (if a = d ∧ c = b then probability ^ 2 else 0) +
          (if a = c ∧ d = b then probability ^ 2 else 0) +
          (if a = b ∧ d = c then probability ^ 2 else 0) := by
        have firstTermNonneg : 0 ≤
            (if a = d ∧ c = b then probability ^ 2 else 0) := by
          split_ifs <;> positivity
        have secondTermNonneg : 0 ≤
            (if a = c ∧ d = b then probability ^ 2 else 0) := by
          split_ifs <;> positivity
        have thirdTermNonneg : 0 ≤
            (if a = b ∧ d = c then probability ^ 2 else 0) := by
          split_ifs <;> positivity
        by_cases allEqual : a = d ∧ a = c ∧ a = b
        · rw [if_pos allEqual, if_pos allEqual]
          linarith
        · by_cases firstPair : a = d ∧ c = b
          · rw [if_neg allEqual, if_pos (Or.inl firstPair), if_neg allEqual,
              if_pos firstPair]
            linarith
          · by_cases secondPair : a = c ∧ d = b
            · rw [if_neg allEqual, if_pos (Or.inr (Or.inl secondPair)), if_neg allEqual,
                if_neg firstPair, if_pos secondPair]
              linarith
            · by_cases thirdPair : a = b ∧ d = c
              · rw [if_neg allEqual, if_pos (Or.inr (Or.inr thirdPair)), if_neg allEqual,
                  if_neg firstPair, if_neg secondPair, if_pos thirdPair]
                linarith
              · simp [allEqual, firstPair, secondPair, thirdPair]
      exact patternBound.trans majorant
    _ = Fintype.card (SizeUpperIndex n) * probability +
        3 * Fintype.card (SizeUpperIndex n) ^ 2 * probability ^ 2 := by
      simp only [Finset.sum_add_distrib]
      rw [sum_four_if_all_equal, sum_four_if_pair_ad_cb,
        sum_four_if_pair_ac_db, sum_four_if_pair_ab_dc]
      ring
    _ = Fintype.card (SizeUpperIndex n) * commonTailProbability μ cutoff X +
        3 * Fintype.card (SizeUpperIndex n) ^ 2 * commonTailProbability μ cutoff X ^ 2 := rfl

def centeredBadDeviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (epsilon : ℝ) : Set Ω :=
  {ω | epsilon * n ≤ |centeredBadEntrySum μ cutoff X n ω|}

theorem WignerEntryFamily.measureReal_centeredBadDeviation_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) (cutoff : ℝ)
    {n : ℕ} (nPos : 0 < n) {epsilon : ℝ} (epsilonPos : 0 < epsilon) :
    μ.real (centeredBadDeviation μ cutoff X n epsilon) ≤
      (Fintype.card (SizeUpperIndex n) * commonTailProbability μ cutoff X +
        3 * Fintype.card (SizeUpperIndex n) ^ 2 * commonTailProbability μ cutoff X ^ 2) /
      (epsilon * n) ^ 4 := by
  let sum := centeredBadEntrySum μ cutoff X n
  let threshold := (epsilon * n) ^ 4
  have thresholdPos : 0 < threshold := pow_pos (mul_pos epsilonPos (Nat.cast_pos.mpr nPos)) 4
  have badSubset : centeredBadDeviation μ cutoff X n epsilon ⊆
      {ω | threshold ≤ sum ω ^ 4} := by
    intro ω bad
    have bad' : epsilon * (n : ℝ) ≤ |sum ω| := bad
    have lowerNonneg : 0 ≤ epsilon * (n : ℝ) :=
      (mul_pos epsilonPos (Nat.cast_pos.mpr nPos)).le
    have powered := pow_le_pow_left₀ lowerNonneg bad' 4
    change threshold ≤ sum ω ^ 4
    rw [show sum ω ^ 4 = |sum ω| ^ 4 by
      rw [show sum ω ^ 4 = (sum ω ^ 2) ^ 2 by ring,
        show |sum ω| ^ 4 = (|sum ω| ^ 2) ^ 2 by ring, sq_abs]]
    exact powered
  have measureOrder : μ.real (centeredBadDeviation μ cutoff X n epsilon) ≤
      μ.real {ω | threshold ≤ sum ω ^ 4} := measureReal_mono badSubset
  have markovBound : threshold * μ.real {ω | threshold ≤ sum ω ^ 4} ≤
      ∫ ω, sum ω ^ 4 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity)
      (h.centeredBadEntrySum_four_integrable cutoff n) threshold
  apply (le_div_iff₀ thresholdPos).2
  calc
    μ.real (centeredBadDeviation μ cutoff X n epsilon) * threshold ≤
        threshold * μ.real {ω | threshold ≤ sum ω ^ 4} := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left measureOrder thresholdPos.le
    _ ≤ ∫ ω, sum ω ^ 4 ∂μ := markovBound
    _ ≤ Fintype.card (SizeUpperIndex n) * commonTailProbability μ cutoff X +
        3 * Fintype.card (SizeUpperIndex n) ^ 2 *
          commonTailProbability μ cutoff X ^ 2 :=
      h.integral_centeredBadEntrySum_four_le cutoff n

theorem tendsto_cutoffBaseline_atTop : Tendsto cutoffBaseline atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem WignerEntryFamily.tendsto_cutoffEpsilon_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) :
    Tendsto (cutoffEpsilon μ X) atTop (𝓝 0) := by
  have inverseConvergence :
      Tendsto (fun n => (cutoffBaseline n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_cutoffBaseline_atTop
  have tailConvergence : Tendsto
      (fun n => commonTailSquareEnergy μ (cutoffBaseline n) X) atTop (𝓝 0) :=
    h.tendsto_commonTailSquareEnergy_real.comp tendsto_cutoffBaseline_atTop
  have rootConvergence := tailConvergence.sqrt.sqrt
  have maximumConvergence := inverseConvergence.max rootConvergence
  change Tendsto (fun n => max (cutoffBaseline n)⁻¹
    (Real.sqrt (Real.sqrt (commonTailSquareEnergy μ (cutoffBaseline n) X))))
      atTop (𝓝 0)
  simpa using maximumConvergence

theorem cutoffEpsilon_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) :
    0 ≤ cutoffEpsilon μ X n := by
  exact le_trans (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_max_left _ _)

theorem adaptiveCutoff_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) :
    0 ≤ adaptiveCutoff μ X n :=
  mul_nonneg (Real.sqrt_nonneg _) (cutoffEpsilon_nonneg μ X n)

theorem adaptiveCutoff_div_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (nPos : 0 < n) :
    adaptiveCutoff μ X n / Real.sqrt n = cutoffEpsilon μ X n := by
  rw [adaptiveCutoff]
  exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr nPos))

theorem WignerEntryFamily.tendsto_adaptiveCutoff_div_sqrt_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) :
    Tendsto (fun n => adaptiveCutoff μ X n / Real.sqrt n) atTop (𝓝 0) := by
  apply Tendsto.congr' _ h.tendsto_cutoffEpsilon_zero
  filter_upwards [eventually_gt_atTop 0] with n nPos
  exact (adaptiveCutoff_div_sqrt μ X nPos).symm

theorem cutoffBaseline_le_adaptiveCutoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (nPos : 0 < n) :
    cutoffBaseline n ≤ adaptiveCutoff μ X n := by
  have sqrtNPos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr nPos)
  have baselinePos : 0 < cutoffBaseline n := by
    exact Real.sqrt_pos.2 sqrtNPos
  have baselineSquare : cutoffBaseline n ^ 2 = Real.sqrt n := by
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  calc
    cutoffBaseline n = Real.sqrt n * (cutoffBaseline n)⁻¹ := by
      rw [← baselineSquare]
      field_simp
    _ ≤ Real.sqrt n * cutoffEpsilon μ X n := by
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
    _ = adaptiveCutoff μ X n := rfl

theorem WignerEntryFamily.tendsto_adaptiveCutoff_atTop {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (_h : WignerEntryFamily μ X) :
    Tendsto (adaptiveCutoff μ X) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_cutoffBaseline_atTop
  filter_upwards [eventually_gt_atTop 0] with n nPos
  exact cutoffBaseline_le_adaptiveCutoff μ X nPos

theorem WignerEntryFamily.adaptiveCutoff_tailProbability_bound {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {n : ℕ} (nPos : 0 < n) :
    (n : ℝ) * commonTailProbability μ (adaptiveCutoff μ X n) X ≤
      Real.sqrt (commonTailSquareEnergy μ (cutoffBaseline n) X) := by
  let entry := upperEntry X referenceUpperIndex
  let cutoff := adaptiveCutoff μ X n
  let probability := commonTailProbability μ cutoff X
  let baselineEnergy := commonTailSquareEnergy μ (cutoffBaseline n) X
  let rootEnergy := Real.sqrt baselineEnergy
  let epsilon := cutoffEpsilon μ X n
  change (n : ℝ) * probability ≤ rootEnergy
  have cutoffNonneg : 0 ≤ cutoff := adaptiveCutoff_nonneg μ X n
  have cutoffPos : 0 < cutoff := by
    have sqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr nPos)
    have baselinePos : 0 < cutoffBaseline n := Real.sqrt_pos.2 sqrtPos
    have epsilonPos : 0 < epsilon := by
      exact lt_of_lt_of_le (inv_pos.mpr baselinePos) (le_max_left _ _)
    exact mul_pos sqrtPos epsilonPos
  have probabilityNonneg : 0 ≤ probability := measureReal_nonneg
  have baselineEnergyNonneg : 0 ≤ baselineEnergy :=
    h.commonTailSquareEnergy_nonneg (cutoffBaseline n)
  have rootEnergyNonneg : 0 ≤ rootEnergy := Real.sqrt_nonneg _
  have epsilonNonneg : 0 ≤ epsilon := cutoffEpsilon_nonneg μ X n
  have energyOrder : commonTailSquareEnergy μ cutoff X ≤ baselineEnergy := by
    apply integral_mono
    · exact integrable_tailSquare_of_integrable_sq (h.measurable referenceUpperIndex)
        (h.squareIntegrable referenceUpperIndex) cutoff
    · exact integrable_tailSquare_of_integrable_sq (h.measurable referenceUpperIndex)
        (h.squareIntegrable referenceUpperIndex) (cutoffBaseline n)
    · intro ω
      exact tailSquare_antitone (cutoffBaseline_le_adaptiveCutoff μ X nPos)
  have markovBound : cutoff ^ 2 * probability ≤
      commonTailSquareEnergy μ cutoff X := by
    have badSubset : {ω | cutoff < |entry ω|} ⊆
        {ω | cutoff ^ 2 ≤ tailSquare cutoff (entry ω)} := by
      intro ω bad
      have entryAbsNonneg : 0 ≤ |entry ω| := abs_nonneg _
      have squareStrict : cutoff ^ 2 < |entry ω| ^ 2 :=
        (sq_lt_sq₀ cutoffNonneg entryAbsNonneg).2 bad
      change cutoff < |entry ω| at bad
      change cutoff ^ 2 ≤ tailSquare cutoff (entry ω)
      rw [tailSquare, if_pos bad]
      simpa only [sq_abs] using squareStrict.le
    have measureOrder : probability ≤
        μ.real {ω | cutoff ^ 2 ≤ tailSquare cutoff (entry ω)} := by
      exact measureReal_mono badSubset
    calc
      cutoff ^ 2 * probability ≤ cutoff ^ 2 *
          μ.real {ω | cutoff ^ 2 ≤ tailSquare cutoff (entry ω)} :=
        mul_le_mul_of_nonneg_left measureOrder (sq_nonneg cutoff)
      _ ≤ ∫ ω, tailSquare cutoff (entry ω) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω => tailSquare_nonneg cutoff (entry ω))
          (integrable_tailSquare_of_integrable_sq (h.measurable referenceUpperIndex)
            (h.squareIntegrable referenceUpperIndex) cutoff) (cutoff ^ 2)
      _ = commonTailSquareEnergy μ cutoff X := rfl
  have cutoffSquare : cutoff ^ 2 = (n : ℝ) * epsilon ^ 2 := by
    dsimp [cutoff, epsilon]
    rw [adaptiveCutoff]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have epsilonSquareLower : rootEnergy ≤ epsilon ^ 2 := by
    have epsilonLower : Real.sqrt rootEnergy ≤ epsilon := by
      exact le_max_right _ _
    have squareOrder := (sq_le_sq₀ (Real.sqrt_nonneg rootEnergy) epsilonNonneg).2 epsilonLower
    rwa [Real.sq_sqrt rootEnergyNonneg] at squareOrder
  have scaledBound : (n : ℝ) * probability * epsilon ^ 2 ≤ baselineEnergy := by
    calc
      (n : ℝ) * probability * epsilon ^ 2 = cutoff ^ 2 * probability := by
        rw [cutoffSquare]
        ring
      _ ≤ commonTailSquareEnergy μ cutoff X := markovBound
      _ ≤ baselineEnergy := energyOrder
  have rootSquare : rootEnergy ^ 2 = baselineEnergy :=
    Real.sq_sqrt baselineEnergyNonneg
  by_cases rootZero : rootEnergy = 0
  · have epsilonPos : 0 < epsilon := by
      have sqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr nPos)
      have baselinePos : 0 < cutoffBaseline n := Real.sqrt_pos.2 sqrtPos
      exact lt_of_lt_of_le (inv_pos.mpr baselinePos) (le_max_left _ _)
    have baselineZero : baselineEnergy = 0 := by
      rw [← rootSquare, rootZero]
      norm_num
    have scaledNonneg : 0 ≤ (n : ℝ) * probability * epsilon ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) probabilityNonneg) (sq_nonneg epsilon)
    have scaledZero : (n : ℝ) * probability * epsilon ^ 2 = 0 :=
      le_antisymm (scaledBound.trans_eq baselineZero) scaledNonneg
    have factorZero : (n : ℝ) * probability = 0 := by
      rcases mul_eq_zero.mp scaledZero with productZero | epsilonSquareZero
      · exact productZero
      · exact False.elim (epsilonPos.ne' (sq_eq_zero_iff.mp epsilonSquareZero))
    rw [factorZero, rootZero]
  · have rootPos : 0 < rootEnergy := lt_of_le_of_ne rootEnergyNonneg (Ne.symm rootZero)
    have multipliedLower : (n : ℝ) * probability * rootEnergy ≤
        (n : ℝ) * probability * epsilon ^ 2 := by
      exact mul_le_mul_of_nonneg_left epsilonSquareLower
        (mul_nonneg (Nat.cast_nonneg n) probabilityNonneg)
    nlinarith

theorem WignerEntryFamily.tendsto_adaptiveCutoff_tailProbability_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * commonTailProbability μ (adaptiveCutoff μ X n) X)
      atTop (𝓝 0) := by
  have baselineTailConvergence : Tendsto
      (fun n : ℕ => commonTailSquareEnergy μ (cutoffBaseline n) X) atTop (𝓝 0) :=
    h.tendsto_commonTailSquareEnergy_real.comp tendsto_cutoffBaseline_atTop
  apply squeeze_zero'
    (f := fun n : ℕ => (n : ℝ) * commonTailProbability μ (adaptiveCutoff μ X n) X)
    (g := fun n : ℕ => Real.sqrt (commonTailSquareEnergy μ (cutoffBaseline n) X))
  · filter_upwards [] with n
    exact mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
  · filter_upwards [eventually_gt_atTop 0] with n nPos
    exact h.adaptiveCutoff_tailProbability_bound nPos
  · simpa using baselineTailConvergence.sqrt

theorem WignerEntryFamily.eventually_measureReal_adaptive_centeredBadDeviation_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {epsilon : ℝ} (epsilonPos : 0 < epsilon) :
    ∀ᶠ n : ℕ in atTop,
      μ.real (centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon) ≤
        (4 * epsilon⁻¹ ^ 4) * ((n : ℝ) ^ 2)⁻¹ := by
  have productSmall := h.tendsto_adaptiveCutoff_tailProbability_zero.eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [productSmall, eventually_gt_atTop 0] with n productLeOne nPos
  let size : ℝ := n
  let count : ℝ := Fintype.card (SizeUpperIndex n)
  let probability := commonTailProbability μ (adaptiveCutoff μ X n) X
  have sizePos : 0 < size := Nat.cast_pos.mpr nPos
  have sizeOne : 1 ≤ size := Nat.one_le_cast.mpr nPos
  have countNonneg : 0 ≤ count := Nat.cast_nonneg _
  have countLeSquare : count ≤ size ^ 2 := by
    change (Fintype.card (SizeUpperIndex n) : ℝ) ≤ (n : ℝ) ^ 2
    exact_mod_cast card_sizeUpperIndex_le_sq n
  have probabilityNonneg : 0 ≤ probability := measureReal_nonneg
  have probabilityLeOne : probability ≤ 1 := measureReal_le_one
  have probabilityLeInv : probability ≤ size⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ sizePos).2
    simpa [size, probability, mul_comm] using productLeOne
  have countProbabilityLe : count * probability ≤ size := by
    calc
      count * probability ≤ size ^ 2 * size⁻¹ :=
        mul_le_mul countLeSquare probabilityLeInv probabilityNonneg (sq_nonneg size)
      _ = size := by field_simp
  have countProbabilityNonneg : 0 ≤ count * probability :=
    mul_nonneg countNonneg probabilityNonneg
  have numeratorBound : count * probability + 3 * count ^ 2 * probability ^ 2 ≤
      4 * size ^ 2 := by
    have squareBound : (count * probability) ^ 2 ≤ size ^ 2 :=
      pow_le_pow_left₀ countProbabilityNonneg countProbabilityLe 2
    calc
      count * probability + 3 * count ^ 2 * probability ^ 2 =
          count * probability + 3 * (count * probability) ^ 2 := by ring
      _ ≤ 4 * size ^ 2 := by nlinarith [sq_nonneg size]
  have rawBound := h.measureReal_centeredBadDeviation_le
    (adaptiveCutoff μ X n) nPos epsilonPos
  calc
    μ.real (centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon) ≤
        (count * probability + 3 * count ^ 2 * probability ^ 2) /
          (epsilon * size) ^ 4 := by simpa [count, probability, size] using rawBound
    _ ≤ (4 * size ^ 2) / (epsilon * size) ^ 4 := by
      exact div_le_div_of_nonneg_right numeratorBound (by positivity)
    _ = (4 * epsilon⁻¹ ^ 4) * (size ^ 2)⁻¹ := by
      field_simp
    _ = (4 * epsilon⁻¹ ^ 4) * ((n : ℝ) ^ 2)⁻¹ := rfl

theorem WignerEntryFamily.summable_measureReal_adaptive_centeredBadDeviation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {epsilon : ℝ} (epsilonPos : 0 < epsilon) :
    Summable (fun n : ℕ =>
      μ.real (centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon)) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Summable.mul_left (4 * epsilon⁻¹ ^ 4)
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)))
  filter_upwards [h.eventually_measureReal_adaptive_centeredBadDeviation_le epsilonPos]
    with n bound
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact bound

theorem WignerEntryFamily.tsum_adaptive_centeredBadDeviation_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {epsilon : ℝ} (epsilonPos : 0 < epsilon) :
    (∑' n : ℕ, μ (centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon)) ≠ ⊤ := by
  let probability : ℕ → ℝ := fun n =>
    μ.real (centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon)
  have probabilityNonneg : ∀ n, 0 ≤ probability n := fun _ => measureReal_nonneg
  have probabilitySummable : Summable probability :=
    h.summable_measureReal_adaptive_centeredBadDeviation epsilonPos
  have measureEq (n : ℕ) :
      μ (centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon) =
        ENNReal.ofReal (probability n) := by
    dsimp only [probability]
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [tsum_congr measureEq]
  rw [← ENNReal.ofReal_tsum_of_nonneg probabilityNonneg probabilitySummable]
  exact ENNReal.ofReal_ne_top

theorem WignerEntryFamily.ae_eventually_not_centeredBadDeviation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {epsilon : ℝ} (epsilonPos : 0 < epsilon) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ω ∉ centeredBadDeviation μ (adaptiveCutoff μ X n) X n epsilon :=
  ae_eventually_notMem (h.tsum_adaptive_centeredBadDeviation_ne_top epsilonPos)

theorem WignerEntryFamily.ae_tendsto_centeredBadEntrySum_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      centeredBadEntrySum μ (adaptiveCutoff μ X n) X n ω / n) atTop (𝓝 0) := by
  have allScales : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ω ∉ centeredBadDeviation μ (adaptiveCutoff μ X n) X n
        (1 / ((m : ℝ) + 1)) := by
    rw [ae_all_iff]
    intro m
    exact h.ae_eventually_not_centeredBadDeviation (by positivity)
  filter_upwards [allScales] with ω hω
  rw [Metric.tendsto_atTop]
  intro epsilon epsilonPos
  obtain ⟨m, scaleLt⟩ := exists_nat_one_div_lt epsilonPos
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp (hω m)
  refine ⟨max threshold 1, fun n hn => ?_⟩
  have thresholdLe : threshold ≤ n := le_trans (le_max_left _ _) hn
  have oneLe : 1 ≤ n := le_trans (le_max_right _ _) hn
  have nPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one oneLe
  have deviationSmall :
      |centeredBadEntrySum μ (adaptiveCutoff μ X n) X n ω| <
        (1 / ((m : ℝ) + 1)) * n := by
    have notDeviation := hthreshold n thresholdLe
    rw [centeredBadDeviation, Set.mem_setOf_eq] at notDeviation
    exact lt_of_not_ge notDeviation
  have absSize : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_div, absSize]
  calc
    |centeredBadEntrySum μ (adaptiveCutoff μ X n) X n ω| / n <
        ((1 / ((m : ℝ) + 1)) * n) / n :=
      (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr nPos)).2 deviationSmall
    _ = 1 / ((m : ℝ) + 1) := by field_simp
    _ < epsilon := scaleLt

theorem WignerEntryFamily.tendsto_expectedBadEntryCount_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    Tendsto (fun n : ℕ =>
      (Fintype.card (SizeUpperIndex n) : ℝ) *
        commonTailProbability μ (adaptiveCutoff μ X n) X / n)
      atTop (𝓝 0) := by
  apply squeeze_zero'
    (g := fun n : ℕ =>
      (n : ℝ) * commonTailProbability μ (adaptiveCutoff μ X n) X)
  · filter_upwards [] with n
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n nPos
    have countLe : (Fintype.card (SizeUpperIndex n) : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast card_sizeUpperIndex_le_sq n
    have probabilityNonneg :
        0 ≤ commonTailProbability μ (adaptiveCutoff μ X n) X := measureReal_nonneg
    calc
      (Fintype.card (SizeUpperIndex n) : ℝ) *
          commonTailProbability μ (adaptiveCutoff μ X n) X / n ≤
          (n : ℝ) ^ 2 * commonTailProbability μ (adaptiveCutoff μ X n) X / n := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right countLe probabilityNonneg) (Nat.cast_nonneg n)
      _ = (n : ℝ) * commonTailProbability μ (adaptiveCutoff μ X n) X := by
        field_simp
  · exact h.tendsto_adaptiveCutoff_tailProbability_zero

theorem WignerEntryFamily.ae_tendsto_badEntryCount_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (badEntryCount (adaptiveCutoff μ X n) X n ω : ℝ) / n) atTop (𝓝 0) := by
  filter_upwards [h.ae_tendsto_centeredBadEntrySum_div] with ω centeredTendsto
  have sumTendsto := centeredTendsto.add h.tendsto_expectedBadEntryCount_div
  have sumEq : (fun n : ℕ =>
      centeredBadEntrySum μ (adaptiveCutoff μ X n) X n ω / n +
        (Fintype.card (SizeUpperIndex n) : ℝ) *
          commonTailProbability μ (adaptiveCutoff μ X n) X / n) =ᶠ[atTop]
      (fun n : ℕ =>
        (badEntryCount (adaptiveCutoff μ X n) X n ω : ℝ) / n) := by
    filter_upwards [] with n
    rw [h.centeredBadEntrySum_eq]
    ring
  simpa using sumTendsto.congr' sumEq

theorem WignerEntryFamily.ae_tendsto_badRowCount_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (badRowCount (adaptiveCutoff μ X n) X n ω : ℝ) / n) atTop (𝓝 0) := by
  filter_upwards [h.ae_tendsto_badEntryCount_div] with ω badEntryTendsto
  apply squeeze_zero'
    (g := fun n : ℕ =>
      2 * ((badEntryCount (adaptiveCutoff μ X n) X n ω : ℝ) / n))
  · filter_upwards [] with n
    positivity
  · filter_upwards [] with n
    have countBound := badRowCount_le_two_mul_badEntryCount
      (adaptiveCutoff μ X n) X n ω
    calc
      (badRowCount (adaptiveCutoff μ X n) X n ω : ℝ) / n ≤
          (2 * badEntryCount (adaptiveCutoff μ X n) X n ω : ℕ) / n := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast countBound) (Nat.cast_nonneg n)
      _ = 2 * ((badEntryCount (adaptiveCutoff μ X n) X n ω : ℝ) / n) := by
        push_cast
        ring
  · simpa using Tendsto.const_mul 2 badEntryTendsto

noncomputable def truncatedEntry {Ω : Type*} (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (index : UpperIndex) : Ω → ℝ :=
  truncateAt cutoff ∘ upperEntry X index

noncomputable def truncatedMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (index : UpperIndex) : ℝ :=
  ∫ ω, truncatedEntry cutoff X index ω ∂μ

noncomputable def centeredTruncatedEntry {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    (index : UpperIndex) : Ω → ℝ :=
  fun ω => truncatedEntry cutoff X index ω - truncatedMean μ cutoff X index

theorem WignerEntryFamily.truncatedEntry_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) : Measurable (truncatedEntry cutoff X index) :=
  (measurable_truncateAt cutoff).comp (h.measurable index)

theorem WignerEntryFamily.truncatedEntry_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) : Integrable (truncatedEntry cutoff X index) μ := by
  let kept : Set Ω := {ω | |upperEntry X index ω| ≤ cutoff}
  have keptMeasurable : MeasurableSet kept :=
    measurableSet_le (h.measurable index).abs measurable_const
  have integrableIndicator := (h.integrable index).indicator keptMeasurable
  apply integrableIndicator.congr
  filter_upwards [] with ω
  simp [truncatedEntry, truncateAt, kept, Set.indicator_apply]

theorem WignerEntryFamily.truncatedEntry_square_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    Integrable (fun ω => truncatedEntry cutoff X index ω ^ 2) μ := by
  let kept : Set Ω := {ω | |upperEntry X index ω| ≤ cutoff}
  have keptMeasurable : MeasurableSet kept :=
    measurableSet_le (h.measurable index).abs measurable_const
  have integrableIndicator := (h.squareIntegrable index).indicator keptMeasurable
  apply integrableIndicator.congr
  filter_upwards [] with ω
  simp [truncatedEntry, truncateAt, kept, Set.indicator_apply]

theorem WignerEntryFamily.truncated_independent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) : iIndepFun (truncatedEntry cutoff X) μ := by
  change iIndepFun (fun index => truncateAt cutoff ∘ upperEntry X index) μ
  exact h.independent.comp (fun _ => truncateAt cutoff) (fun _ => measurable_truncateAt cutoff)

theorem WignerEntryFamily.truncated_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index index' : UpperIndex) :
    IdentDistrib (truncatedEntry cutoff X index) (truncatedEntry cutoff X index') μ μ := by
  simpa only [truncatedEntry] using
    identDistrib_comp_truncateAt (h.identDistrib index index') cutoff

theorem WignerEntryFamily.truncatedMean_eq_index {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index index' : UpperIndex) :
    truncatedMean μ cutoff X index = truncatedMean μ cutoff X index' := by
  exact (h.truncated_identDistrib cutoff index index').integral_eq

theorem WignerEntryFamily.centeredTruncatedEntry_measurable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    Measurable (centeredTruncatedEntry μ cutoff X index) := by
  exact (h.truncatedEntry_measurable cutoff index).sub measurable_const

theorem WignerEntryFamily.centeredTruncatedEntry_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    Integrable (centeredTruncatedEntry μ cutoff X index) μ := by
  exact (h.truncatedEntry_integrable cutoff index).sub (integrable_const _)

theorem WignerEntryFamily.centeredTruncatedEntry_square_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    Integrable (fun ω => centeredTruncatedEntry μ cutoff X index ω ^ 2) μ := by
  let mean := truncatedMean μ cutoff X index
  have expanded : (fun ω => centeredTruncatedEntry μ cutoff X index ω ^ 2) =
      fun ω => truncatedEntry cutoff X index ω ^ 2 -
        (2 * mean) * truncatedEntry cutoff X index ω + mean ^ 2 := by
    funext ω
    simp only [centeredTruncatedEntry, mean]
    ring
  rw [expanded]
  exact ((h.truncatedEntry_square_integrable cutoff index).sub
    ((h.truncatedEntry_integrable cutoff index).const_mul (2 * mean))).add
      (integrable_const (mean ^ 2))

theorem WignerEntryFamily.centeredTruncated_independent {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) :
    iIndepFun (centeredTruncatedEntry μ cutoff X) μ := by
  let center : UpperIndex → ℝ → ℝ :=
    fun index x => x - truncatedMean μ cutoff X index
  have centerMeasurable : ∀ index, Measurable (center index) := fun _ =>
    measurable_id.sub measurable_const
  have independence := (h.truncated_independent cutoff).comp center centerMeasurable
  change iIndepFun
    (fun index ω => truncatedEntry cutoff X index ω - truncatedMean μ cutoff X index) μ
  simpa [center, Function.comp_def] using independence

theorem WignerEntryFamily.centeredTruncated_identDistrib {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index index' : UpperIndex) :
    IdentDistrib (centeredTruncatedEntry μ cutoff X index)
      (centeredTruncatedEntry μ cutoff X index') μ μ := by
  have meansEqual := h.truncatedMean_eq_index cutoff index index'
  change IdentDistrib
    (fun ω => truncatedEntry cutoff X index ω - truncatedMean μ cutoff X index)
    (fun ω => truncatedEntry cutoff X index' ω - truncatedMean μ cutoff X index') μ μ
  rw [← meansEqual]
  have centeredLaw := (h.truncated_identDistrib cutoff index index').comp
    (show Measurable (fun x : ℝ => x - truncatedMean μ cutoff X index) by fun_prop)
  simpa only [Function.comp_def] using centeredLaw

theorem WignerEntryFamily.centeredTruncated_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    ∫ ω, centeredTruncatedEntry μ cutoff X index ω ∂μ = 0 := by
  change ∫ ω, truncatedEntry cutoff X index ω - truncatedMean μ cutoff X index ∂μ = 0
  rw [integral_sub (h.truncatedEntry_integrable cutoff index) (integrable_const _)]
  simp [truncatedMean]

noncomputable def centeredTruncatedVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    (index : UpperIndex) : ℝ :=
  ∫ ω, centeredTruncatedEntry μ cutoff X index ω ^ 2 ∂μ

theorem WignerEntryFamily.centeredTruncatedVariance_eq_index {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index index' : UpperIndex) :
    centeredTruncatedVariance μ cutoff X index =
      centeredTruncatedVariance μ cutoff X index' := by
  have squaredLaw := (h.centeredTruncated_identDistrib cutoff index index').comp
    (measurable_id.pow_const 2)
  exact squaredLaw.integral_eq

noncomputable def commonTruncatedMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) : ℝ :=
  truncatedMean μ cutoff X referenceUpperIndex

noncomputable def commonCenteredTruncatedVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) : ℝ :=
  centeredTruncatedVariance μ cutoff X referenceUpperIndex

theorem WignerEntryFamily.truncatedMean_eq_common {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    truncatedMean μ cutoff X index = commonTruncatedMean μ cutoff X :=
  h.truncatedMean_eq_index cutoff index referenceUpperIndex

theorem WignerEntryFamily.centeredTruncatedVariance_eq_common {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    centeredTruncatedVariance μ cutoff X index =
      commonCenteredTruncatedVariance μ cutoff X :=
  h.centeredTruncatedVariance_eq_index cutoff index referenceUpperIndex

theorem WignerEntryFamily.truncatedMean_eq_neg_integral_tailFirst {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    truncatedMean μ cutoff X index =
      -(∫ ω, tailFirst cutoff (upperEntry X index ω) ∂μ) := by
  have tailIntegrable : Integrable (fun ω => tailFirst cutoff (upperEntry X index ω)) μ := by
    apply ((h.integrable index).sub (h.truncatedEntry_integrable cutoff index)).congr
    filter_upwards [] with ω
    change upperEntry X index ω - truncateAt cutoff (upperEntry X index ω) =
      tailFirst cutoff (upperEntry X index ω)
    linarith [truncateAt_add_tailFirst cutoff (upperEntry X index ω)]
  have integralSum := integral_add (h.truncatedEntry_integrable cutoff index) tailIntegrable
  have sumZero : truncatedMean μ cutoff X index +
      ∫ ω, tailFirst cutoff (upperEntry X index ω) ∂μ = 0 := by
    rw [truncatedMean, ← integralSum]
    convert h.mean index using 1
    apply integral_congr_ae
    filter_upwards [] with ω
    exact truncateAt_add_tailFirst cutoff (upperEntry X index ω)
  linarith

theorem WignerEntryFamily.integral_truncatedEntry_sq_eq_one_sub_tailSquare
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    ∫ ω, truncatedEntry cutoff X index ω ^ 2 ∂μ =
      1 - ∫ ω, tailSquare cutoff (upperEntry X index ω) ∂μ := by
  have tailIntegrable :
      Integrable (fun ω => tailSquare cutoff (upperEntry X index ω)) μ := by
    apply ((h.squareIntegrable index).sub
      (h.truncatedEntry_square_integrable cutoff index)).congr
    filter_upwards [] with ω
    change upperEntry X index ω ^ 2 - truncateAt cutoff (upperEntry X index ω) ^ 2 =
      tailSquare cutoff (upperEntry X index ω)
    linarith [truncateAt_sq_add_tailSquare cutoff (upperEntry X index ω)]
  have integralSum := integral_add (h.truncatedEntry_square_integrable cutoff index)
    tailIntegrable
  have sumOne : (∫ ω, truncatedEntry cutoff X index ω ^ 2 ∂μ) +
      ∫ ω, tailSquare cutoff (upperEntry X index ω) ∂μ = 1 := by
    rw [← integralSum]
    convert h.secondMoment index using 1
    apply integral_congr_ae
    filter_upwards [] with ω
    exact truncateAt_sq_add_tailSquare cutoff (upperEntry X index ω)
  linarith

theorem WignerEntryFamily.centeredTruncatedVariance_eq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    centeredTruncatedVariance μ cutoff X index =
      (∫ ω, truncatedEntry cutoff X index ω ^ 2 ∂μ) -
        truncatedMean μ cutoff X index ^ 2 := by
  let mean := truncatedMean μ cutoff X index
  have expanded : (fun ω => centeredTruncatedEntry μ cutoff X index ω ^ 2) =
      fun ω => truncatedEntry cutoff X index ω ^ 2 -
        (2 * mean) * truncatedEntry cutoff X index ω + mean ^ 2 := by
    funext ω
    simp only [centeredTruncatedEntry, mean]
    ring
  rw [centeredTruncatedVariance, expanded]
  rw [integral_add]
  · rw [integral_sub]
    · rw [integral_const_mul]
      simp [mean, truncatedMean]
      ring
    · exact h.truncatedEntry_square_integrable cutoff index
    · exact (h.truncatedEntry_integrable cutoff index).const_mul (2 * mean)
  · exact (h.truncatedEntry_square_integrable cutoff index).sub
      ((h.truncatedEntry_integrable cutoff index).const_mul (2 * mean))
  · exact integrable_const (mean ^ 2)

theorem WignerEntryFamily.tendsto_truncatedMean_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (index : UpperIndex) :
    Tendsto (fun n : ℕ => truncatedMean μ n X index) atTop (𝓝 0) := by
  have convergence := (h.tendsto_integral_tailFirst_nat index).neg
  simpa only [h.truncatedMean_eq_neg_integral_tailFirst, neg_zero] using convergence

theorem WignerEntryFamily.tendsto_centeredTruncatedVariance_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) (index : UpperIndex) :
    Tendsto (fun n : ℕ => centeredTruncatedVariance μ n X index) atTop (𝓝 1) := by
  have secondMomentConvergence :
      Tendsto (fun n : ℕ => ∫ ω, truncatedEntry n X index ω ^ 2 ∂μ) atTop (𝓝 1) := by
    have constConvergence : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have convergence := constConvergence.sub (h.tendsto_integral_tailSquare_nat index)
    simpa only [h.integral_truncatedEntry_sq_eq_one_sub_tailSquare, sub_zero] using convergence
  have meanConvergence := h.tendsto_truncatedMean_nat index
  have varianceConvergence := secondMomentConvergence.sub (meanConvergence.pow 2)
  simpa only [h.centeredTruncatedVariance_eq, zero_pow, OfNat.ofNat_ne_zero,
    ne_eq, not_false_eq_true, sub_zero] using varianceConvergence

theorem WignerEntryFamily.tendsto_integral_tailFirst_adaptiveCutoff {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) :
    Tendsto (fun n : ℕ => ∫ ω, tailFirst (adaptiveCutoff μ X n)
      (upperEntry X referenceUpperIndex ω) ∂μ) atTop (𝓝 0) := by
  let entry := upperEntry X referenceUpperIndex
  have pointwiseConvergence : ∀ ω,
      Tendsto (fun n : ℕ => tailFirst (adaptiveCutoff μ X n) (entry ω))
        atTop (𝓝 0) := by
    intro ω
    have eventuallyPast := h.tendsto_adaptiveCutoff_atTop.eventually_ge_atTop |entry ω|
    have eventuallyZero :
        (fun n : ℕ => tailFirst (adaptiveCutoff μ X n) (entry ω)) =ᶠ[atTop]
          fun _ => 0 := by
      filter_upwards [eventuallyPast] with n past
      simp [tailFirst, not_lt_of_ge past]
    exact (tendsto_congr' eventuallyZero).2 tendsto_const_nhds
  have convergence := tendsto_integral_of_dominated_convergence
    (fun ω => |entry ω|)
    (fun n => ((measurable_tailFirst (adaptiveCutoff μ X n)).comp
      (h.measurable referenceUpperIndex)).aestronglyMeasurable)
    (h.integrable referenceUpperIndex).abs
    (fun n => ae_of_all _ fun ω => by
      change |tailFirst (adaptiveCutoff μ X n) (entry ω)| ≤ |entry ω|
      unfold tailFirst
      split <;> simp)
    (ae_of_all _ pointwiseConvergence)
  simpa [entry] using convergence

theorem WignerEntryFamily.tendsto_commonTruncatedMean_adaptiveCutoff {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) :
    Tendsto (fun n : ℕ => commonTruncatedMean μ (adaptiveCutoff μ X n) X)
      atTop (𝓝 0) := by
  have convergence := h.tendsto_integral_tailFirst_adaptiveCutoff.neg
  simpa only [commonTruncatedMean, h.truncatedMean_eq_neg_integral_tailFirst,
    neg_zero] using convergence

theorem WignerEntryFamily.tendsto_commonCenteredTruncatedVariance_adaptiveCutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    Tendsto (fun n : ℕ =>
      commonCenteredTruncatedVariance μ (adaptiveCutoff μ X n) X)
      atTop (𝓝 1) := by
  have tailSquareConvergence : Tendsto
      (fun n : ℕ => commonTailSquareEnergy μ (adaptiveCutoff μ X n) X)
      atTop (𝓝 0) :=
    h.tendsto_commonTailSquareEnergy_real.comp h.tendsto_adaptiveCutoff_atTop
  have secondMomentConvergence : Tendsto
      (fun n : ℕ => ∫ ω, truncatedEntry (adaptiveCutoff μ X n) X
        referenceUpperIndex ω ^ 2 ∂μ) atTop (𝓝 1) := by
    have convergence := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub tailSquareConvergence
    simpa only [commonTailSquareEnergy,
      h.integral_truncatedEntry_sq_eq_one_sub_tailSquare, sub_zero] using convergence
  have meanConvergence := h.tendsto_commonTruncatedMean_adaptiveCutoff
  have varianceConvergence := secondMomentConvergence.sub (meanConvergence.pow 2)
  simpa only [commonCenteredTruncatedVariance, commonTruncatedMean,
    h.centeredTruncatedVariance_eq, zero_pow, OfNat.ofNat_ne_zero,
    ne_eq, not_false_eq_true, sub_zero] using varianceConvergence

noncomputable def adaptiveStdDev {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (commonCenteredTruncatedVariance μ (adaptiveCutoff μ X n) X)

theorem WignerEntryFamily.tendsto_adaptiveStdDev_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    Tendsto (adaptiveStdDev μ X) atTop (𝓝 1) := by
  have convergence := h.tendsto_commonCenteredTruncatedVariance_adaptiveCutoff.sqrt
  change Tendsto (fun n =>
    Real.sqrt (commonCenteredTruncatedVariance μ (adaptiveCutoff μ X n) X))
    atTop (𝓝 1)
  simpa only [Real.sqrt_one] using convergence

theorem WignerEntryFamily.eventually_adaptiveStdDev_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᶠ n : ℕ in atTop, 0 < adaptiveStdDev μ X n :=
  h.tendsto_adaptiveStdDev_one.eventually (Ioi_mem_nhds zero_lt_one)

theorem WignerEntryFamily.eventually_adaptiveCutoff_variance_ge_quarter_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᶠ n : ℕ in atTop, ∀ index,
      (1 / 4 : ℝ) ≤ centeredTruncatedVariance μ (adaptiveCutoff μ X n) X index := by
  have eventuallyCommon :=
    h.tendsto_commonCenteredTruncatedVariance_adaptiveCutoff.eventually
      (Ici_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1))
  filter_upwards [eventuallyCommon] with n varianceLower index
  rw [h.centeredTruncatedVariance_eq_common]
  exact varianceLower

theorem WignerEntryFamily.eventually_centeredTruncatedVariance_pos_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) (index : UpperIndex) :
    ∀ᶠ n : ℕ in atTop, 0 < centeredTruncatedVariance μ n X index := by
  exact (h.tendsto_centeredTruncatedVariance_nat index).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))

theorem WignerEntryFamily.eventually_centeredTruncatedVariance_pos_nat_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ index, 0 < centeredTruncatedVariance μ cutoff X index := by
  filter_upwards [h.eventually_centeredTruncatedVariance_pos_nat referenceUpperIndex]
    with cutoff variancePos index
  rw [h.centeredTruncatedVariance_eq_index cutoff index referenceUpperIndex]
  exact variancePos

theorem WignerEntryFamily.tendsto_commonTruncatedMean_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) :
    Tendsto (fun cutoff : ℕ => commonTruncatedMean μ cutoff X) atTop (𝓝 0) :=
  h.tendsto_truncatedMean_nat referenceUpperIndex

theorem WignerEntryFamily.tendsto_commonCenteredTruncatedVariance_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    Tendsto (fun cutoff : ℕ => commonCenteredTruncatedVariance μ cutoff X)
      atTop (𝓝 1) :=
  h.tendsto_centeredTruncatedVariance_nat referenceUpperIndex

theorem WignerEntryFamily.tendsto_commonTruncatedMean_comp {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) {cutoff : ℕ → ℕ}
    (cutoffAtTop : Tendsto cutoff atTop atTop) :
    Tendsto (fun n => commonTruncatedMean μ (cutoff n) X) atTop (𝓝 0) :=
  h.tendsto_commonTruncatedMean_nat.comp cutoffAtTop

theorem WignerEntryFamily.tendsto_commonCenteredTruncatedVariance_comp {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) {cutoff : ℕ → ℕ}
    (cutoffAtTop : Tendsto cutoff atTop atTop) :
    Tendsto (fun n => commonCenteredTruncatedVariance μ (cutoff n) X)
      atTop (𝓝 1) :=
  h.tendsto_commonCenteredTruncatedVariance_nat.comp cutoffAtTop

theorem WignerEntryFamily.eventually_commonCenteredTruncatedVariance_ge_quarter
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) {cutoff : ℕ → ℕ}
    (cutoffAtTop : Tendsto cutoff atTop atTop) :
    ∀ᶠ n in atTop, (1 / 4 : ℝ) ≤ commonCenteredTruncatedVariance μ (cutoff n) X := by
  exact (h.tendsto_commonCenteredTruncatedVariance_comp cutoffAtTop).eventually
    (Ici_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1))

noncomputable def normalizedCenteredTruncatedEntry {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    (index : UpperIndex) : Ω → ℝ :=
  fun ω => centeredTruncatedEntry μ cutoff X index ω /
    Real.sqrt (centeredTruncatedVariance μ cutoff X index)

theorem WignerEntryFamily.normalizedCenteredTruncatedEntry_measurable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index : UpperIndex) :
    Measurable (normalizedCenteredTruncatedEntry μ cutoff X index) := by
  exact (h.centeredTruncatedEntry_measurable cutoff index).div measurable_const

theorem WignerEntryFamily.normalizedCenteredTruncatedEntry_square_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    Integrable (fun ω => normalizedCenteredTruncatedEntry μ cutoff X index ω ^ 2) μ := by
  have centeredSquare := h.centeredTruncatedEntry_square_integrable cutoff index
  apply centeredSquare.const_mul
    (Real.sqrt (centeredTruncatedVariance μ cutoff X index) ^ 2)⁻¹ |>.congr
  filter_upwards [] with ω
  rw [normalizedCenteredTruncatedEntry, div_pow, div_eq_mul_inv]
  ring

theorem WignerEntryFamily.normalizedCenteredTruncated_independent {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) :
    iIndepFun (normalizedCenteredTruncatedEntry μ cutoff X) μ := by
  let normalize : UpperIndex → ℝ → ℝ := fun index x =>
    x / Real.sqrt (centeredTruncatedVariance μ cutoff X index)
  have normalizeMeasurable : ∀ index, Measurable (normalize index) := fun _ =>
    measurable_id.div measurable_const
  have independence :=
    (h.centeredTruncated_independent cutoff).comp normalize normalizeMeasurable
  change iIndepFun (fun index ω => centeredTruncatedEntry μ cutoff X index ω /
    Real.sqrt (centeredTruncatedVariance μ cutoff X index)) μ
  simpa [normalize, Function.comp_def] using independence

theorem WignerEntryFamily.normalizedCenteredTruncated_mean {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex) :
    ∫ ω, normalizedCenteredTruncatedEntry μ cutoff X index ω ∂μ = 0 := by
  change ∫ ω, centeredTruncatedEntry μ cutoff X index ω /
    Real.sqrt (centeredTruncatedVariance μ cutoff X index) ∂μ = 0
  rw [integral_div]
  simp [h.centeredTruncated_mean cutoff index]

theorem WignerEntryFamily.normalizedCenteredTruncated_secondMoment {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (_h : WignerEntryFamily μ X)
    (cutoff : ℝ) (index : UpperIndex)
    (variancePos : 0 < centeredTruncatedVariance μ cutoff X index) :
    ∫ ω, normalizedCenteredTruncatedEntry μ cutoff X index ω ^ 2 ∂μ = 1 := by
  change ∫ ω, (centeredTruncatedEntry μ cutoff X index ω /
    Real.sqrt (centeredTruncatedVariance μ cutoff X index)) ^ 2 ∂μ = 1
  simp_rw [div_pow]
  rw [integral_div]
  change centeredTruncatedVariance μ cutoff X index /
    Real.sqrt (centeredTruncatedVariance μ cutoff X index) ^ 2 = 1
  rw [Real.sq_sqrt variancePos.le]
  exact div_self variancePos.ne'

theorem WignerEntryFamily.normalizedCenteredTruncated_identDistrib {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (h : WignerEntryFamily μ X) (cutoff : ℝ) (index index' : UpperIndex) :
    IdentDistrib (normalizedCenteredTruncatedEntry μ cutoff X index)
      (normalizedCenteredTruncatedEntry μ cutoff X index') μ μ := by
  have variancesEqual := h.centeredTruncatedVariance_eq_index cutoff index index'
  change IdentDistrib
    (fun ω => centeredTruncatedEntry μ cutoff X index ω /
      Real.sqrt (centeredTruncatedVariance μ cutoff X index))
    (fun ω => centeredTruncatedEntry μ cutoff X index' ω /
      Real.sqrt (centeredTruncatedVariance μ cutoff X index')) μ μ
  rw [← variancesEqual]
  have normalizedLaw := (h.centeredTruncated_identDistrib cutoff index index').comp
    (show Measurable (fun x : ℝ =>
      x / Real.sqrt (centeredTruncatedVariance μ cutoff X index)) by fun_prop)
  simpa only [Function.comp_def] using normalizedLaw

theorem abs_truncateAt_le {cutoff x : ℝ} (cutoffNonneg : 0 ≤ cutoff) :
    |truncateAt cutoff x| ≤ cutoff := by
  unfold truncateAt
  split <;> simp_all

theorem WignerEntryFamily.abs_truncatedMean_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (_h : WignerEntryFamily μ X) {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff)
    (index : UpperIndex) : |truncatedMean μ cutoff X index| ≤ cutoff := by
  have integralBound := norm_integral_le_of_norm_le_const (μ := μ)
    (f := truncatedEntry cutoff X index)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_truncateAt_le cutoffNonneg)
  simpa [truncatedMean, Real.norm_eq_abs] using integralBound

theorem WignerEntryFamily.abs_centeredTruncatedEntry_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (index : UpperIndex) (ω : Ω) :
    |centeredTruncatedEntry μ cutoff X index ω| ≤ 2 * cutoff := by
  rw [centeredTruncatedEntry]
  calc
    |truncatedEntry cutoff X index ω - truncatedMean μ cutoff X index| ≤
        |truncatedEntry cutoff X index ω| + |truncatedMean μ cutoff X index| :=
      abs_sub _ _
    _ ≤ cutoff + cutoff := add_le_add (abs_truncateAt_le cutoffNonneg)
      (h.abs_truncatedMean_le cutoffNonneg index)
    _ = 2 * cutoff := by ring

theorem WignerEntryFamily.abs_normalizedCenteredTruncatedEntry_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (index : UpperIndex) (ω : Ω)
    (varianceLower : (1 / 4 : ℝ) ≤ centeredTruncatedVariance μ cutoff X index) :
    |normalizedCenteredTruncatedEntry μ cutoff X index ω| ≤ 4 * cutoff := by
  have varianceNonneg : 0 ≤ centeredTruncatedVariance μ cutoff X index := by
    linarith
  have sqrtLower : (1 / 2 : ℝ) ≤
      Real.sqrt (centeredTruncatedVariance μ cutoff X index) := by
    have sqrtNonneg := Real.sqrt_nonneg (centeredTruncatedVariance μ cutoff X index)
    have sqrtSquare := Real.sq_sqrt varianceNonneg
    nlinarith
  have sqrtPos : 0 < Real.sqrt (centeredTruncatedVariance μ cutoff X index) := by
    linarith
  rw [normalizedCenteredTruncatedEntry, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ sqrtPos).2
  calc
    |centeredTruncatedEntry μ cutoff X index ω| ≤ 2 * cutoff :=
      h.abs_centeredTruncatedEntry_le cutoffNonneg index ω
    _ ≤ 4 * cutoff * Real.sqrt (centeredTruncatedVariance μ cutoff X index) := by
      nlinarith

theorem WignerEntryFamily.eventually_adaptiveNormalizedEntry_properties
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᶠ n : ℕ in atTop, ∀ index : UpperIndex,
      (∫ ω, normalizedCenteredTruncatedEntry μ (adaptiveCutoff μ X n) X index ω ∂μ) = 0 ∧
      (∫ ω, normalizedCenteredTruncatedEntry μ (adaptiveCutoff μ X n) X index ω ^ 2 ∂μ) = 1 ∧
      ∀ ω, |normalizedCenteredTruncatedEntry μ (adaptiveCutoff μ X n) X index ω| ≤
        4 * adaptiveCutoff μ X n := by
  filter_upwards [h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
    with n varianceLower index
  have variancePos :
      0 < centeredTruncatedVariance μ (adaptiveCutoff μ X n) X index := by
    linarith [varianceLower index]
  exact ⟨h.normalizedCenteredTruncated_mean _ _,
    h.normalizedCenteredTruncated_secondMoment _ _ variancePos,
    fun ω => h.abs_normalizedCenteredTruncatedEntry_le
      (adaptiveCutoff_nonneg μ X n) index ω (varianceLower index)⟩

noncomputable def truncatedWignerMatrix {Ω : Type*}
    (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((truncatedEntry cutoff X (symmetricUpperIndex i j) ω : ℝ) : ℂ)

theorem truncatedWignerMatrix_isHermitian {Ω : Type*}
    (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (truncatedWignerMatrix cutoff X n ω).IsHermitian := by
  ext i j
  simp [truncatedWignerMatrix, truncatedEntry, upperEntry, symmetricUpperIndex,
    Matrix.conjTranspose_apply, Complex.conj_ofReal, min_comm (i : ℕ) j,
    max_comm (i : ℕ) j]

noncomputable def centeredTruncatedWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((centeredTruncatedEntry μ cutoff X
    (symmetricUpperIndex i j) ω : ℝ) : ℂ)

theorem centeredTruncatedWignerMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (centeredTruncatedWignerMatrix μ cutoff X n ω).IsHermitian := by
  ext i j
  simp [centeredTruncatedWignerMatrix, centeredTruncatedEntry, truncatedEntry,
    truncatedMean, upperEntry, symmetricUpperIndex, Matrix.conjTranspose_apply,
    Complex.conj_ofReal, min_comm (i : ℕ) j, max_comm (i : ℕ) j]

noncomputable def adaptiveTruncatedWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  truncatedWignerMatrix (adaptiveCutoff μ X n) X n ω

noncomputable def adaptiveCenteredWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  centeredTruncatedWignerMatrix μ (adaptiveCutoff μ X n) X n ω

theorem wignerMatrix_sub_truncatedWignerMatrix_support {Ω : Type*}
    (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (i j : Fin n) (rowGood : i ∉ badRowFinset cutoff X n ω)
    (_columnGood : j ∉ badRowFinset cutoff X n ω) :
    (wignerMatrix X n ω - truncatedWignerMatrix cutoff X n ω) i j = 0 := by
  have notBad : ¬cutoff <
      |upperEntry X (symmetricUpperIndex i j) ω| :=
    not_bad_of_not_mem_badRowFinset rowGood
  have kept : truncateAt cutoff (upperEntry X (symmetricUpperIndex i j) ω) =
      upperEntry X (symmetricUpperIndex i j) ω := by
    simp [truncateAt, notBad]
  rw [Matrix.sub_apply]
  simp only [wignerMatrix, truncatedWignerMatrix, truncatedEntry, Function.comp_apply]
  rw [kept]
  simp [upperEntry, symmetricUpperIndex]

theorem rank_wignerMatrix_sub_truncatedWignerMatrix_le {Ω : Type*}
    (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (wignerMatrix X n ω - truncatedWignerMatrix cutoff X n ω).rank ≤
      2 * badRowCount cutoff X n ω := by
  rw [badRowCount]
  apply matrix_rank_le_two_mul_card_of_support
  intro i j rowGood columnGood
  exact wignerMatrix_sub_truncatedWignerMatrix_support
    cutoff X n ω i j rowGood columnGood

theorem WignerEntryFamily.truncatedWignerMatrix_eq_centered_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (n : ℕ) (ω : Ω) :
    truncatedWignerMatrix cutoff X n ω =
      centeredTruncatedWignerMatrix μ cutoff X n ω +
        Matrix.of (fun _ _ => ((commonTruncatedMean μ cutoff X : ℝ) : ℂ)) := by
  ext i j
  simp only [truncatedWignerMatrix, centeredTruncatedWignerMatrix, Matrix.add_apply]
  rw [centeredTruncatedEntry, h.truncatedMean_eq_common]
  push_cast
  rw [Matrix.of_apply]
  ring

theorem WignerEntryFamily.rank_truncatedWignerMatrix_sub_centered_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (n : ℕ) (ω : Ω) :
    (truncatedWignerMatrix cutoff X n ω -
      centeredTruncatedWignerMatrix μ cutoff X n ω).rank ≤ 1 := by
  have matrixEq : truncatedWignerMatrix cutoff X n ω -
      centeredTruncatedWignerMatrix μ cutoff X n ω =
        Matrix.vecMulVec
          (fun _ : Fin n => ((commonTruncatedMean μ cutoff X : ℝ) : ℂ))
          (fun _ : Fin n => 1) := by
    ext i j
    simp only [Matrix.sub_apply, truncatedWignerMatrix,
      centeredTruncatedWignerMatrix, Matrix.vecMulVec_apply]
    rw [centeredTruncatedEntry, h.truncatedMean_eq_common]
    push_cast
    ring
  rw [matrixEq]
  exact Matrix.rank_vecMulVec_le _ _

noncomputable def normalizedTruncatedWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((normalizedCenteredTruncatedEntry μ cutoff X
    (symmetricUpperIndex i j) ω : ℝ) : ℂ)

theorem normalizedTruncatedWignerMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (normalizedTruncatedWignerMatrix μ cutoff X n ω).IsHermitian := by
  ext i j
  simp [normalizedTruncatedWignerMatrix, symmetricUpperIndex,
    Matrix.conjTranspose_apply, Complex.conj_ofReal, min_comm (i : ℕ) j,
    max_comm (i : ℕ) j]

noncomputable def adaptiveNormalizedWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  normalizedTruncatedWignerMatrix μ (adaptiveCutoff μ X n) X n ω

theorem adaptiveNormalizedWignerMatrix_isHermitian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (adaptiveNormalizedWignerMatrix μ X n ω).IsHermitian :=
  normalizedTruncatedWignerMatrix_isHermitian μ (adaptiveCutoff μ X n) X n ω

theorem WignerEntryFamily.centeredTruncatedWignerMatrix_eq_stdDev_smul_normalized
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X)
    (cutoff : ℝ) (n : ℕ) (ω : Ω)
    (variancePos : 0 < commonCenteredTruncatedVariance μ cutoff X) :
    centeredTruncatedWignerMatrix μ cutoff X n ω =
      ((Real.sqrt (commonCenteredTruncatedVariance μ cutoff X) : ℝ) : ℂ) •
        normalizedTruncatedWignerMatrix μ cutoff X n ω := by
  ext i j
  simp only [centeredTruncatedWignerMatrix, normalizedTruncatedWignerMatrix,
    Matrix.smul_apply, smul_eq_mul]
  rw [normalizedCenteredTruncatedEntry,
    h.centeredTruncatedVariance_eq_common]
  norm_cast
  field_simp [Real.sqrt_ne_zero'.mpr variancePos]

theorem WignerEntryFamily.eventually_adaptiveCenteredWignerMatrix_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : WignerEntryFamily μ X) :
    ∀ᶠ n : ℕ in atTop, ∀ ω,
      adaptiveCenteredWignerMatrix μ X n ω =
        ((adaptiveStdDev μ X n : ℝ) : ℂ) •
          adaptiveNormalizedWignerMatrix μ X n ω := by
  filter_upwards [h.eventually_adaptiveStdDev_pos] with n stdDevPos ω
  apply h.centeredTruncatedWignerMatrix_eq_stdDev_smul_normalized
  exact (Real.sqrt_pos).mp stdDevPos

noncomputable def adaptiveNormalizedESD {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Measure ℝ :=
  (empiricalSpectralMeasureHerm (adaptiveNormalizedWignerMatrix_isHermitian μ X n ω)).map
    (fun x : ℝ => x / Real.sqrt n)

theorem integral_rescaled_empiricalSpectralMeasureHerm {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂ (empiricalSpectralMeasureHerm hW).map
      (fun x : ℝ => x / Real.sqrt n) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, f (hW.eigenvalues j / Real.sqrt n) := by
  rw [integral_map]
  · simp only [empiricalSpectralMeasureHerm, integral_smul_measure]
    rw [integral_finsetSum_measure]
    · simp only [integral_dirac]
      rw [ENNReal.toReal_inv]
      norm_cast
    · intro index _
      exact integrable_dirac (by simp)
  · fun_prop
  · exact hf.aestronglyMeasurable

theorem rescaled_empiricalSpectralMeasureHerm_apply_univ {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hn : 0 < n) :
    ((empiricalSpectralMeasureHerm hW).map
      (fun x : ℝ => x / Real.sqrt n)) Set.univ = 1 := by
  rw [Measure.map_apply_of_aemeasurable (by fun_prop) MeasurableSet.univ]
  simp only [Set.preimage_univ, empiricalSpectralMeasureHerm, Measure.smul_apply,
    MeasurableSet.univ, Measure.finsetSum_apply, Measure.dirac_apply']
  simp [ENNReal.inv_mul_cancel, Nat.cast_ne_zero.mpr hn.ne']

theorem integral_one_rescaled_empiricalSpectralMeasureHerm {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hn : 0 < n) :
    ∫ _x, (1 : ℝ) ∂ (empiricalSpectralMeasureHerm hW).map
      (fun x : ℝ => x / Real.sqrt n) = 1 := by
  rw [integral_const]
  simp [measureReal_def, rescaled_empiricalSpectralMeasureHerm_apply_univ hW hn]

theorem adaptiveNormalizedESD_apply_univ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (ω : Ω) (nPos : 0 < n) :
    adaptiveNormalizedESD μ X n ω Set.univ = 1 :=
  rescaled_empiricalSpectralMeasureHerm_apply_univ
    (adaptiveNormalizedWignerMatrix_isHermitian μ X n ω) nPos

theorem integral_one_adaptiveNormalizedESD {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (ω : Ω) (nPos : 0 < n) :
    ∫ _x, (1 : ℝ) ∂adaptiveNormalizedESD μ X n ω = 1 :=
  integral_one_rescaled_empiricalSpectralMeasureHerm
    (adaptiveNormalizedWignerMatrix_isHermitian μ X n ω) nPos

theorem tendsto_integral_sq_abs_gt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (hY2 : Integrable (fun ω => (Y ω) ^ 2) μ) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | (n : ℝ) < |Y ω|}, (Y ω) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let tail : ℕ → Set Ω := fun n => {ω | (n : ℝ) < |Y ω|}
  have tailMeasurable : ∀ n, MeasurableSet (tail n) := fun n =>
    measurableSet_lt measurable_const hY.abs
  have tailAntitone : Antitone tail := by
    intro a b hab ω hω
    change (a : ℝ) < |Y ω|
    change (b : ℝ) < |Y ω| at hω
    exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hω
  have tailInter : ⋂ n, tail n = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    push Not
    refine ⟨Nat.ceil |Y ω|, ?_⟩
    change ¬(Nat.ceil |Y ω| : ℝ) < |Y ω|
    exact not_lt_of_ge (Nat.le_ceil |Y ω|)
  have convergence := tendsto_setIntegral_of_antitone tailMeasurable tailAntitone
    ⟨0, hY2.integrableOn⟩
  rw [tailInter] at convergence
  simpa [tail] using convergence

theorem trace_pow_eq_sum_eigenvalues_pow {n k : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) :
    (W ^ k).trace = ∑ j : Fin n, (hW.eigenvalues j : ℂ) ^ k := by
  have diagonalPow (diagonalEntries : Fin n → ℂ) :
      Matrix.diagonal diagonalEntries ^ k =
        Matrix.diagonal (fun i => diagonalEntries i ^ k) := by
    induction k with
    | zero =>
        ext i j
        simp [Matrix.one_apply]
    | succ exponent inductionHypothesis =>
        rw [pow_succ, inductionHypothesis, Matrix.diagonal_mul_diagonal]
        ext i j
        simp [pow_succ]
  conv_lhs => rw [hW.spectral_theorem, ← map_pow]
  rw [conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm]
  simp [← Matrix.mul_assoc, diagonalPow]

theorem integral_pow_rescaled_empiricalSpectralMeasureHerm {n k : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) :
    ∫ x, x ^ k ∂ (empiricalSpectralMeasureHerm hW).map
      (fun x : ℝ => x / Real.sqrt n) =
      (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ k * (W ^ k).trace.re := by
  rw [integral_rescaled_empiricalSpectralMeasureHerm hW
    (fun x : ℝ => x ^ k) (continuous_id.pow k)]
  rw [trace_pow_eq_sum_eigenvalues_pow hW]
  rw [Complex.re_sum]
  norm_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow]
  ring

theorem integral_pow_adaptiveNormalizedESD {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    ∫ x, x ^ k ∂adaptiveNormalizedESD μ X n ω =
      (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ k *
        ((adaptiveNormalizedWignerMatrix μ X n ω) ^ k).trace.re :=
  integral_pow_rescaled_empiricalSpectralMeasureHerm
    (adaptiveNormalizedWignerMatrix_isHermitian μ X n ω)

noncomputable def semicircleDensityReal (x : ℝ) : ℝ :=
  Real.sqrt (4 - x ^ 2) / (2 * Real.pi)

theorem semicircleDensityReal_nonneg (x : ℝ) : 0 ≤ semicircleDensityReal x := by
  unfold semicircleDensityReal
  positivity

theorem continuous_semicircleDensityReal : Continuous semicircleDensityReal := by
  unfold semicircleDensityReal
  fun_prop

theorem integral_semicircleDensityReal :
    ∫ x in Set.Icc (-2 : ℝ) 2, semicircleDensityReal x = 1 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have scale := intervalIntegral.integral_comp_mul_left semicircleDensityReal
    (a := (-1 : ℝ)) (b := 1) (by norm_num : (2 : ℝ) ≠ 0)
  norm_num only at scale
  change (∫ x in (-1 : ℝ)..1, semicircleDensityReal (2 * x)) =
    (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, semicircleDensityReal x at scale
  have transformed :
      ∫ x in (-1 : ℝ)..1, semicircleDensityReal (2 * x) = 1 / 2 := by
    calc
      ∫ x in (-1 : ℝ)..1, semicircleDensityReal (2 * x) =
          ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) / Real.pi := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
            rcases hx with ⟨hxLower, hxUpper⟩
            have hnonneg : 0 ≤ 1 - x ^ 2 := by
              nlinarith [mul_nonneg (by linarith [hxLower] : 0 ≤ x + 1)
                (by linarith [hxUpper] : 0 ≤ 1 - x)]
            unfold semicircleDensityReal
            have hsqrt : Real.sqrt (4 - (2 * x) ^ 2) =
                2 * Real.sqrt (1 - x ^ 2) := by
              rw [show 4 - (2 * x) ^ 2 = 4 * (1 - x ^ 2) by ring]
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
              norm_num
            change Real.sqrt (4 - (2 * x) ^ 2) / (2 * Real.pi) =
              Real.sqrt (1 - x ^ 2) / Real.pi
            rw [hsqrt]
            field_simp [Real.pi_ne_zero]
      _ = Real.pi⁻¹ * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
        simp_rw [div_eq_inv_mul]
        rw [intervalIntegral.integral_const_mul]
      _ = 1 / 2 := by
        rw [integral_sqrt_one_sub_sq]
        field_simp [Real.pi_ne_zero]
  rw [transformed] at scale
  linarith

theorem semicircleLaw_apply_univ : semicircleLaw Set.univ = 1 := by
  have integralConversion := integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Icc (-2 : ℝ) 2))
    (ae_of_all _ semicircleDensityReal_nonneg)
    continuous_semicircleDensityReal.aestronglyMeasurable
  have lintegralToReal :
      (∫⁻ x in Set.Icc (-2 : ℝ) 2,
        ENNReal.ofReal (semicircleDensityReal x)).toReal = 1 := by
    rw [← integral_semicircleDensityReal]
    exact integralConversion.symm
  have lintegralEq :
      (∫⁻ x in Set.Icc (-2 : ℝ) 2,
        ENNReal.ofReal (semicircleDensityReal x)) = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp lintegralToReal
  rw [semicircleLaw, withDensity_apply _ MeasurableSet.univ]
  rw [Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter]
  change (∫⁻ x in Set.Icc (-2 : ℝ) 2,
    ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))) = 1
  simpa [semicircleDensityReal] using lintegralEq

theorem semicircleLaw_apply_compl_Icc : semicircleLaw (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [semicircleLaw, withDensity_apply _ measurableSet_Icc.compl]
  rw [Measure.restrict_restrict measurableSet_Icc.compl]
  simp

end Submission.Helpers
