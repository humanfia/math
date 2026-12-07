import Submission.DirectDenseModel
import Submission.Varnavides

open scoped BigOperators

namespace Submission.GeneralizedVonNeumann

open Finset
open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.Varnavides
open Submission.DirectDenseModel
open Submission.UniformTransference

lemma zmodProductAverage_comm {modulus : ℕ} (hModulus : 0 < modulus)
    (function : ZMod modulus → ZMod modulus → ℝ) :
    zmodProductAverage hModulus function =
      zmodProductAverage hModulus fun second first => function first second := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  simp only [zmodProductAverage, zmodAverage, typeAverage]
  calc
    (Fintype.card (ZMod modulus) : ℝ)⁻¹ *
        ∑ first, (Fintype.card (ZMod modulus) : ℝ)⁻¹ * ∑ second, function first second =
      (Fintype.card (ZMod modulus) : ℝ)⁻¹ ^ 2 *
        ∑ first, ∑ second, function first second := by
          rw [← Finset.mul_sum]
          ring
    _ = (Fintype.card (ZMod modulus) : ℝ)⁻¹ ^ 2 *
        ∑ second, ∑ first, function first second := by rw [Finset.sum_comm]
    _ = (Fintype.card (ZMod modulus) : ℝ)⁻¹ *
        ∑ second, (Fintype.card (ZMod modulus) : ℝ)⁻¹ * ∑ first, function first second := by
          rw [← Finset.mul_sum]
          ring

lemma zmodProductAverage_sub {modulus : ℕ} (hModulus : 0 < modulus)
    (first second : ZMod modulus → ZMod modulus → ℝ) :
    zmodProductAverage hModulus (fun value step => first value step - second value step) =
      zmodProductAverage hModulus first - zmodProductAverage hModulus second := by
  unfold zmodProductAverage
  simp_rw [zmodAverage_sub]

lemma zmodProductAverage_recenter {modulus : ℕ} (hModulus : 0 < modulus)
    (shift : ZMod modulus → ZMod modulus)
    (function : ZMod modulus → ZMod modulus → ℝ) :
    zmodProductAverage hModulus function =
      zmodProductAverage hModulus fun value step => function (value - shift step) step := by
  rw [zmodProductAverage_comm hModulus function]
  rw [zmodProductAverage_comm hModulus
    (fun value step => function (value - shift step) step)]
  unfold zmodProductAverage
  apply congrArg (zmodAverage hModulus)
  funext step
  have hTranslate := zmodAverage_translate hModulus (shift step)
    (fun value => function (value - shift step) step)
  simpa only [add_sub_cancel_right] using hTranslate

def hybridAPFactor {length modulus : ℕ} (cut : ℕ)
    (sparse model : ZMod modulus → ℝ) (index : Fin length)
    (start step : ZMod modulus) : ℝ :=
  if index.val < cut then
    model (start + (index.val : ZMod modulus) * step)
  else
    sparse (start + (index.val : ZMod modulus) * step)

def hybridAPProduct {length modulus : ℕ} (cut : ℕ)
    (sparse model : ZMod modulus → ℝ) (start step : ZMod modulus) : ℝ :=
  ∏ index : Fin length, hybridAPFactor cut sparse model index start step

noncomputable def hybridAPCount {length modulus : ℕ} (hModulus : 0 < modulus)
    (cut : ℕ) (sparse model : ZMod modulus → ℝ) : ℝ :=
  zmodProductAverage hModulus (hybridAPProduct (length := length) cut sparse model)

lemma hybridAPProduct_zero {length modulus : ℕ}
    (sparse model : ZMod modulus → ℝ) (start step : ZMod modulus) :
    hybridAPProduct (length := length) 0 sparse model start step =
      ∏ index : Fin length, sparse (start + (index.val : ZMod modulus) * step) := by
  simp [hybridAPProduct, hybridAPFactor]

lemma hybridAPProduct_length {length modulus : ℕ}
    (sparse model : ZMod modulus → ℝ) (start step : ZMod modulus) :
    hybridAPProduct (length := length) length sparse model start step =
      ∏ index : Fin length, model (start + (index.val : ZMod modulus) * step) := by
  apply Finset.prod_congr rfl
  intro index _hIndex
  simp [hybridAPFactor, index.isLt]

lemma hybridAPFactor_succ_of_ne {length modulus cut : ℕ} (hCut : cut < length)
    (sparse model : ZMod modulus → ℝ) (start step : ZMod modulus)
    (index : Fin length) (hIndex : index ≠ ⟨cut, hCut⟩) :
    hybridAPFactor (cut + 1) sparse model index start step =
      hybridAPFactor cut sparse model index start step := by
  have hValue : index.val ≠ cut := by
    intro hEqual
    apply hIndex
    exact Fin.ext hEqual
  by_cases hBefore : index.val < cut
  · simp [hybridAPFactor, hBefore, show index.val < cut + 1 by omega]
  · have hAfter : cut + 1 ≤ index.val := by omega
    simp [hybridAPFactor, hBefore, show ¬index.val < cut + 1 by omega]

lemma hybridAPProduct_succ {length modulus cut : ℕ} (hCut : cut < length)
    (sparse model : ZMod modulus → ℝ) (start step : ZMod modulus) :
    hybridAPProduct (length := length) cut sparse model start step -
        hybridAPProduct (length := length) (cut + 1) sparse model start step =
      (sparse (start + (cut : ZMod modulus) * step) -
          model (start + (cut : ZMod modulus) * step)) *
        ∏ index ∈ (Finset.univ : Finset (Fin length)).erase ⟨cut, hCut⟩,
          hybridAPFactor cut sparse model index start step := by
  let coordinate : Fin length := ⟨cut, hCut⟩
  let rest := ∏ index ∈ (Finset.univ : Finset (Fin length)).erase coordinate,
    hybridAPFactor cut sparse model index start step
  have hCurrent : hybridAPProduct (length := length) cut sparse model start step =
      rest * sparse (start + (cut : ZMod modulus) * step) := by
    rw [hybridAPProduct, ← Finset.prod_erase_mul Finset.univ
      (hybridAPFactor cut sparse model · start step) (Finset.mem_univ coordinate)]
    simp [rest, coordinate, hybridAPFactor]
  have hRest :
      (∏ index ∈ (Finset.univ : Finset (Fin length)).erase coordinate,
          hybridAPFactor (cut + 1) sparse model index start step) = rest := by
    apply Finset.prod_congr rfl
    intro index hIndex
    exact hybridAPFactor_succ_of_ne hCut sparse model start step index
      (Finset.ne_of_mem_erase hIndex)
  have hNext : hybridAPProduct (length := length) (cut + 1) sparse model start step =
      rest * model (start + (cut : ZMod modulus) * step) := by
    rw [hybridAPProduct, ← Finset.prod_erase_mul Finset.univ
      (hybridAPFactor (cut + 1) sparse model · start step) (Finset.mem_univ coordinate)]
    rw [hRest]
    simp [coordinate, hybridAPFactor]
  rw [hCurrent, hNext]
  simp only [rest, coordinate]
  ring

def hybridDualFunctions {length modulus : ℕ} (cut : ℕ)
    (sparse model : ZMod modulus → ℝ) (index : Fin length) : ZMod modulus → ℝ :=
  if index.val < cut then model else sparse

lemma apPoint_recenter {length modulus : ℕ} (coordinate index : Fin length)
    (value step : ZMod modulus) :
    value + (coordinate.val : ZMod modulus) * step +
        apOffset coordinate index * step =
      value + (index.val : ZMod modulus) * step := by
  simp only [apOffset, apOffsetInt]
  push_cast
  ring

lemma hybridAPFactor_recenter {length modulus cut : ℕ} (hCut : cut < length)
    (sparse model : ZMod modulus → ℝ) (value step : ZMod modulus)
    (index : Fin length) :
    hybridAPFactor cut sparse model index
        (value - (cut : ZMod modulus) * step) step =
      hybridDualFunctions cut sparse model index
        (value + apOffset (⟨cut, hCut⟩ : Fin length) index * step) := by
  by_cases hBefore : index.val < cut
  · simp only [hybridAPFactor, hybridDualFunctions, if_pos hBefore]
    apply congrArg model
    simp only [apOffset, apOffsetInt]
    push_cast
    ring
  · simp only [hybridAPFactor, hybridDualFunctions, if_neg hBefore]
    apply congrArg sparse
    simp only [apOffset, apOffsetInt]
    push_cast
    ring

lemma hybridAPDifference_as_dual {length modulus cut : ℕ} (hModulus : 0 < modulus)
    (hCut : cut < length) (sparse model : ZMod modulus → ℝ) :
    hybridAPCount (length := length) hModulus cut sparse model -
        hybridAPCount (length := length) hModulus (cut + 1) sparse model =
      zmodAverage hModulus fun value =>
        (sparse value - model value) *
          dualAP hModulus (⟨cut, hCut⟩ : Fin length)
            (hybridDualFunctions cut sparse model) value := by
  rw [hybridAPCount, hybridAPCount, ← zmodProductAverage_sub]
  rw [show (fun start step =>
      hybridAPProduct (length := length) cut sparse model start step -
        hybridAPProduct (length := length) (cut + 1) sparse model start step) =
      (fun start step =>
        (sparse (start + (cut : ZMod modulus) * step) -
          model (start + (cut : ZMod modulus) * step)) *
        ∏ index ∈ (Finset.univ : Finset (Fin length)).erase ⟨cut, hCut⟩,
          hybridAPFactor cut sparse model index start step) by
        funext start step
        exact hybridAPProduct_succ hCut sparse model start step]
  rw [zmodProductAverage_recenter hModulus
    (fun step => (cut : ZMod modulus) * step)]
  unfold zmodProductAverage dualAP
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [← zmodAverage_smul]
  apply congrArg (zmodAverage hModulus)
  funext step
  simp only [sub_add_cancel]
  congr 1
  apply Finset.prod_congr rfl
  intro index _hIndex
  exact hybridAPFactor_recenter hCut sparse model value step index

lemma hybridDualFunctions_bounded {length modulus cut : ℕ}
    {majorant sparse model : ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1) :
    ∀ index value,
      |hybridDualFunctions (length := length) cut sparse model index value| ≤
        majorant value + 1 := by
  intro index value
  by_cases hBefore : index.val < cut
  · rw [hybridDualFunctions, if_pos hBefore, abs_of_nonneg (hModelNonnegative value)]
    exact (hModelBounded value).trans (by linarith [hMajorantNonnegative value])
  · rw [hybridDualFunctions, if_neg hBefore, abs_of_nonneg (hSparseNonnegative value)]
    linarith [hSparseMajorized value]

theorem weightedProgressionCount_sub_le_denseModel
    {length modulus : ℕ} (hModulus : 0 < modulus)
    {majorant sparse model : ZMod modulus → ℝ} {density tolerance : ℝ}
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hModel : IsDenseModel length hModulus majorant sparse density tolerance model) :
    |weightedProgressionCount hModulus length sparse -
        weightedProgressionCount hModulus length model| ≤
      length * tolerance := by
  have hEndpoints :
      weightedProgressionCount hModulus length sparse -
          weightedProgressionCount hModulus length model =
        hybridAPCount (length := length) hModulus 0 sparse model -
          hybridAPCount (length := length) hModulus length sparse model := by
    have hSparse : weightedProgressionCount hModulus length sparse =
        hybridAPCount (length := length) hModulus 0 sparse model := by
      unfold weightedProgressionCount hybridAPCount
      apply congrArg (zmodProductAverage hModulus)
      funext start step
      exact (hybridAPProduct_zero sparse model start step).symm
    have hDense : weightedProgressionCount hModulus length model =
        hybridAPCount (length := length) hModulus length sparse model := by
      unfold weightedProgressionCount hybridAPCount
      apply congrArg (zmodProductAverage hModulus)
      funext start step
      exact (hybridAPProduct_length sparse model start step).symm
    rw [hSparse, hDense]
  rw [hEndpoints, ← Finset.sum_range_sub'
    (fun cut => hybridAPCount (length := length) hModulus cut sparse model) length]
  calc
    |∑ cut ∈ Finset.range length,
        (hybridAPCount (length := length) hModulus cut sparse model -
          hybridAPCount (length := length) hModulus (cut + 1) sparse model)| ≤
        ∑ cut ∈ Finset.range length,
          |hybridAPCount (length := length) hModulus cut sparse model -
            hybridAPCount (length := length) hModulus (cut + 1) sparse model| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _cut ∈ Finset.range length, tolerance := by
      apply Finset.sum_le_sum
      intro cut hCut
      have hCutLength := Finset.mem_range.mp hCut
      rw [hybridAPDifference_as_dual hModulus hCutLength]
      apply hModel.discrepancy
      right
      right
      let coordinate : Fin length := ⟨cut, hCutLength⟩
      let functions := hybridDualFunctions (length := length) cut sparse model
      refine ⟨dualAP hModulus coordinate functions, ?_, Or.inl rfl⟩
      refine ⟨coordinate, functions, ?_, rfl⟩
      exact hybridDualFunctions_bounded hMajorantNonnegative hSparseNonnegative
        hSparseMajorized hModel.nonnegative hModel.bounded
    _ = length * tolerance := by simp

noncomputable def diagonalProgressionContribution {modulus : ℕ}
    (hModulus : 0 < modulus) (length : ℕ) (weight : ZMod modulus → ℝ) : ℝ :=
  (modulus : ℝ)⁻¹ * zmodAverage hModulus fun value => weight value ^ length

noncomputable def nontrivialWeightedProgressionCount {modulus : ℕ}
    (hModulus : 0 < modulus) (length : ℕ) (weight : ZMod modulus → ℝ) : ℝ :=
  zmodProductAverage hModulus fun start step =>
    if step = 0 then 0 else
      ∏ index : Fin length, weight (start + (index.val : ZMod modulus) * step)

lemma zmodAverage_eq_zero_add_ne {modulus : ℕ} (hModulus : 0 < modulus)
    (function : ZMod modulus → ℝ) :
    zmodAverage hModulus function =
      (modulus : ℝ)⁻¹ * function 0 +
        zmodAverage hModulus (fun value => if value = 0 then 0 else function value) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  calc
    zmodAverage hModulus function =
        zmodAverage hModulus (fun value =>
          (if value = 0 then function 0 else 0) +
            if value = 0 then 0 else function value) := by
      apply congrArg (zmodAverage hModulus)
      funext value
      by_cases hValue : value = 0 <;> simp [hValue]
    _ = zmodAverage hModulus (fun value => if value = 0 then function 0 else 0) +
        zmodAverage hModulus (fun value => if value = 0 then 0 else function value) :=
      zmodAverage_add hModulus _ _
    _ = (modulus : ℝ)⁻¹ * function 0 +
        zmodAverage hModulus (fun value => if value = 0 then 0 else function value) := by
      congr 1
      simp [zmodAverage, typeAverage, ZMod.card]

lemma weightedProgressionCount_eq_diagonal_add_nontrivial
    {length modulus : ℕ} (hModulus : 0 < modulus)
    (weight : ZMod modulus → ℝ) :
    weightedProgressionCount hModulus length weight =
      diagonalProgressionContribution hModulus length weight +
        nontrivialWeightedProgressionCount hModulus length weight := by
  unfold weightedProgressionCount nontrivialWeightedProgressionCount zmodProductAverage
  have hSlices : (fun start => zmodAverage hModulus fun step =>
      ∏ index : Fin length, weight (start + (index.val : ZMod modulus) * step)) =
      (fun start =>
        (modulus : ℝ)⁻¹ * weight start ^ length +
          zmodAverage hModulus fun step => if step = 0 then 0 else
            ∏ index : Fin length,
              weight (start + (index.val : ZMod modulus) * step)) := by
    funext start
    simpa using zmodAverage_eq_zero_add_ne hModulus
      (fun step => ∏ index : Fin length,
        weight (start + (index.val : ZMod modulus) * step))
  rw [hSlices, zmodAverage_add, zmodAverage_smul]
  rfl

lemma pairCorrelationSum_zero_le {terms modulus : ℕ}
    (witness : ZMod modulus → ℝ)
    (hZero : witness 0 ≤ Real.sqrt modulus) :
    PairCorrelationSum witness (fun _ : Fin terms => 0) ≤
      (terms : ℝ) ^ 2 * Real.sqrt modulus := by
  unfold PairCorrelationSum
  calc
    (∑ first : Fin terms, ∑ second ∈ Ioi first,
        witness ((fun _ : Fin terms => 0) first - (fun _ : Fin terms => 0) second)) ≤
        ∑ _first : Fin terms, (terms : ℝ) * Real.sqrt modulus := by
      apply Finset.sum_le_sum
      intro first _hFirst
      calc
        (∑ second ∈ Ioi first, witness (0 - 0)) ≤
            ∑ _second ∈ Ioi first, Real.sqrt modulus := by
          apply Finset.sum_le_sum
          intro second _hSecond
          simpa using hZero
        _ = ((Ioi first).card : ℝ) * Real.sqrt modulus := by
          simp [nsmul_eq_mul]
        _ ≤ (terms : ℝ) * Real.sqrt modulus := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          have hCard := Finset.card_le_univ (Ioi first)
          simpa using hCard
    _ = (terms : ℝ) ^ 2 * Real.sqrt modulus := by
      simp [nsmul_eq_mul, pow_two]
      ring

lemma majorant_power_average_le {length modulus : ℕ} (hModulus : 0 < modulus)
    {budget : ComplexityBudget} {pseudorandomError : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hTerms : length ≤ budget.correlationTermCount) :
    zmodAverage hModulus (fun value => majorant value ^ length) ≤
      (length : ℝ) ^ 2 * Real.sqrt modulus := by
  obtain ⟨witness⟩ := hPseudorandom.correlation
  have hCorrelation := witness.correlation_le length hPseudorandom.two_le_length hTerms
    (fun _ : Fin length => 0)
  have hPower :
      zmodAverage hModulus (fun value => majorant value ^ length) ≤
        PairCorrelationSum witness.witness (fun _ : Fin length => 0) := by
    simpa using hCorrelation
  exact hPower.trans (pairCorrelationSum_zero_le witness.witness witness.witness_zero_le)

lemma inv_mul_sqrt_eq_inv_sqrt {modulus : ℕ} (hModulus : 0 < modulus) :
    (modulus : ℝ)⁻¹ * Real.sqrt modulus = (Real.sqrt modulus)⁻¹ := by
  have hModulusReal : (0 : ℝ) < modulus := by exact_mod_cast hModulus
  have hSqrt : 0 < Real.sqrt modulus := Real.sqrt_pos.2 hModulusReal
  have hSquare : Real.sqrt (modulus : ℝ) ^ 2 = modulus :=
    Real.sq_sqrt hModulusReal.le
  field_simp
  nlinarith

theorem diagonalProgressionContribution_le {length modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hTerms : length ≤ budget.correlationTermCount)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value) :
    diagonalProgressionContribution hModulus length sparse ≤
      (length : ℝ) ^ 2 / Real.sqrt modulus := by
  have hPowerPointwise : ∀ value,
      sparse value ^ length ≤ majorant value ^ length := by
    intro value
    exact pow_le_pow_left₀ (hSparseNonnegative value) (hSparseMajorized value) length
  have hAverage : zmodAverage hModulus (fun value => sparse value ^ length) ≤
      (length : ℝ) ^ 2 * Real.sqrt modulus :=
    (zmodAverage_mono hModulus hPowerPointwise).trans
      (majorant_power_average_le hModulus hPseudorandom hTerms)
  calc
    diagonalProgressionContribution hModulus length sparse ≤
        (modulus : ℝ)⁻¹ * ((length : ℝ) ^ 2 * Real.sqrt modulus) := by
      exact mul_le_mul_of_nonneg_left hAverage (by positivity)
    _ = (length : ℝ) ^ 2 / Real.sqrt modulus := by
      rw [div_eq_mul_inv, ← inv_mul_sqrt_eq_inv_sqrt hModulus]
      ring

lemma length_le_denseModelBudget_correlationTermCount
    (length : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    length ≤ (denseModelBudget length tolerance hTolerance).correlationTermCount := by
  change length ≤
    (uniformPositivePartMomentOrder length tolerance hTolerance) * length + 1
  have hOrder :=
    (uniformPositivePartParameters length tolerance hTolerance).momentOrder_pos
  have hMultiply : 1 * length ≤
      (uniformPositivePartMomentOrder length tolerance hTolerance) * length :=
    Nat.mul_le_mul_right length hOrder
  omega

theorem finite_dense_model_progressionComparison
    (length : ℕ) {density tolerance : ℝ} (hDensity : 0 < density)
    (hTolerance : 0 < tolerance) (hToleranceOne : tolerance ≤ 1)
    (hToleranceDensity : tolerance ≤ density / 2)
    {modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    {pseudorandomError : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (denseModelBudget length tolerance hTolerance) pseudorandomError modulus
        hModulus majorant)
    (hError : pseudorandomError ≤
      denseModelPseudorandomErrorThreshold length tolerance hTolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ model,
      IsDenseModel length hModulus majorant sparse density tolerance model ∧
      |weightedProgressionCount hModulus length sparse -
          weightedProgressionCount hModulus length model| ≤ length * tolerance ∧
      diagonalProgressionContribution hModulus length sparse ≤
        (length : ℝ) ^ 2 / Real.sqrt modulus := by
  obtain ⟨model, hModel⟩ := finite_dense_model_of_pseudorandomWithin length hDensity
    hTolerance hToleranceOne hToleranceDensity hModulus hPseudorandom hError
    hSparseNonnegative hSparseMajorized hSparseMean
  refine ⟨model, hModel, ?_, ?_⟩
  · exact weightedProgressionCount_sub_le_denseModel hModulus hSparseNonnegative
      hSparseMajorized hPseudorandom.majorant_nonnegative hModel
  · exact diagonalProgressionContribution_le hModulus hPseudorandom
      (length_le_denseModelBudget_correlationTermCount length hTolerance)
      hSparseNonnegative hSparseMajorized

end Submission.GeneralizedVonNeumann
