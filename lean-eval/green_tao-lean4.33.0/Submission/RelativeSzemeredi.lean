import Submission.GeneralizedVonNeumann

open scoped BigOperators

namespace Submission.RelativeSzemeredi

open Finset
open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.Varnavides
open Submission.UniformTransference
open Submission.DirectDenseModel
open Submission.GeneralizedVonNeumann

structure DenseAPParameters (length : ℕ) (density : ℝ) where
  modulusThreshold : ℕ
  lowerBound : ℝ
  lowerBound_pos : 0 < lowerBound
  lower_bound : ∀ (modulus : ℕ) [NeZero modulus] [Fact modulus.Prime],
    modulusThreshold < modulus →
      ∀ weight : ZMod modulus → ℝ,
        (∀ value, 0 ≤ weight value) →
        (∀ value, weight value ≤ 1) →
        density / 2 ≤ zmodAverage (Fact.out : modulus.Prime).pos weight →
        lowerBound ≤ weightedProgressionCount
          (Fact.out : modulus.Prime).pos length weight

theorem exists_denseAPParameters (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    Nonempty (DenseAPParameters length density) := by
  obtain ⟨modulusThreshold, lowerBound, hLowerBound, hVarnavides⟩ :=
    bounded_weight_varnavides hLength (show 0 < density / 2 by positivity)
      (show density / 2 ≤ 1 by linarith)
  exact ⟨{
    modulusThreshold := modulusThreshold
    lowerBound := lowerBound
    lowerBound_pos := hLowerBound
    lower_bound := hVarnavides }⟩

noncomputable def denseAPParameters (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    DenseAPParameters length density :=
  Classical.choice (exists_denseAPParameters length hLength density hDensity hDensityUpper)

noncomputable def relativeTolerance (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) : ℝ :=
  let parameters := denseAPParameters length hLength density hDensity hDensityUpper
  min 1 (min (density / 4) (parameters.lowerBound / (8 * length)))

lemma relativeTolerance_pos (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    0 < relativeTolerance length hLength density hDensity hDensityUpper := by
  let parameters := denseAPParameters length hLength density hDensity hDensityUpper
  have hLengthReal : (0 : ℝ) < length := by positivity
  simp only [relativeTolerance]
  exact lt_min zero_lt_one <| lt_min (by positivity)
    (div_pos parameters.lowerBound_pos (by positivity))

lemma relativeTolerance_le_one (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    relativeTolerance length hLength density hDensity hDensityUpper ≤ 1 := by
  exact min_le_left _ _

lemma relativeTolerance_le_density_half (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    relativeTolerance length hLength density hDensity hDensityUpper ≤ density / 2 := by
  exact (min_le_right (1 : ℝ) _).trans <| (min_le_left _ _).trans (by linarith)

lemma relativeTolerance_error_le (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    (length : ℝ) * relativeTolerance length hLength density hDensity hDensityUpper ≤
      (denseAPParameters length hLength density hDensity hDensityUpper).lowerBound / 8 := by
  let parameters := denseAPParameters length hLength density hDensity hDensityUpper
  have hLengthReal : (0 : ℝ) < length := by positivity
  have hTolerance : relativeTolerance length hLength density hDensity hDensityUpper ≤
      parameters.lowerBound / (8 * length) := by
    exact (min_le_right (1 : ℝ) _).trans (min_le_right _ _)
  calc
    (length : ℝ) * relativeTolerance length hLength density hDensity hDensityUpper ≤
        (length : ℝ) * (parameters.lowerBound / (8 * length)) :=
      mul_le_mul_of_nonneg_left hTolerance hLengthReal.le
    _ = parameters.lowerBound / 8 := by field_simp

noncomputable def relativeBudget (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ComplexityBudget :=
  denseModelBudget length
    (relativeTolerance length hLength density hDensity hDensityUpper)
    (relativeTolerance_pos length hLength density hDensity hDensityUpper)

noncomputable def relativePseudorandomErrorThreshold
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) : ℝ :=
  denseModelPseudorandomErrorThreshold length
    (relativeTolerance length hLength density hDensity hDensityUpper)
    (relativeTolerance_pos length hLength density hDensity hDensityUpper)

noncomputable def diagonalCutoff (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) : ℝ :=
  let lowerBound :=
    (denseAPParameters length hLength density hDensity hDensityUpper).lowerBound
  (8 * (length : ℝ) ^ 2 / lowerBound) ^ 2

noncomputable def relativeModulusThreshold (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) : ℕ :=
  max (denseAPParameters length hLength density hDensity hDensityUpper).modulusThreshold
    ⌈diagonalCutoff length hLength density hDensity hDensityUpper⌉₊

lemma denseAPThreshold_lt_of_relativeThreshold_lt
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {modulus : ℕ}
    (hThreshold : relativeModulusThreshold length hLength density hDensity hDensityUpper <
      modulus) :
    (denseAPParameters length hLength density hDensity hDensityUpper).modulusThreshold <
      modulus := by
  exact (le_max_left _ _).trans_lt hThreshold

lemma diagonalCutoff_lt_of_relativeThreshold_lt
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {modulus : ℕ}
    (hThreshold : relativeModulusThreshold length hLength density hDensity hDensityUpper <
      modulus) :
    diagonalCutoff length hLength density hDensity hDensityUpper < modulus := by
  have hCeil : ⌈diagonalCutoff length hLength density hDensity hDensityUpper⌉₊ < modulus :=
    (le_max_right _ _).trans_lt hThreshold
  have hCast : (⌈diagonalCutoff length hLength density hDensity hDensityUpper⌉₊ : ℝ) <
      modulus := by exact_mod_cast hCeil
  exact (Nat.le_ceil _).trans_lt hCast

lemma diagonal_ratio_lt_lowerBound_eighth
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {modulus : ℕ} (hModulus : 0 < modulus)
    (hCutoff : diagonalCutoff length hLength density hDensity hDensityUpper < modulus) :
    (length : ℝ) ^ 2 / Real.sqrt modulus <
      (denseAPParameters length hLength density hDensity hDensityUpper).lowerBound / 8 := by
  let lowerBound :=
    (denseAPParameters length hLength density hDensity hDensityUpper).lowerBound
  let scale := 8 * (length : ℝ) ^ 2 / lowerBound
  have hLowerBound : 0 < lowerBound :=
    (denseAPParameters length hLength density hDensity hDensityUpper).lowerBound_pos
  have hScale : 0 < scale := by
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by positivity))) hLowerBound
  have hModulusReal : (0 : ℝ) < modulus := by exact_mod_cast hModulus
  have hSqrt : 0 < Real.sqrt modulus := Real.sqrt_pos.2 hModulusReal
  have hSquare : Real.sqrt (modulus : ℝ) ^ 2 = modulus :=
    Real.sq_sqrt hModulusReal.le
  have hScaleSquare : scale ^ 2 < (modulus : ℝ) := by
    simpa [diagonalCutoff, scale, lowerBound] using hCutoff
  have hScaleSqrt : scale < Real.sqrt modulus := by nlinarith
  apply (div_lt_iff₀ hSqrt).2
  have hScaleIdentity : scale * lowerBound = 8 * (length : ℝ) ^ 2 := by
    dsimp only [scale]
    field_simp
  nlinarith

lemma zmodAverage_pos_exists {modulus : ℕ} (hModulus : 0 < modulus)
    {function : ZMod modulus → ℝ} (hAverage : 0 < zmodAverage hModulus function) :
    ∃ value, 0 < function value := by
  by_contra hExists
  push Not at hExists
  have hNonpositive : zmodAverage hModulus function ≤ 0 :=
    (zmodAverage_mono hModulus hExists).trans_eq (zmodAverage_const hModulus 0)
  linarith

theorem exists_positive_nontrivialProgression {length modulus : ℕ}
    (hModulus : 0 < modulus) {weight : ZMod modulus → ℝ}
    (hWeightNonnegative : ∀ value, 0 ≤ weight value)
    (hCount : 0 < nontrivialWeightedProgressionCount hModulus length weight) :
    ∃ start step : ZMod modulus, step ≠ 0 ∧
      ∀ index : Fin length,
        0 < weight (start + (index.val : ZMod modulus) * step) := by
  unfold nontrivialWeightedProgressionCount zmodProductAverage at hCount
  obtain ⟨start, hStart⟩ := zmodAverage_pos_exists hModulus hCount
  obtain ⟨step, hStep⟩ := zmodAverage_pos_exists hModulus hStart
  have hStepNonzero : step ≠ 0 := by
    intro hZero
    simp [hZero] at hStep
  have hProduct : 0 < ∏ index : Fin length,
      weight (start + (index.val : ZMod modulus) * step) := by
    simpa [hStepNonzero] using hStep
  refine ⟨start, step, hStepNonzero, ?_⟩
  intro index
  have hFactorNonzero : weight (start + (index.val : ZMod modulus) * step) ≠ 0 := by
    intro hZero
    have hProductZero : (∏ coordinate : Fin length,
        weight (start + (coordinate.val : ZMod modulus) * step)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ index) hZero
    linarith
  exact lt_of_le_of_ne (hWeightNonnegative _) (Ne.symm hFactorNonzero)

theorem finite_relative_szemeredi
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {modulus : ℕ} [NeZero modulus] [Fact modulus.Prime]
    (hThreshold : relativeModulusThreshold length hLength density hDensity hDensityUpper <
      modulus)
    {pseudorandomError : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (relativeBudget length hLength density hDensity hDensityUpper)
      pseudorandomError modulus (Fact.out : modulus.Prime).pos majorant)
    (hError : pseudorandomError ≤
      relativePseudorandomErrorThreshold length hLength density hDensity hDensityUpper)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage (Fact.out : modulus.Prime).pos sparse) :
    ∃ start step : ZMod modulus, step ≠ 0 ∧
      ∀ index : Fin length,
        0 < sparse (start + (index.val : ZMod modulus) * step) := by
  let hModulus : 0 < modulus := (Fact.out : modulus.Prime).pos
  let tolerance := relativeTolerance length hLength density hDensity hDensityUpper
  let parameters := denseAPParameters length hLength density hDensity hDensityUpper
  obtain ⟨model, hModel, hComparison, hDiagonal⟩ :=
    finite_dense_model_progressionComparison length hDensity
      (relativeTolerance_pos length hLength density hDensity hDensityUpper)
      (relativeTolerance_le_one length hLength density hDensity hDensityUpper)
      (relativeTolerance_le_density_half length hLength density hDensity hDensityUpper)
      hModulus hPseudorandom hError hSparseNonnegative hSparseMajorized hSparseMean
  have hDenseCount : parameters.lowerBound ≤
      weightedProgressionCount hModulus length model := by
    apply parameters.lower_bound modulus
      (denseAPThreshold_lt_of_relativeThreshold_lt length hLength density hDensity
        hDensityUpper hThreshold) model hModel.nonnegative hModel.bounded
    exact hModel.dense
  have hToleranceError : (length : ℝ) * tolerance ≤ parameters.lowerBound / 8 := by
    exact relativeTolerance_error_le length hLength density hDensity hDensityUpper
  have hSparseCount : 7 * parameters.lowerBound / 8 ≤
      weightedProgressionCount hModulus length sparse := by
    have hDifference := neg_le_of_abs_le hComparison
    dsimp only [tolerance] at hToleranceError hDifference
    nlinarith
  have hDiagonalSmall : diagonalProgressionContribution hModulus length sparse <
      parameters.lowerBound / 8 := by
    exact hDiagonal.trans_lt <| diagonal_ratio_lt_lowerBound_eighth length hLength density
      hDensity hDensityUpper hModulus
      (diagonalCutoff_lt_of_relativeThreshold_lt length hLength density hDensity
        hDensityUpper hThreshold)
  have hNontrivial : 0 < nontrivialWeightedProgressionCount hModulus length sparse := by
    rw [weightedProgressionCount_eq_diagonal_add_nontrivial hModulus sparse] at hSparseCount
    nlinarith [parameters.lowerBound_pos]
  exact exists_positive_nontrivialProgression hModulus hSparseNonnegative hNontrivial

end Submission.RelativeSzemeredi
