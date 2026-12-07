import Submission.APMaskedDualMoment
import Submission.GeneralizedVonNeumann

noncomputable section

namespace Submission.APHybridCap

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.APMaskedDualMoment
open Submission.GeneralizedVonNeumann

def hybridSparseCoordinates (length cut : ℕ) : Finset (Fin length) :=
  Finset.univ.filter fun index => cut ≤ index.val

@[simp] lemma mem_hybridSparseCoordinates {length cut : ℕ} (index : Fin length) :
    index ∈ hybridSparseCoordinates length cut ↔ cut ≤ index.val := by
  simp [hybridSparseCoordinates]

lemma hybridDualFunctions_nonnegative
    {length modulus cut : ℕ} {sparse model : ZMod modulus → ℝ}
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hModelNonnegative : ∀ value, 0 ≤ model value) :
    ∀ index value,
      0 ≤ hybridDualFunctions (length := length) cut sparse model index value := by
  intro index value
  by_cases hBefore : index.val < cut
  · simp [hybridDualFunctions, hBefore, hModelNonnegative value]
  · simp [hybridDualFunctions, hBefore, hSparseNonnegative value]

lemma hybridDualFunctions_le_maskedMajorant
    {length modulus cut : ℕ} {majorant sparse model : ZMod modulus → ℝ}
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelBounded : ∀ value, model value ≤ 1) :
    ∀ index value,
      hybridDualFunctions (length := length) cut sparse model index value ≤
        maskedMajorant (hybridSparseCoordinates length cut) majorant index value := by
  intro index value
  by_cases hBefore : index.val < cut
  · have hInactive : index ∉ hybridSparseCoordinates length cut := by
      simp only [mem_hybridSparseCoordinates]
      omega
    simp [hybridDualFunctions, maskedMajorant, hBefore, hInactive, hModelBounded value]
  · have hActive : index ∈ hybridSparseCoordinates length cut := by
      simp only [mem_hybridSparseCoordinates]
      omega
    simp [hybridDualFunctions, maskedMajorant, hBefore, hActive, hSparseMajorized value]

theorem hybridDual_cappedAtOne_envelopeMeanLoss_sq_le
    {length modulus cut : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant sparse model : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1)
    (coordinate : Fin length) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (majorant value + 1) *
        (dualAP (Fact.out : modulus.Prime).pos coordinate
            (hybridDualFunctions cut sparse model) value -
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate
            (hybridDualFunctions cut sparse model)) value)) ^ 2 ≤
      21 * error := by
  exact maskedDualAP_cappedAtOne_envelopeMeanLoss_sq_le hLength hLengthModulus
    hError hMajorantNonnegative hLinearForms coordinate
    (hybridSparseCoordinates length cut) (hybridDualFunctions cut sparse model)
    (hybridDualFunctions_nonnegative hSparseNonnegative hModelNonnegative)
    (hybridDualFunctions_le_maskedMajorant hSparseMajorized hModelBounded)

lemma abs_sparse_sub_model_le_envelope
    {modulus : ℕ} {majorant sparse model : ZMod modulus → ℝ}
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1) (value : ZMod modulus) :
    |sparse value - model value| ≤ majorant value + 1 := by
  calc
    |sparse value - model value| ≤ |sparse value| + |model value| := abs_sub _ _
    _ = sparse value + model value := by
      rw [abs_of_nonneg (hSparseNonnegative value), abs_of_nonneg (hModelNonnegative value)]
    _ ≤ majorant value + 1 := add_le_add (hSparseMajorized value) (hModelBounded value)

theorem hybridDual_capLoss_pairing_sq_le
    {length modulus cut : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant sparse model : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1)
    (coordinate : Fin length) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (sparse value - model value) *
        (dualAP (Fact.out : modulus.Prime).pos coordinate
            (hybridDualFunctions cut sparse model) value -
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate
            (hybridDualFunctions cut sparse model)) value))| ^ 2 ≤
      21 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let codegree := dualAP hModulus coordinate (hybridDualFunctions cut sparse model)
  let loss : ZMod modulus → ℝ := fun value => codegree value - cappedAtOne codegree value
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative codegree value
  have hPointwise : ∀ value,
      |(sparse value - model value) * loss value| ≤
        (majorant value + 1) * loss value := by
    intro value
    rw [abs_mul, abs_of_nonneg (hLossNonnegative value)]
    exact mul_le_mul_of_nonneg_right
      (abs_sparse_sub_model_le_envelope hSparseNonnegative hSparseMajorized
        hModelNonnegative hModelBounded value) (hLossNonnegative value)
  have hAverageNonnegative : 0 ≤ zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value) := by
    apply zmodAverage_nonneg hModulus
    intro value
    exact mul_nonneg (by linarith [hMajorantNonnegative value]) (hLossNonnegative value)
  have hAbsolute : |zmodAverage hModulus (fun value =>
      (sparse value - model value) * loss value)| ≤
        zmodAverage hModulus (fun value => (majorant value + 1) * loss value) := by
    exact (abs_zmodAverage_le_average_abs hModulus _).trans
      (zmodAverage_mono hModulus hPointwise)
  have hSquare : |zmodAverage hModulus (fun value =>
      (sparse value - model value) * loss value)| ^ 2 ≤
        zmodAverage hModulus (fun value =>
          (majorant value + 1) * loss value) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hAverageNonnegative).2 hAbsolute
  have hEnvelope := hybridDual_cappedAtOne_envelopeMeanLoss_sq_le hLength
    hLengthModulus hError hMajorantNonnegative hLinearForms hSparseNonnegative
    hSparseMajorized hModelNonnegative hModelBounded coordinate (cut := cut)
  dsimp only [loss, codegree, hModulus] at hSquare ⊢
  exact hSquare.trans hEnvelope

end Submission.APHybridCap
