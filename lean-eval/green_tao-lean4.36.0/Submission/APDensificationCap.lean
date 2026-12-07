import Submission.APDualMajorantMoment

noncomputable section

open scoped BigOperators

namespace Submission.APDensificationCap

open Submission.FiniteAverage
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDualMajorantMoment

def cappedAtOne {α : Type*} (function : α → ℝ) : α → ℝ :=
  fun value => min (function value) 1

lemma cappedAtOne_nonnegative {α : Type*} {function : α → ℝ}
    (hFunction : ∀ value, 0 ≤ function value) (value : α) :
    0 ≤ cappedAtOne function value :=
  le_min (hFunction value) zero_le_one

lemma cappedAtOne_le_one {α : Type*} (function : α → ℝ) (value : α) :
    cappedAtOne function value ≤ 1 :=
  min_le_right _ _

lemma cappedAtOne_le {α : Type*} (function : α → ℝ) (value : α) :
    cappedAtOne function value ≤ function value :=
  min_le_left _ _

lemma sub_cappedAtOne_nonnegative {α : Type*} (function : α → ℝ) (value : α) :
    0 ≤ function value - cappedAtOne function value := by
  linarith [cappedAtOne_le function value]

lemma sub_cappedAtOne_le_abs_majorant_sub_one
    {α : Type*} {majorant codegree : α → ℝ}
    (hMajorized : ∀ value, codegree value ≤ majorant value) (value : α) :
    codegree value - cappedAtOne codegree value ≤ |majorant value - 1| := by
  by_cases hCodegree : codegree value ≤ 1
  · rw [cappedAtOne, min_eq_left hCodegree]
    simpa only [sub_self] using abs_nonneg (majorant value - (1 : ℝ))
  · have hOneCodegree : 1 ≤ codegree value := (lt_of_not_ge hCodegree).le
    have hOneMajorant : 1 ≤ majorant value := hOneCodegree.trans (hMajorized value)
    rw [cappedAtOne, min_eq_right hOneCodegree, abs_of_nonneg (sub_nonneg.mpr hOneMajorant)]
    linarith [hMajorized value]

theorem cappedAtOne_meanLoss_sq_le
    {modulus : ℕ} (hModulus : 0 < modulus) {majorant codegree : ZMod modulus → ℝ}
    {bound : ℝ} (hCodegreeMajorized : ∀ value, codegree value ≤ majorant value)
    (hMajorantMeanSquare : zmodAverage hModulus (fun value =>
      (majorant value - 1) ^ 2) ≤ bound) :
    zmodAverage hModulus (fun value =>
      codegree value - cappedAtOne codegree value) ^ 2 ≤ bound := by
  let loss : ZMod modulus → ℝ := fun value =>
    codegree value - cappedAtOne codegree value
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative codegree value
  have hLossSquare : ∀ value, loss value ^ 2 ≤ (majorant value - 1) ^ 2 := by
    intro value
    have hLossUpper := sub_cappedAtOne_le_abs_majorant_sub_one
      hCodegreeMajorized value
    have hSquare := (sq_le_sq₀ (hLossNonnegative value)
      (abs_nonneg (majorant value - 1))).2 hLossUpper
    simpa only [sq_abs] using hSquare
  have hCauchy : zmodAverage hModulus loss ^ 2 ≤
      zmodAverage hModulus (fun value => loss value ^ 2) := by
    letI : NeZero modulus := ⟨hModulus.ne'⟩
    have hCauchy' := typeAverage_mul_sq_le Fintype.card_pos loss (fun _ => 1)
    simpa only [zmodAverage, mul_one, one_pow, typeAverage_const, mul_one] using hCauchy'
  exact hCauchy.trans <| (zmodAverage_mono hModulus hLossSquare).trans hMajorantMeanSquare

lemma dualAP_nonnegative {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (hFunctions : ∀ index value, 0 ≤ functions index value) (value : ZMod modulus) :
    0 ≤ dualAP hModulus coordinate functions value := by
  apply zmodAverage_nonneg hModulus
  intro step
  exact Finset.prod_nonneg fun index _ => hFunctions index _

lemma dualAP_mono {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) {first second : Fin length → ZMod modulus → ℝ}
    (hFirstNonnegative : ∀ index value, 0 ≤ first index value)
    (hPointwise : ∀ index value, first index value ≤ second index value)
    (value : ZMod modulus) :
    dualAP hModulus coordinate first value ≤ dualAP hModulus coordinate second value := by
  apply zmodAverage_mono hModulus
  intro step
  apply Finset.prod_le_prod₀
  · intro index _
    exact hFirstNonnegative index _
  · intro index _
    exact hPointwise index _

theorem dualAP_cappedAtOne_meanLoss_sq_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hLinearForms : Submission.Pseudorandom.LinearFormsConditionWithin
      (apLinearFormsBudget length) error modulus
        (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (hFunctionsNonnegative : ∀ index value, 0 ≤ functions index value)
    (hFunctionsMajorized : ∀ index value, functions index value ≤ majorant value) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      dualAP (Fact.out : modulus.Prime).pos coordinate functions value -
        cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate functions) value) ^ 2 ≤
      3 * error := by
  apply cappedAtOne_meanLoss_sq_le (Fact.out : modulus.Prime).pos
  · intro value
    exact dualAP_mono (Fact.out : modulus.Prime).pos coordinate hFunctionsNonnegative
      hFunctionsMajorized value
  · exact dualAP_majorant_meanSquare_sub_one_le hLength hLengthModulus
      hLinearForms coordinate

end Submission.APDensificationCap
