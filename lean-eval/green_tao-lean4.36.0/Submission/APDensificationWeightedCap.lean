import Submission.APDensificationCap

open scoped BigOperators

namespace Submission.APDensificationWeightedCap

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.CubeProductControl
open Submission.APLinearFormsBudget
open Submission.APDualMajorantMoment
open Submission.APDensificationCap

noncomputable def dualMomentFullFamily
    {length copies : ℕ} (coordinate : Fin length) :
    Fin (Fintype.card (DualMomentFamilyIndex length copies coordinate)) →
      Submission.LinearForms.AffineForm (copies + 1) :=
  restrictedFamily (dualMomentForm coordinate) Finset.univ

lemma dualMomentFullFamily_admissibleWithin
    {length copies modulus : ℕ} (hLength : 2 ≤ length)
    (hCopies : copies ≤ 2) (hModulus : 0 < modulus)
    (hLengthModulus : length < modulus) (coordinate : Fin length) :
    IsAdmissibleFamilyWithin (apLinearFormsBudget length) modulus
      (dualMomentFullFamily (copies := copies) coordinate) := by
  let family : DualMomentFamilyIndex length copies coordinate →
      Submission.LinearForms.AffineForm (copies + 1) :=
    dualMomentForm coordinate
  have hAdmissible := dualMomentForm_admissibleMod (copies := copies)
    hModulus hLengthModulus coordinate
  apply restrictedFamily_isAdmissibleWithin family Finset.univ
  · exact (show copies + 1 ≤ (dualMomentBudget length copies).variableCount by rfl) |>.trans
      (apBudget_dominates_dualMomentBudget hLength hCopies).variableCount
  · exact (dualMomentFamily_card_le length copies coordinate).trans
      (apBudget_dominates_dualMomentBudget hLength hCopies).formCount
  · intro factor
    simpa [apLinearFormsBudget] using
      (dualMomentForm_coefficientsBounded hLength coordinate factor)
  · exact hAdmissible.1
  · exact hAdmissible.2

lemma dualMomentFullFamily_product
    {length copies modulus : ℕ} (coordinate : Fin length)
    (majorant : ZMod modulus → ℝ) (point : Fin (copies + 1) → ZMod modulus) :
    (∏ item : Fin (Fintype.card (DualMomentFamilyIndex length copies coordinate)),
        majorant (((dualMomentFullFamily coordinate) item).evalMod point)) =
      ∏ factor : DualMomentFamilyIndex length copies coordinate,
        majorant ((dualMomentForm coordinate factor).evalMod point) := by
  change (∏ item : Fin (Fintype.card (DualMomentFamilyIndex length copies coordinate)),
      majorant ((dualMomentForm coordinate
        ((Finset.univ : Finset (DualMomentFamilyIndex length copies coordinate)).equivFin.symm
          item).1).evalMod point)) =
    ∏ factor ∈ (Finset.univ : Finset (DualMomentFamilyIndex length copies coordinate)),
      majorant ((dualMomentForm coordinate factor).evalMod point)
  exact finsetProduct_equivFin (Finset.univ :
      Finset (DualMomentFamilyIndex length copies coordinate))
      (fun factor => majorant ((dualMomentForm coordinate factor).evalMod point))

lemma dualMomentFull_product_eval {length copies modulus : ℕ}
    (coordinate : Fin length) (majorant : ZMod modulus → ℝ)
    (first : ZMod modulus) (remaining : Fin copies → ZMod modulus) :
    (∏ factor : DualMomentFamilyIndex length copies coordinate,
      majorant ((dualMomentForm coordinate factor).evalMod (Fin.cons first remaining))) =
      majorant first * ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
        majorant (first + apOffset coordinate index * remaining copy) := by
  rw [Fintype.prod_option]
  simp only [dualMomentForm_evalMod_none]
  rw [dualMoment_product_eval]

lemma dualMomentFull_configurationAverage_eq
    {length copies modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (majorant : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point : Fin (copies + 1) → ZMod modulus =>
        ∏ factor : DualMomentFamilyIndex length copies coordinate,
          majorant ((dualMomentForm coordinate factor).evalMod point)) =
      zmodAverage hModulus (fun value =>
        majorant value * dualAP hModulus coordinate (fun _ => majorant) value ^ copies) := by
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [show (fun remaining =>
      ∏ factor : DualMomentFamilyIndex length copies coordinate,
        majorant ((dualMomentForm coordinate factor).evalMod
          (Fin.cons value remaining))) =
      (fun remaining => majorant value * ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
        majorant (value + apOffset coordinate index * remaining copy)) by
    funext remaining
    exact dualMomentFull_product_eval coordinate majorant value remaining]
  rw [configurationAverage_smul]
  simpa only [dualAP] using congrArg (fun result => majorant value * result)
    (configurationAverage_independentProduct (copies := copies) hModulus
      (fun step => ∏ index ∈ Finset.univ.erase coordinate,
        majorant (value + apOffset coordinate index * step)))

theorem dualAP_majorant_weightedMoment_close
    {length copies modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hCopies : copies ≤ 2)
    (hLengthModulus : length < modulus) {error : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
        majorant value * dualAP (Fact.out : modulus.Prime).pos coordinate
          (fun _ => majorant) value ^ copies) - 1| ≤ error := by
  let family := dualMomentFullFamily (copies := copies) coordinate
  have hEstimate := hLinearForms (copies + 1)
    (Fintype.card (DualMomentFamilyIndex length copies coordinate)) family
    (dualMomentFullFamily_admissibleWithin hLength hCopies
      (Fact.out : modulus.Prime).pos hLengthModulus coordinate)
  rw [show (fun point => ∏ item,
      majorant ((family item).evalMod point)) =
      (fun point => ∏ factor : DualMomentFamilyIndex length copies coordinate,
        majorant ((dualMomentForm coordinate factor).evalMod point)) by
    funext point
    exact dualMomentFullFamily_product coordinate majorant point] at hEstimate
  rwa [dualMomentFull_configurationAverage_eq] at hEstimate

theorem dualAP_majorant_weightedMeanSquare_sub_one_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      majorant value * (dualAP (Fact.out : modulus.Prime).pos coordinate
        (fun _ => majorant) value - 1) ^ 2) ≤ 4 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let dual := dualAP hModulus coordinate (fun _ => majorant)
  have hZero := dualAP_majorant_weightedMoment_close hLength (show 0 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate
  have hFirst := dualAP_majorant_weightedMoment_close hLength (show 1 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate
  have hSecond := dualAP_majorant_weightedMoment_close hLength (show 2 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate
  have hZeroUpper : zmodAverage hModulus majorant ≤ 1 + error := by
    have hUpper := (abs_le.mp hZero).2
    simp only [pow_zero, mul_one] at hUpper
    linarith
  have hFirstLower : 1 - error ≤
      zmodAverage hModulus (fun value => majorant value * dual value) := by
    have hLower := (abs_le.mp hFirst).1
    simp only [pow_one] at hLower
    dsimp only [dual, hModulus]
    linarith
  have hSecondUpper :
      zmodAverage hModulus (fun value => majorant value * dual value ^ 2) ≤ 1 + error := by
    have hUpper := (abs_le.mp hSecond).2
    dsimp only [dual, hModulus]
    linarith
  rw [show (fun value => majorant value * (dual value - 1) ^ 2) =
      (fun value => majorant value * dual value ^ 2 -
        2 * (majorant value * dual value) + majorant value) by
    funext value
    ring]
  rw [zmodAverage_add, zmodAverage_sub]
  rw [show zmodAverage hModulus (fun value => 2 * (majorant value * dual value)) =
      2 * zmodAverage hModulus (fun value => majorant value * dual value) by
    rw [zmodAverage_smul]]
  linarith

theorem dualAP_cappedAtOne_envelopeMeanLoss_sq_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (hFunctionsNonnegative : ∀ index value, 0 ≤ functions index value)
    (hFunctionsMajorized : ∀ index value, functions index value ≤ majorant value) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (majorant value + 1) *
        (dualAP (Fact.out : modulus.Prime).pos coordinate functions value -
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate functions) value)) ^ 2 ≤
      21 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let codegree := dualAP hModulus coordinate functions
  let dualMajorant := dualAP hModulus coordinate (fun _ => majorant)
  let loss : ZMod modulus → ℝ := fun value =>
    codegree value - cappedAtOne codegree value
  have hCodegreeMajorized : ∀ value, codegree value ≤ dualMajorant value := by
    intro value
    exact dualAP_mono hModulus coordinate hFunctionsNonnegative hFunctionsMajorized value
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative codegree value
  have hLossSquare : ∀ value, loss value ^ 2 ≤ (dualMajorant value - 1) ^ 2 := by
    intro value
    have hUpper := sub_cappedAtOne_le_abs_majorant_sub_one hCodegreeMajorized value
    have hSquare := (sq_le_sq₀ (hLossNonnegative value)
      (abs_nonneg (dualMajorant value - 1))).2 hUpper
    simpa only [sq_abs] using hSquare
  have hMajorantMeanUpper : zmodAverage hModulus majorant ≤ 2 := by
    have hMoment := dualAP_majorant_weightedMoment_close hLength
      (show 0 ≤ 2 by omega) hLengthModulus hLinearForms coordinate
    have hUpper := (abs_le.mp hMoment).2
    simp only [pow_zero, mul_one] at hUpper
    linarith
  have hEnvelopeMeanUpper :
      zmodAverage hModulus (fun value => majorant value + 1) ≤ 3 := by
    rw [zmodAverage_add, zmodAverage_const]
    linarith
  have hWeightedDualSquare : zmodAverage hModulus (fun value =>
      majorant value * (dualMajorant value - 1) ^ 2) ≤ 4 * error := by
    exact dualAP_majorant_weightedMeanSquare_sub_one_le hLength hLengthModulus
      hLinearForms coordinate
  have hDualSquare : zmodAverage hModulus (fun value =>
      (dualMajorant value - 1) ^ 2) ≤ 3 * error := by
    exact dualAP_majorant_meanSquare_sub_one_le hLength hLengthModulus
      hLinearForms coordinate
  have hEnvelopeLossSquare : zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value ^ 2) ≤ 7 * error := by
    calc
      zmodAverage hModulus (fun value => (majorant value + 1) * loss value ^ 2) ≤
          zmodAverage hModulus (fun value =>
            (majorant value + 1) * (dualMajorant value - 1) ^ 2) := by
        apply zmodAverage_mono hModulus
        intro value
        exact mul_le_mul_of_nonneg_left (hLossSquare value)
          (by linarith [hMajorantNonnegative value])
      _ = zmodAverage hModulus (fun value =>
            majorant value * (dualMajorant value - 1) ^ 2) +
          zmodAverage hModulus (fun value => (dualMajorant value - 1) ^ 2) := by
        rw [← zmodAverage_add]
        apply congrArg (zmodAverage hModulus)
        funext value
        ring
      _ ≤ 7 * error := by linarith
  have hCauchy : zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value) ^ 2 ≤
      zmodAverage hModulus (fun value => majorant value + 1) *
        zmodAverage hModulus (fun value =>
          (majorant value + 1) * loss value ^ 2) := by
    letI : NeZero modulus := ⟨hModulus.ne'⟩
    exact typeAverage_weighted_mul_sq_le Fintype.card_pos
      (fun value => majorant value + 1) (fun value => majorant value + 1) loss
      (fun value => by linarith [hMajorantNonnegative value])
      (fun value => by rw [abs_of_nonneg (by linarith [hMajorantNonnegative value])])
  have hEnvelopeLossSquareNonnegative : 0 ≤ zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value ^ 2) := by
    apply zmodAverage_nonneg hModulus
    intro value
    exact mul_nonneg (by linarith [hMajorantNonnegative value]) (sq_nonneg _)
  dsimp only [loss, codegree, dualMajorant, hModulus] at hCauchy ⊢
  exact hCauchy.trans <| (mul_le_mul hEnvelopeMeanUpper hEnvelopeLossSquare
    hEnvelopeLossSquareNonnegative (by norm_num)).trans_eq (by ring)

end Submission.APDensificationWeightedCap
