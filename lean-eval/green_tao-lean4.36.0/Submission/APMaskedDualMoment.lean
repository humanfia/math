import Submission.APDensificationWeightedCap

noncomputable section

open scoped BigOperators

namespace Submission.APMaskedDualMoment

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDualMajorantMoment
open Submission.APDensificationCap

def maskedMajorant {length modulus : ℕ} (active : Finset (Fin length))
    (majorant : ZMod modulus → ℝ) (index : Fin length) (value : ZMod modulus) : ℝ :=
  if index ∈ active then majorant value else 1

noncomputable def maskedDualMomentForms {length copies : ℕ} (coordinate : Fin length)
    (active : Finset (Fin length)) (includeCentral : Bool) :
    Finset (DualMomentFamilyIndex length copies coordinate) := by
  classical
  exact Finset.univ.filter fun item =>
    match item with
    | none => includeCentral = true
    | some factor => factor.2.1 ∈ active

theorem selectedDualMoment_configurationAverage_close
    {length copies modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hCopies : copies ≤ 2)
    (hLengthModulus : length < modulus) {error : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length)
    (selected : Finset (DualMomentFamilyIndex length copies coordinate)) :
    |configurationAverage (Fact.out : modulus.Prime).pos (fun point =>
        ∏ item ∈ selected,
          majorant ((dualMomentForm coordinate item).evalMod point)) - 1| ≤ error := by
  let family := selectedDualMomentFamily coordinate selected
  have hAdmissible := (selectedDualMomentFamily_isAdmissibleWithin
    (Fact.out : modulus.Prime).pos hLength hLengthModulus coordinate selected).monoLinearForms
      (apBudget_dominates_dualMomentBudget hLength hCopies)
  have hEstimate := hLinearForms (copies + 1) selected.card family hAdmissible
  rw [show (fun point => ∏ item, majorant ((family item).evalMod point)) =
      (fun point => ∏ item ∈ selected,
        majorant ((dualMomentForm coordinate item).evalMod point)) by
    funext point
    exact finsetProduct_equivFin selected
      (fun item => majorant ((dualMomentForm coordinate item).evalMod point))] at hEstimate
  exact hEstimate

lemma maskedDualMoment_product_eval
    {length copies modulus : ℕ} (coordinate : Fin length)
    (active : Finset (Fin length)) (includeCentral : Bool)
    (majorant : ZMod modulus → ℝ) (first : ZMod modulus)
    (remaining : Fin copies → ZMod modulus) :
    (∏ factor ∈ maskedDualMomentForms coordinate active includeCentral,
      majorant ((dualMomentForm coordinate factor).evalMod (Fin.cons first remaining))) =
      (if includeCentral then majorant first else 1) *
        ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
          maskedMajorant active majorant index
            (first + apOffset coordinate index * remaining copy) := by
  rw [maskedDualMomentForms, Finset.prod_filter]
  simp only [Fintype.prod_option, Fintype.prod_prod_type,
    dualMomentForm_evalMod_none, dualMomentForm_evalMod_some]
  apply congrArg₂ (· * ·)
  · cases includeCentral <;> simp
  · apply Fintype.prod_congr
    intro copy
    exact (Finset.prod_subtype (Finset.univ.erase coordinate)
      (fun index => by simp)
      (fun index => maskedMajorant active majorant index
        (first + apOffset coordinate index * remaining copy))).symm

lemma maskedDualMoment_configurationAverage_eq
    {length copies modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (active : Finset (Fin length))
    (includeCentral : Bool) (majorant : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point : Fin (copies + 1) → ZMod modulus =>
        ∏ factor ∈ maskedDualMomentForms coordinate active includeCentral,
          majorant ((dualMomentForm coordinate factor).evalMod point)) =
      zmodAverage hModulus (fun value =>
        (if includeCentral then majorant value else 1) *
          dualAP hModulus coordinate (maskedMajorant active majorant) value ^ copies) := by
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [show (fun remaining =>
      ∏ factor ∈ maskedDualMomentForms coordinate active includeCentral,
        majorant ((dualMomentForm coordinate factor).evalMod
          (Fin.cons value remaining))) =
      (fun remaining => (if includeCentral then majorant value else 1) *
        ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
          maskedMajorant active majorant index
            (value + apOffset coordinate index * remaining copy)) by
    funext remaining
    exact maskedDualMoment_product_eval coordinate active includeCentral majorant value remaining]
  rw [configurationAverage_smul]
  simpa only [dualAP] using congrArg
    (fun result => (if includeCentral then majorant value else 1) * result)
    (configurationAverage_independentProduct (copies := copies) hModulus
      (fun step => ∏ index ∈ Finset.univ.erase coordinate,
        maskedMajorant active majorant index
          (value + apOffset coordinate index * step)))

theorem maskedDualAP_moment_close
    {length copies modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hCopies : copies ≤ 2)
    (hLengthModulus : length < modulus) {error : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length)) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
        dualAP (Fact.out : modulus.Prime).pos coordinate
          (maskedMajorant active majorant) value ^ copies) - 1| ≤ error := by
  have hSelected := selectedDualMoment_configurationAverage_close hLength hCopies
    hLengthModulus hLinearForms coordinate
      (maskedDualMomentForms coordinate active false)
  rw [maskedDualMoment_configurationAverage_eq] at hSelected
  simpa using hSelected

theorem maskedDualAP_weightedMoment_close
    {length copies modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hCopies : copies ≤ 2)
    (hLengthModulus : length < modulus) {error : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length)) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
        majorant value * dualAP (Fact.out : modulus.Prime).pos coordinate
          (maskedMajorant active majorant) value ^ copies) - 1| ≤ error := by
  have hSelected := selectedDualMoment_configurationAverage_close hLength hCopies
    hLengthModulus hLinearForms coordinate
      (maskedDualMomentForms coordinate active true)
  rw [maskedDualMoment_configurationAverage_eq] at hSelected
  simpa using hSelected

theorem maskedDualAP_meanSquare_sub_one_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length)) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (dualAP (Fact.out : modulus.Prime).pos coordinate
        (maskedMajorant active majorant) value - 1) ^ 2) ≤ 3 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let dual := dualAP hModulus coordinate (maskedMajorant active majorant)
  have hFirst := maskedDualAP_moment_close hLength (show 1 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate active
  have hSecond := maskedDualAP_moment_close hLength (show 2 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate active
  have hFirstLower : 1 - error ≤ zmodAverage hModulus dual := by
    have hLower := (abs_le.mp hFirst).1
    simp only [pow_one] at hLower
    dsimp only [dual, hModulus]
    linarith
  have hSecondUpper : zmodAverage hModulus (fun value => dual value ^ 2) ≤ 1 + error := by
    have hUpper := (abs_le.mp hSecond).2
    dsimp only [dual, hModulus]
    linarith
  rw [show (fun value => (dual value - 1) ^ 2) =
      (fun value => dual value ^ 2 - 2 * dual value + 1) by
    funext value
    ring]
  rw [zmodAverage_add, zmodAverage_sub, zmodAverage_const]
  rw [show zmodAverage hModulus (fun value => 2 * dual value) =
      2 * zmodAverage hModulus dual by rw [zmodAverage_smul]]
  linarith

theorem maskedDualAP_weightedMeanSquare_sub_one_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length)) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      majorant value * (dualAP (Fact.out : modulus.Prime).pos coordinate
        (maskedMajorant active majorant) value - 1) ^ 2) ≤ 4 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let dual := dualAP hModulus coordinate (maskedMajorant active majorant)
  have hZero := maskedDualAP_weightedMoment_close hLength (show 0 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate active
  have hFirst := maskedDualAP_weightedMoment_close hLength (show 1 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate active
  have hSecond := maskedDualAP_weightedMoment_close hLength (show 2 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate active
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

theorem maskedDualAP_cappedAtOne_envelopeMeanLoss_sq_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length))
    (functions : Fin length → ZMod modulus → ℝ)
    (hFunctionsNonnegative : ∀ index value, 0 ≤ functions index value)
    (hFunctionsMajorized : ∀ index value,
      functions index value ≤ maskedMajorant active majorant index value) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (majorant value + 1) *
        (dualAP (Fact.out : modulus.Prime).pos coordinate functions value -
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate functions) value)) ^ 2 ≤
      21 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let codegree := dualAP hModulus coordinate functions
  let dualMajorant := dualAP hModulus coordinate (maskedMajorant active majorant)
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
    have hMoment := maskedDualAP_weightedMoment_close hLength
      (show 0 ≤ 2 by omega) hLengthModulus hLinearForms coordinate active
    have hUpper := (abs_le.mp hMoment).2
    simp only [pow_zero, mul_one] at hUpper
    linarith
  have hEnvelopeMeanUpper :
      zmodAverage hModulus (fun value => majorant value + 1) ≤ 3 := by
    rw [zmodAverage_add, zmodAverage_const]
    linarith
  have hWeightedDualSquare : zmodAverage hModulus (fun value =>
      majorant value * (dualMajorant value - 1) ^ 2) ≤ 4 * error := by
    exact maskedDualAP_weightedMeanSquare_sub_one_le hLength hLengthModulus
      hLinearForms coordinate active
  have hDualSquare : zmodAverage hModulus (fun value =>
      (dualMajorant value - 1) ^ 2) ≤ 3 * error := by
    exact maskedDualAP_meanSquare_sub_one_le hLength hLengthModulus
      hLinearForms coordinate active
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

end Submission.APMaskedDualMoment
