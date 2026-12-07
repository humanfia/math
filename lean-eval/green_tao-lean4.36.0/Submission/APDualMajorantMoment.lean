import Submission.APBoundedCut
import Submission.APLinearFormsEstimate

open scoped BigOperators

namespace Submission.APDualMajorantMoment

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.CubeProductControl
open Submission.APLinearFormsBudget

lemma apBudget_dominates_dualMomentBudget {length copies : ℕ}
    (hLength : 2 ≤ length) (hCopies : copies ≤ 2) :
    (apLinearFormsBudget length).LinearFormsDominates
      (dualMomentBudget length copies) := by
  constructor
  · simp only [apLinearFormsBudget, dualMomentBudget]
    omega
  · simp only [apLinearFormsBudget, dualMomentBudget]
    have hPower : 4 ≤ 2 ^ length := by
      have hPower' := Nat.pow_le_pow_right (n := 2) (by omega) hLength
      norm_num at hPower' ⊢
      exact hPower'
    have hCopyForms : copies * length + 1 ≤ 2 * length + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right length hCopies) 1
    have hTwoForms : 2 * length + 1 ≤ length * 4 := by omega
    exact hCopyForms.trans (hTwoForms.trans (Nat.mul_le_mul_left length hPower))
  · simp [apLinearFormsBudget, dualMomentBudget]

noncomputable def dualMomentSelectedFamily
    {length copies : ℕ} (coordinate : Fin length) :
    Fin (Fintype.card (DualMomentIndex length copies coordinate)) →
      Submission.LinearForms.AffineForm (copies + 1) :=
  restrictedFamily
    (fun factor : DualMomentIndex length copies coordinate =>
      dualMomentForm coordinate (some factor)) Finset.univ

lemma dualMomentSelectedFamily_admissibleWithin
    {length copies modulus : ℕ} (hLength : 2 ≤ length)
    (hCopies : copies ≤ 2) (hModulus : 0 < modulus)
    (hLengthModulus : length < modulus) (coordinate : Fin length) :
    IsAdmissibleFamilyWithin (apLinearFormsBudget length) modulus
      (dualMomentSelectedFamily (copies := copies) coordinate) := by
  let family : DualMomentIndex length copies coordinate →
      Submission.LinearForms.AffineForm (copies + 1) :=
    fun factor => dualMomentForm coordinate (some factor)
  have hAdmissible := dualMomentForm_admissibleMod (copies := copies)
    hModulus hLengthModulus coordinate
  apply restrictedFamily_isAdmissibleWithin family Finset.univ
  · exact (show copies + 1 ≤ (dualMomentBudget length copies).variableCount by rfl) |>.trans
      (apBudget_dominates_dualMomentBudget hLength hCopies).variableCount
  · calc
      Fintype.card (DualMomentIndex length copies coordinate) ≤
          Fintype.card (DualMomentFamilyIndex length copies coordinate) := by
        simp only [DualMomentFamilyIndex, Fintype.card_option]
        omega
      _ ≤ (dualMomentBudget length copies).formCount :=
        dualMomentFamily_card_le length copies coordinate
      _ ≤ (apLinearFormsBudget length).formCount :=
        (apBudget_dominates_dualMomentBudget hLength hCopies).formCount
  · intro factor
    simpa [apLinearFormsBudget] using
      (dualMomentForm_coefficientsBounded hLength coordinate (some factor))
  · intro factor
    exact hAdmissible.1 (some factor)
  · intro first second hDifferent
    exact hAdmissible.2 (some first) (some second) fun hEqual =>
      hDifferent (Option.some.inj hEqual)

lemma dualMomentSelectedFamily_product
    {length copies modulus : ℕ} (coordinate : Fin length)
    (majorant : ZMod modulus → ℝ) (point : Fin (copies + 1) → ZMod modulus) :
    (∏ item : Fin (Fintype.card (DualMomentIndex length copies coordinate)),
        majorant (((dualMomentSelectedFamily coordinate) item).evalMod point)) =
      ∏ factor : DualMomentIndex length copies coordinate,
        majorant ((dualMomentForm coordinate (some factor)).evalMod point) := by
  change (∏ item : Fin (Fintype.card (DualMomentIndex length copies coordinate)),
      majorant ((dualMomentForm coordinate
        (some ((Finset.univ : Finset (DualMomentIndex length copies coordinate)).equivFin.symm
          item).1)).evalMod point)) =
    ∏ factor ∈ (Finset.univ : Finset (DualMomentIndex length copies coordinate)),
      majorant ((dualMomentForm coordinate (some factor)).evalMod point)
  exact finsetProduct_equivFin (Finset.univ :
      Finset (DualMomentIndex length copies coordinate))
      (fun factor => majorant ((dualMomentForm coordinate (some factor)).evalMod point))

lemma dualMoment_product_eval {length copies modulus : ℕ}
    (coordinate : Fin length) (majorant : ZMod modulus → ℝ)
    (first : ZMod modulus) (remaining : Fin copies → ZMod modulus) :
    (∏ factor : DualMomentIndex length copies coordinate,
      majorant ((dualMomentForm coordinate (some factor)).evalMod
        (Fin.cons first remaining))) =
      ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
        majorant (first + apOffset coordinate index * remaining copy) := by
  rw [Fintype.prod_prod_type]
  simp only [dualMomentForm_evalMod_some]
  apply Fintype.prod_congr
  intro copy
  exact (Finset.prod_subtype (Finset.univ.erase coordinate)
    (fun index => by simp)
    (fun index => majorant (first + apOffset coordinate index * remaining copy))).symm

lemma dualMoment_configurationAverage_eq
    {length copies modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (majorant : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point =>
        ∏ factor : DualMomentIndex length copies coordinate,
          majorant ((dualMomentForm coordinate (some factor)).evalMod point)) =
      zmodAverage hModulus (fun value =>
        dualAP hModulus coordinate (fun _ => majorant) value ^ copies) := by
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [show (fun remaining =>
      ∏ factor : DualMomentIndex length copies coordinate,
        majorant ((dualMomentForm coordinate (some factor)).evalMod
          (Fin.cons value remaining))) =
      (fun remaining => ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
        majorant (value + apOffset coordinate index * remaining copy)) by
    funext remaining
    exact dualMoment_product_eval coordinate majorant value remaining]
  simpa only [dualAP] using
    (configurationAverage_independentProduct (copies := copies) hModulus
      (fun step => ∏ index ∈ Finset.univ.erase coordinate,
        majorant (value + apOffset coordinate index * step)))

theorem dualAP_majorant_moment_close
    {length copies modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hCopies : copies ≤ 2)
    (hLengthModulus : length < modulus) {error : ℝ}
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
        dualAP (Fact.out : modulus.Prime).pos coordinate
          (fun _ => majorant) value ^ copies) - 1| ≤ error := by
  let family := dualMomentSelectedFamily (copies := copies) coordinate
  have hEstimate := hLinearForms (copies + 1)
    (Fintype.card (DualMomentIndex length copies coordinate)) family
    (dualMomentSelectedFamily_admissibleWithin hLength hCopies
      (Fact.out : modulus.Prime).pos hLengthModulus coordinate)
  rw [show (fun point => ∏ item,
      majorant ((family item).evalMod point)) =
      (fun point => ∏ factor : DualMomentIndex length copies coordinate,
        majorant ((dualMomentForm coordinate (some factor)).evalMod point)) by
    funext point
    exact dualMomentSelectedFamily_product coordinate majorant point] at hEstimate
  rwa [dualMoment_configurationAverage_eq] at hEstimate

theorem dualAP_majorant_meanSquare_sub_one_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (dualAP (Fact.out : modulus.Prime).pos coordinate
        (fun _ => majorant) value - 1) ^ 2) ≤ 3 * error := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let dual := dualAP hModulus coordinate (fun _ => majorant)
  have hFirst := dualAP_majorant_moment_close hLength (show 1 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate
  have hSecond := dualAP_majorant_moment_close hLength (show 2 ≤ 2 by omega)
    hLengthModulus hLinearForms coordinate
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

end Submission.APDualMajorantMoment
