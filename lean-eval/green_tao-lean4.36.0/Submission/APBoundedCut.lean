import Submission.APSimplex
import Submission.APLinearFormsAdmissible
import Submission.CutConvolutionClosure

noncomputable section

open scoped BigOperators

namespace Submission.APBoundedCut

open Submission.FiniteAverage
open Submission.LinearForms
open Submission.LinearForms.AffineForm
open Submission.APLinearFormsAdmissible
open Submission.Transference
open Submission.CutConvolution
open Submission.CutConvolutionClosure

lemma evalMod_insertNth {arity modulus : ℕ} (form : AffineForm (arity + 1))
    (coordinate : Fin (arity + 1)) (value : ZMod modulus)
    (rest : Fin arity → ZMod modulus) :
    form.evalMod (coordinate.insertNth value rest) =
      (form.coefficient coordinate : ZMod modulus) * value +
        (form.constant + ∑ index,
          (form.coefficient (coordinate.succAbove index) : ZMod modulus) * rest index) := by
  unfold AffineForm.evalMod
  rw [Fin.sum_univ_succAbove _ coordinate]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

def splitCoordinateEquiv {arity modulus : ℕ} (coordinate : Fin (arity + 1)) :
    (Fin (arity + 1) → ZMod modulus) ≃
      (Fin arity → ZMod modulus) × ZMod modulus where
  toFun point :=
    let split := (Fin.insertNthEquiv
      (fun _ : Fin (arity + 1) => ZMod modulus) coordinate).symm point
    (split.2, split.1)
  invFun data := coordinate.insertNth data.2 data.1
  left_inv point := by
    exact (Fin.insertNthEquiv
      (fun _ : Fin (arity + 1) => ZMod modulus) coordinate).apply_symm_apply point
  right_inv data := by
    simp

theorem configurationAverage_comp_evalMod
    {arity modulus : ℕ} [Fact modulus.Prime]
    (hModulus : 0 < modulus) (form : AffineForm arity)
    (hForm : HasNonzeroLinearPartMod (N := modulus) form)
    (function : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point => function (form.evalMod point)) =
      zmodAverage hModulus function := by
  obtain ⟨coordinate, hCoefficient⟩ := hForm
  cases arity with
  | zero => exact Fin.elim0 coordinate
  | succ predecessor =>
      let split := splitCoordinateEquiv (modulus := modulus) coordinate
      let constant : (Fin predecessor → ZMod modulus) → ZMod modulus := fun rest =>
        form.constant + ∑ index,
          (form.coefficient (coordinate.succAbove index) : ZMod modulus) * rest index
      have hSplit : (fun point : Fin (predecessor + 1) → ZMod modulus =>
          function (form.evalMod point)) =
          fun point => function
            ((form.coefficient coordinate : ZMod modulus) * (split point).2 +
              constant (split point).1) := by
        funext point
        have hPoint : coordinate.insertNth (split point).2 (split point).1 = point := by
          exact split.symm_apply_apply point
        calc
          function (form.evalMod point) =
              function (form.evalMod
                (coordinate.insertNth (split point).2 (split point).1)) :=
            congrArg (fun candidate => function (form.evalMod candidate)) hPoint.symm
          _ = function
              ((form.coefficient coordinate : ZMod modulus) * (split point).2 +
                constant (split point).1) :=
            congrArg function
              (evalMod_insertNth form coordinate (split point).2 (split point).1)
      rw [hSplit]
      calc
        configurationAverage hModulus (fun point => function
            ((form.coefficient coordinate : ZMod modulus) * (split point).2 +
              constant (split point).1)) =
            typeAverage Fintype.card_pos (fun value : Fin predecessor → ZMod modulus =>
              zmodAverage hModulus (fun scalar => function
                ((form.coefficient coordinate : ZMod modulus) * scalar +
                  constant value))) := by
          simpa only [zmodAverage] using
            (configurationAverage_fubini hModulus Fintype.card_pos Fintype.card_pos split
              (fun value scalar => function
                ((form.coefficient coordinate : ZMod modulus) * scalar + constant value)))
        _ = typeAverage Fintype.card_pos (fun _ : Fin predecessor → ZMod modulus =>
              zmodAverage hModulus function) := by
          apply congrArg (typeAverage Fintype.card_pos)
          funext value
          calc
            zmodAverage hModulus (fun scalar => function
                ((form.coefficient coordinate : ZMod modulus) * scalar + constant value)) =
                zmodAverage hModulus (fun scalar => function (scalar + constant value)) := by
              exact zmodAverage_nonzero_scale hModulus
                (form.coefficient coordinate : ZMod modulus) hCoefficient
                (fun scalar => function (scalar + constant value))
            _ = zmodAverage hModulus function :=
              zmodAverage_translate hModulus (constant value) function
        _ = zmodAverage hModulus function := typeAverage_const _ _

def zmodAffineForm {arity modulus : ℕ} (constant : ZMod modulus)
    (coefficient : Fin arity → ZMod modulus) : AffineForm arity where
  constant := constant.cast
  coefficient index := (coefficient index).cast

@[simp] lemma zmodAffineForm_evalMod {arity modulus : ℕ}
    (constant : ZMod modulus) (coefficient : Fin arity → ZMod modulus)
    (point : Fin arity → ZMod modulus) :
    (zmodAffineForm constant coefficient).evalMod point =
      constant + ∑ index, coefficient index * point index := by
  simp [zmodAffineForm, AffineForm.evalMod]

theorem configurationAverage_comp_zmodAffine
    {arity modulus : ℕ} [Fact modulus.Prime]
    (hModulus : 0 < modulus) (constant : ZMod modulus)
    (coefficient : Fin arity → ZMod modulus)
    (coordinate : Fin arity) (hCoefficient : coefficient coordinate ≠ 0)
    (function : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point =>
        function (constant + ∑ index, coefficient index * point index)) =
      zmodAverage hModulus function := by
  simpa only [zmodAffineForm_evalMod] using
    (configurationAverage_comp_evalMod hModulus
      (zmodAffineForm constant coefficient)
      ⟨coordinate, by simpa [zmodAffineForm, ZMod.intCast_zmod_cast] using hCoefficient⟩
      function)

def otherIndex {rank : ℕ} (central : Fin (rank + 2))
    (position : Fin (rank + 1)) : Fin (rank + 2) :=
  central.succAbove position

noncomputable def otherIndexEquiv {rank : ℕ} (central : Fin (rank + 2)) :
    Fin (rank + 1) ≃ {index : Fin (rank + 2) // index ≠ central} where
  toFun position := ⟨otherIndex central position, Fin.succAbove_ne central position⟩
  invFun index := Classical.choose (Fin.exists_succAbove_eq index.property)
  left_inv position := by
    apply Fin.succAbove_right_injective (p := central)
    exact Classical.choose_spec (Fin.exists_succAbove_eq
      (Fin.succAbove_ne central position))
  right_inv index := by
    apply Subtype.ext
    exact Classical.choose_spec (Fin.exists_succAbove_eq index.property)

def apDifference {rank modulus : ℕ} (central : Fin (rank + 2))
    (position : Fin (rank + 1)) : ZMod modulus :=
  (otherIndex central position).val - central.val

lemma apDifference_eq_apOffset {rank modulus : ℕ} (central : Fin (rank + 2))
    (position : Fin (rank + 1)) :
    apDifference (modulus := modulus) central position =
      apOffset central (otherIndex central position) := by
  simp [apDifference, apOffset, apOffsetInt]

lemma apDifference_ne_zero {rank modulus : ℕ}
    (hLengthModulus : rank + 2 < modulus) (central : Fin (rank + 2))
    (position : Fin (rank + 1)) :
    apDifference (modulus := modulus) central position ≠ 0 := by
  have hIndex : otherIndex central position ≠ central :=
    Fin.succAbove_ne central position
  simpa only [apDifference, Int.cast_sub, Int.cast_natCast] using
    intCast_fin_sub_ne_zero hIndex hLengthModulus

lemma apDifference_injective {rank modulus : ℕ}
    (hLengthModulus : rank + 2 < modulus) (central : Fin (rank + 2)) :
    Function.Injective (apDifference (modulus := modulus) central) := by
  intro first second hEqual
  apply Fin.succAbove_right_injective (p := central)
  by_contra hIndex
  have hNonzero := intCast_fin_sub_ne_zero hIndex hLengthModulus
  apply hNonzero
  calc
    ((((otherIndex central first).val : ℤ) -
        (otherIndex central second).val : ℤ) : ZMod modulus) =
        apDifference central first - apDifference central second := by
      simp only [apDifference, Int.cast_sub, Int.cast_natCast]
      ring
    _ = 0 := sub_eq_zero.mpr hEqual

def simplexFiberStep {rank modulus : ℕ} (central : Fin (rank + 2))
    (point : Fin (rank + 1) → ZMod modulus) : ZMod modulus :=
  -∑ position, (apDifference central position)⁻¹ * point position

def simplexCutArgument {rank modulus : ℕ} (central : Fin (rank + 2))
    (position : Fin (rank + 1)) (point : Fin rank → ZMod modulus) : ZMod modulus :=
  ∑ other,
    (1 - apDifference central position *
      (apDifference central (position.succAbove other))⁻¹) * point other

def simplexCutFactors {rank modulus : ℕ} (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ) :
    CutFactorFamily rank modulus :=
  fun position point =>
    functions (otherIndex central position) (simplexCutArgument central position point)

lemma simplexCutArgument_deletePoint {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus) (central : Fin (rank + 2))
    (position : Fin (rank + 1)) (point : Fin (rank + 1) → ZMod modulus) :
    simplexCutArgument central position (deletePoint position point) =
      (∑ other, point other) +
        apDifference central position * simplexFiberStep central point := by
  have hDifference := apDifference_ne_zero hLengthModulus central position
  simp only [simplexCutArgument, deletePoint, simplexFiberStep]
  rw [Fin.sum_univ_succAbove (fun other => point other) position]
  rw [Fin.sum_univ_succAbove
    (fun other => (apDifference central other)⁻¹ * point other) position]
  have hCentral : apDifference central position *
      -((apDifference central position)⁻¹ * point position +
        ∑ other, (apDifference central (position.succAbove other))⁻¹ *
          point (position.succAbove other)) =
      -point position - apDifference central position *
        ∑ other, (apDifference central (position.succAbove other))⁻¹ *
          point (position.succAbove other) := by
    have hCancel : apDifference (modulus := modulus) central position *
        (apDifference (modulus := modulus) central position)⁻¹ =
          (1 : ZMod modulus) := by
      exact mul_inv_cancel₀
        (a := apDifference (modulus := modulus) central position) hDifference
    rw [mul_neg, mul_add, ← mul_assoc, hCancel]
    ring
  rw [hCentral]
  simp_rw [sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  ring

lemma simplexCutFactors_mem {rank modulus : ℕ}
    (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ)
    (hFunctions : ∀ index value, functions index value ∈ Set.Icc 0 1) :
    simplexCutFactors central functions ∈ cutFactorBox rank modulus := by
  intro position point
  exact hFunctions (otherIndex central position) (simplexCutArgument central position point)

def simplexFiberStepConstant {rank modulus : ℕ} (central : Fin (rank + 2))
    (value : ZMod modulus) : ZMod modulus :=
  -(apDifference central (Fin.last rank))⁻¹ * value

def simplexFiberStepCoefficient {rank modulus : ℕ} (central : Fin (rank + 2))
    (coordinate : Fin rank) : ZMod modulus :=
  (apDifference central (Fin.last rank))⁻¹ -
    (apDifference central coordinate.castSucc)⁻¹

lemma simplexFiberStep_sumFiberPoint {rank modulus : ℕ}
    (central : Fin (rank + 2)) (value : ZMod modulus)
    (free : Fin rank → ZMod modulus) :
    simplexFiberStep central (sumFiberPoint value free) =
      simplexFiberStepConstant central value +
        ∑ coordinate, simplexFiberStepCoefficient central coordinate * free coordinate := by
  simp only [simplexFiberStep, simplexFiberStepConstant, simplexFiberStepCoefficient]
  rw [Fin.sum_univ_castSucc]
  simp only [sumFiberPoint_castSucc, sumFiberPoint_last, mul_sub,
    Finset.mul_sum, neg_add_rev, neg_sub]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  ring

lemma simplexFiberStepCoefficient_ne_zero {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    (central : Fin (rank + 2)) :
    simplexFiberStepCoefficient (modulus := modulus) central ⟨0, hRank⟩ ≠ 0 := by
  let first : Fin (rank + 1) := (⟨0, hRank⟩ : Fin rank).castSucc
  let last : Fin (rank + 1) := Fin.last rank
  have hPositions : first ≠ last := by
    intro hEqual
    have hValues := congrArg Fin.val hEqual
    simp only [first, last, Fin.val_castSucc, Fin.val_last] at hValues
    omega
  have hDifferences : apDifference (modulus := modulus) central first ≠
      apDifference central last := by
    intro hEqual
    exact hPositions (apDifference_injective hLengthModulus central hEqual)
  intro hZero
  have hInverse : (apDifference (modulus := modulus) central last)⁻¹ =
      (apDifference central first)⁻¹ := by
    exact sub_eq_zero.mp hZero
  exact hDifferences (inv_inj.mp hInverse).symm

theorem configurationAverage_comp_simplexFiberStep
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    (central : Fin (rank + 2)) (value : ZMod modulus)
    (function : ZMod modulus → ℝ) :
    configurationAverage (Fact.out : modulus.Prime).pos (fun free =>
        function (simplexFiberStep central (sumFiberPoint value free))) =
      zmodAverage (Fact.out : modulus.Prime).pos function := by
  simp_rw [simplexFiberStep_sumFiberPoint]
  exact configurationAverage_comp_zmodAffine (Fact.out : modulus.Prime).pos
    (simplexFiberStepConstant central value) (simplexFiberStepCoefficient central)
    ⟨0, hRank⟩ (simplexFiberStepCoefficient_ne_zero hRank hLengthModulus central)
    function

noncomputable def apDual {rank modulus : ℕ} (hModulus : 0 < modulus)
    (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ) : ZMod modulus → ℝ :=
  fun value => zmodAverage hModulus fun step =>
    ∏ position, functions (otherIndex central position)
      (value + apDifference central position * step)

theorem apDual_eq_dualAP {rank modulus : ℕ} (hModulus : 0 < modulus)
    (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ) :
    apDual hModulus central functions = dualAP hModulus central functions := by
  funext value
  unfold apDual dualAP
  apply congrArg (zmodAverage hModulus)
  funext step
  let factor : Fin (rank + 2) → ℝ := fun index =>
    functions index (value + apOffset central index * step)
  calc
    (∏ position, functions (otherIndex central position)
        (value + apDifference central position * step)) =
        ∏ position, factor (otherIndex central position) := by
      apply Finset.prod_congr rfl
      intro position _
      rw [apDifference_eq_apOffset]
    _ = ∏ index : {index : Fin (rank + 2) // index ≠ central}, factor index.1 := by
      exact Fintype.prod_equiv (otherIndexEquiv central)
        (fun position => factor (otherIndex central position))
        (fun index => factor index.1) (fun _ => rfl)
    _ = ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
        factor index := by
      symm
      exact Finset.prod_subtype ((Finset.univ : Finset (Fin (rank + 2))).erase central)
        (fun index => by simp) factor
    _ = ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
        functions index (value + apOffset central index * step) := rfl

theorem generalizedConvolution_simplexCutFactors
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ) :
    generalizedConvolution (Fact.out : modulus.Prime).pos
        (simplexCutFactors central functions) =
      apDual (Fact.out : modulus.Prime).pos central functions := by
  funext value
  unfold generalizedConvolution apDual
  have hPointwise : (fun free : Fin rank → ZMod modulus =>
      ∏ position, simplexCutFactors central functions position
        (deletePoint position (sumFiberPoint value free))) =
      fun free => ∏ position, functions (otherIndex central position)
        (value + apDifference central position *
          simplexFiberStep central (sumFiberPoint value free)) := by
    funext free
    apply Finset.prod_congr rfl
    intro position _
    unfold simplexCutFactors
    rw [simplexCutArgument_deletePoint hLengthModulus]
    rw [sum_sumFiberPoint]
  rw [hPointwise]
  exact configurationAverage_comp_simplexFiberStep hRank hLengthModulus central value
    (fun step => ∏ position, functions (otherIndex central position)
      (value + apDifference central position * step))

theorem apDual_mem_cutGeneratorSet
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ)
    (hFunctions : ∀ index value, functions index value ∈ Set.Icc 0 1) :
    apDual (Fact.out : modulus.Prime).pos central functions ∈
      cutGeneratorSet rank modulus (Fact.out : modulus.Prime).pos := by
  refine ⟨simplexCutFactors central functions,
    simplexCutFactors_mem central functions hFunctions, ?_⟩
  exact generalizedConvolution_simplexCutFactors hRank hLengthModulus central functions

theorem apDual_mem_cutTestSet
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    (central : Fin (rank + 2))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ)
    (hFunctions : ∀ index value, functions index value ∈ Set.Icc 0 1) :
    apDual (Fact.out : modulus.Prime).pos central functions ∈
      cutTestSet rank modulus (Fact.out : modulus.Prime).pos :=
  cutGeneratorSet_subset_cutTestSet rank modulus (Fact.out : modulus.Prime).pos
    (apDual_mem_cutGeneratorSet hRank hLengthModulus central functions hFunctions)

end Submission.APBoundedCut
