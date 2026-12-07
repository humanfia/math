import Submission.APStrongLinearFormsInitial
import Submission.APSimplex

namespace Submission.APStrongLinearFormsDual

noncomputable section

open scoped BigOperators

open Submission.FiniteAverage
open Submission.Transference
open Submission.APSimplex
open Submission.APStrongLinearFormsStep
open Submission.APStrongLinearFormsProduct
open Submission.APStrongLinearFormsInitial
open Submission.CutCauchyEnvironment

def initialSimplexStep {length modulus : ℕ}
    (point : Fin length → ZMod modulus) : ZMod modulus :=
  -∑ index, point index

lemma initialSimplexValue_eq_progression {length modulus : ℕ}
    (central omitted : Fin length) (point : Fin length → ZMod modulus) :
    initialSimplexValue omitted point =
      initialSimplexValue central point +
        (((omitted.val : ℤ) - central.val : ℤ) : ZMod modulus) *
          initialSimplexStep point := by
  unfold initialSimplexValue initialSimplexStep
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

def pointCoordinatePairEquiv {length modulus : ℕ} :
    (Fin length → CoordinatePair modulus) ≃
      (Fin length → ZMod modulus) × (Fin length → ZMod modulus) where
  toFun point := (fun index => (point index).1, fun index => (point index).2)
  invFun point index := (point.1 index, point.2 index)
  left_inv point := by
    funext index
    exact Prod.eta _
  right_inv point := rfl

def functionCoordinateEquiv {length modulus : ℕ} (coordinate : Fin length) :
    (Fin length → ZMod modulus) ≃
      ({index : Fin length // index ≠ coordinate} → ZMod modulus) × ZMod modulus where
  toFun point := (fun index => point index.1, point coordinate)
  invFun state index := if hIndex : index = coordinate then state.2 else state.1 ⟨index, hIndex⟩
  left_inv point := by
    funext index
    by_cases hIndex : index = coordinate
    · subst index
      simp
    · simp [hIndex]
  right_inv state := by
    apply Prod.ext
    · funext index
      simp [index.2]
    · simp

lemma selectedSimplexPoint_zero_eq_first {length modulus : ℕ}
    (central : Fin length) (point : Fin length → CoordinatePair modulus) :
    selectedSimplexPoint central 0 point = fun index => (point index).1 := by
  funext index
  by_cases hIndex : index = central
  · subst index
    simp [selectedSimplexPoint]
  · simp [selectedSimplexPoint, hIndex]

lemma selectedSimplexPoint_one_eq_update {length modulus : ℕ}
    (central : Fin length) (point : Fin length → CoordinatePair modulus) :
    selectedSimplexPoint central 1 point =
      Function.update (fun index => (point index).1) central (point central).2 := by
  funext index
  by_cases hIndex : index = central
  · subst index
    simp [selectedSimplexPoint]
  · simp [selectedSimplexPoint, Function.update, hIndex]

lemma typeAverage_pairedPoint_centralSecond
    {length modulus : ℕ} [NeZero modulus] (central : Fin length)
    (function : (Fin length → ZMod modulus) → ZMod modulus → ℝ) :
    typeAverage Fintype.card_pos (fun point : Fin length → CoordinatePair modulus =>
      function (fun index => (point index).1) (point central).2) =
      typeAverage Fintype.card_pos (fun first : Fin length → ZMod modulus =>
        zmodAverage (NeZero.pos modulus) (function first)) := by
  let pairEquiv := pointCoordinatePairEquiv (length := length) (modulus := modulus)
  have hPairReindex := typeAverage_equiv Fintype.card_pos Fintype.card_pos pairEquiv
    (fun point : (Fin length → ZMod modulus) × (Fin length → ZMod modulus) =>
      function point.1 (point.2 central))
  calc
    typeAverage Fintype.card_pos (fun point : Fin length → CoordinatePair modulus =>
        function (fun index => (point index).1) (point central).2) =
        typeAverage Fintype.card_pos (fun point :
          (Fin length → ZMod modulus) × (Fin length → ZMod modulus) =>
            function point.1 (point.2 central)) := by
      rw [show (fun point : Fin length → CoordinatePair modulus =>
          function (fun index => (point index).1) (point central).2) =
          (fun point => function (pairEquiv point).1 ((pairEquiv point).2 central)) by rfl]
      exact hPairReindex
    _ = typeAverage Fintype.card_pos (fun first : Fin length → ZMod modulus =>
        typeAverage Fintype.card_pos (fun second : Fin length → ZMod modulus =>
          function first (second central))) := by
      exact typeAverage_product Fintype.card_pos Fintype.card_pos
        (fun (first : Fin length → ZMod modulus)
          (second : Fin length → ZMod modulus) => function first (second central))
    _ = typeAverage Fintype.card_pos (fun first : Fin length → ZMod modulus =>
        zmodAverage (NeZero.pos modulus) (function first)) := by
      apply congrArg (typeAverage Fintype.card_pos)
      funext first
      let fiberEquiv := functionCoordinateEquiv (modulus := modulus) central
      calc
        typeAverage Fintype.card_pos (fun second : Fin length → ZMod modulus =>
            function first (second central)) =
            typeAverage Fintype.card_pos (fun state :
              ({index : Fin length // index ≠ central} → ZMod modulus) × ZMod modulus =>
                function first state.2) := by
          exact typeAverage_equiv Fintype.card_pos Fintype.card_pos fiberEquiv
            (fun state => function first state.2)
        _ = typeAverage Fintype.card_pos (fun _remaining :
              {index : Fin length // index ≠ central} → ZMod modulus =>
            typeAverage Fintype.card_pos (function first)) := by
          exact typeAverage_product Fintype.card_pos Fintype.card_pos
            (fun _remaining value => function first value)
        _ = typeAverage Fintype.card_pos (function first) := by simp
        _ = zmodAverage (NeZero.pos modulus) (function first) := rfl

def centralStepEquiv {length modulus : ℕ} (central : Fin length)
    (point : Fin length → ZMod modulus) : ZMod modulus ≃ ZMod modulus where
  toFun value := initialSimplexStep point + point central - value
  invFun step := initialSimplexStep point + point central - step
  left_inv value := by ring
  right_inv step := by ring

lemma initialSimplexStep_update {length modulus : ℕ} (central : Fin length)
    (point : Fin length → ZMod modulus) (value : ZMod modulus) :
    initialSimplexStep (Function.update point central value) =
      initialSimplexStep point + point central - value := by
  unfold initialSimplexStep
  have hOld := Finset.sum_erase_add (Finset.univ : Finset (Fin length)) point
    (Finset.mem_univ central)
  have hNew := Finset.sum_erase_add (Finset.univ : Finset (Fin length))
    (Function.update point central value) (Finset.mem_univ central)
  have hErase :
      ∑ index ∈ (Finset.univ : Finset (Fin length)).erase central,
          Function.update point central value index =
        ∑ index ∈ (Finset.univ : Finset (Fin length)).erase central, point index := by
    apply Finset.sum_congr rfl
    intro index hIndex
    simp [Function.update, Finset.ne_of_mem_erase hIndex]
  simp only [Function.update_self] at hNew
  rw [hErase] at hNew
  rw [← hOld, ← hNew]
  ring

lemma centralStepEquiv_apply {length modulus : ℕ} (central : Fin length)
    (point : Fin length → ZMod modulus) (value : ZMod modulus) :
    centralStepEquiv central point value =
      initialSimplexStep (Function.update point central value) := by
  exact (initialSimplexStep_update central point value).symm

def progressionAtCentralEquiv {rank modulus : ℕ} (central : Fin (rank + 2)) :
    (ZMod modulus × ZMod modulus) ≃ (ZMod modulus × ZMod modulus) where
  toFun data :=
    (data.1 + (central.val : ZMod modulus) * data.2, data.2)
  invFun data :=
    (data.1 - (central.val : ZMod modulus) * data.2, data.2)
  left_inv data := by ext <;> simp
  right_inv data := by ext <;> simp

def initialProgressionPointEquiv {rank modulus : ℕ} (central : Fin (rank + 2)) :
    (Fin (rank + 2) → ZMod modulus) ≃
      (ZMod modulus × ZMod modulus) × (Fin rank → ZMod modulus) :=
  (progressionPointEquiv rank modulus).trans
    ((progressionAtCentralEquiv central).prodCongr (Equiv.refl _))

@[simp] lemma initialProgressionPointEquiv_value {rank modulus : ℕ}
    (central : Fin (rank + 2)) (point : Fin (rank + 2) → ZMod modulus) :
    (initialProgressionPointEquiv central point).1.1 =
      initialSimplexValue central point := by
  rw [initialSimplexValue_eq_progression 0 central]
  simp [initialProgressionPointEquiv, progressionAtCentralEquiv,
    progressionPointEquiv, simplexStart, simplexStep, initialSimplexValue,
    initialSimplexStep]

@[simp] lemma initialProgressionPointEquiv_step {rank modulus : ℕ}
    (central : Fin (rank + 2)) (point : Fin (rank + 2) → ZMod modulus) :
    (initialProgressionPointEquiv central point).1.2 = initialSimplexStep point := by
  rfl

lemma initialSimplexValue_update_central {length modulus : ℕ}
    (central : Fin length) (point : Fin length → ZMod modulus) (value : ZMod modulus) :
    initialSimplexValue central (Function.update point central value) =
      initialSimplexValue central point := by
  unfold initialSimplexValue
  apply Fintype.sum_congr
  intro index
  by_cases hIndex : index = central
  · subst index
    simp
  · simp [Function.update, hIndex]

lemma initialSimplexValue_eq_value_add_offset {length modulus : ℕ}
    (central omitted : Fin length) (point : Fin length → ZMod modulus) :
    initialSimplexValue omitted point =
      initialSimplexValue central point +
        apOffset central omitted * initialSimplexStep point := by
  simpa [apOffset, apOffsetInt] using
    initialSimplexValue_eq_progression central omitted point

theorem initialSimplexAverage_eq_dualProduct
    {length modulus : ℕ} [NeZero modulus] (hLength : 2 ≤ length)
    (central : Fin length) (centralWeight : ZMod modulus → ℝ)
    (first second : Fin length → ZMod modulus → ℝ) :
    typeAverage Fintype.card_pos (fun point : Fin length → ZMod modulus =>
      zmodAverage (NeZero.pos modulus) (fun replacement =>
        centralWeight (initialSimplexValue central point) *
          (∏ index ∈ (Finset.univ : Finset (Fin length)).erase central,
            first index (initialSimplexValue index point)) *
          ∏ index ∈ (Finset.univ : Finset (Fin length)).erase central,
            second index (initialSimplexValue index
              (Function.update point central replacement)))) =
      zmodAverage (NeZero.pos modulus) (fun value =>
        centralWeight value *
          dualAP (NeZero.pos modulus) central first value *
          dualAP (NeZero.pos modulus) central second value) := by
  obtain ⟨rank, rfl⟩ := Nat.exists_eq_add_of_le' hLength
  let hModulus := NeZero.pos modulus
  let firstProduct : ZMod modulus → ZMod modulus → ℝ := fun value step =>
    ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
      first index (value + apOffset central index * step)
  let secondProduct : ZMod modulus → ZMod modulus → ℝ := fun value step =>
    ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
      second index (value + apOffset central index * step)
  have hReplacement : ∀ point : Fin (rank + 2) → ZMod modulus,
      zmodAverage hModulus (fun replacement =>
        centralWeight (initialSimplexValue central point) *
          (∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
            first index (initialSimplexValue index point)) *
          ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
            second index (initialSimplexValue index
              (Function.update point central replacement))) =
        centralWeight (initialSimplexValue central point) *
          firstProduct (initialSimplexValue central point) (initialSimplexStep point) *
          zmodAverage hModulus (secondProduct (initialSimplexValue central point)) := by
    intro point
    let stepEquiv := centralStepEquiv central point
    let commonValue := initialSimplexValue central point
    let constant := centralWeight commonValue *
      firstProduct commonValue (initialSimplexStep point)
    have hFirst :
        (∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
          first index (initialSimplexValue index point)) =
          firstProduct commonValue (initialSimplexStep point) := by
      dsimp only [firstProduct, commonValue]
      apply Finset.prod_congr rfl
      intro index hIndex
      rw [initialSimplexValue_eq_value_add_offset central index point]
    have hSecond : ∀ replacement,
        (∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
          second index (initialSimplexValue index
            (Function.update point central replacement))) =
          secondProduct commonValue (stepEquiv replacement) := by
      intro replacement
      dsimp only [secondProduct, commonValue]
      apply Finset.prod_congr rfl
      intro index hIndex
      rw [initialSimplexValue_eq_value_add_offset central index]
      rw [initialSimplexValue_update_central]
      rw [← centralStepEquiv_apply]
    calc
      zmodAverage hModulus (fun replacement =>
          centralWeight (initialSimplexValue central point) *
            (∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
              first index (initialSimplexValue index point)) *
            ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
              second index (initialSimplexValue index
                (Function.update point central replacement))) =
          zmodAverage hModulus (fun replacement =>
            constant * secondProduct commonValue (stepEquiv replacement)) := by
        apply congrArg (zmodAverage hModulus)
        funext replacement
        rw [hFirst, hSecond]
      _ = zmodAverage hModulus (fun step =>
            constant * secondProduct commonValue step) := by
        exact typeAverage_equiv Fintype.card_pos Fintype.card_pos stepEquiv
          (fun step => constant * secondProduct commonValue step)
      _ = constant * zmodAverage hModulus (secondProduct commonValue) := by
        exact zmodAverage_smul hModulus constant (secondProduct commonValue)
      _ = centralWeight (initialSimplexValue central point) *
          firstProduct (initialSimplexValue central point) (initialSimplexStep point) *
          zmodAverage hModulus (secondProduct (initialSimplexValue central point)) := rfl
  let pointEquiv := initialProgressionPointEquiv (modulus := modulus) central
  let dataFunction :
      ((ZMod modulus × ZMod modulus) × (Fin rank → ZMod modulus)) → ℝ := fun data =>
    centralWeight data.1.1 * firstProduct data.1.1 data.1.2 *
      zmodAverage hModulus (secondProduct data.1.1)
  calc
    typeAverage Fintype.card_pos (fun point : Fin (rank + 2) → ZMod modulus =>
        zmodAverage hModulus (fun replacement =>
          centralWeight (initialSimplexValue central point) *
            (∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
              first index (initialSimplexValue index point)) *
            ∏ index ∈ (Finset.univ : Finset (Fin (rank + 2))).erase central,
              second index (initialSimplexValue index
                (Function.update point central replacement)))) =
        typeAverage Fintype.card_pos (fun point : Fin (rank + 2) → ZMod modulus =>
          centralWeight (initialSimplexValue central point) *
            firstProduct (initialSimplexValue central point) (initialSimplexStep point) *
            zmodAverage hModulus
              (secondProduct (initialSimplexValue central point))) := by
      apply congrArg (typeAverage Fintype.card_pos)
      funext point
      exact hReplacement point
    _ = typeAverage Fintype.card_pos dataFunction := by
      have hReindex := typeAverage_equiv Fintype.card_pos Fintype.card_pos pointEquiv
        dataFunction
      rw [show (fun point : Fin (rank + 2) → ZMod modulus =>
          centralWeight (initialSimplexValue central point) *
            firstProduct (initialSimplexValue central point) (initialSimplexStep point) *
            zmodAverage hModulus (secondProduct (initialSimplexValue central point))) =
          (fun point => dataFunction (pointEquiv point)) by
        funext point
        simp [dataFunction, pointEquiv]]
      exact hReindex
    _ = typeAverage Fintype.card_pos (fun data : ZMod modulus × ZMod modulus =>
          dataFunction (data, fun _ => 0)) := by
      calc
        typeAverage Fintype.card_pos dataFunction =
            typeAverage Fintype.card_pos (fun data : ZMod modulus × ZMod modulus =>
              typeAverage Fintype.card_pos (fun tail : Fin rank → ZMod modulus =>
                dataFunction (data, tail))) := by
          exact typeAverage_product Fintype.card_pos Fintype.card_pos
            (fun data tail => dataFunction (data, tail))
        _ = typeAverage Fintype.card_pos (fun data : ZMod modulus × ZMod modulus =>
              dataFunction (data, fun _ => 0)) := by
          apply congrArg (typeAverage Fintype.card_pos)
          funext data
          simp [dataFunction]
    _ = zmodAverage hModulus (fun value =>
          zmodAverage hModulus (fun step =>
            centralWeight value * firstProduct value step *
              zmodAverage hModulus (secondProduct value))) := by
      exact typeAverage_product Fintype.card_pos Fintype.card_pos
        (fun value step => centralWeight value * firstProduct value step *
          zmodAverage hModulus (secondProduct value))
    _ = zmodAverage hModulus (fun value =>
          centralWeight value * dualAP hModulus central first value *
            dualAP hModulus central second value) := by
      apply congrArg (zmodAverage hModulus)
      funext value
      rw [show zmodAverage hModulus (fun step =>
          centralWeight value * firstProduct value step *
            zmodAverage hModulus (secondProduct value)) =
          (centralWeight value * zmodAverage hModulus (secondProduct value)) *
            zmodAverage hModulus (firstProduct value) by
        rw [show (fun step => centralWeight value * firstProduct value step *
            zmodAverage hModulus (secondProduct value)) =
            (fun step => (centralWeight value *
              zmodAverage hModulus (secondProduct value)) * firstProduct value step) by
          funext step
          ring]
        rw [zmodAverage_smul]]
      simp only [dualAP]
      change (centralWeight value * zmodAverage hModulus (secondProduct value)) *
          zmodAverage hModulus (firstProduct value) =
        centralWeight value * zmodAverage hModulus (firstProduct value) *
          zmodAverage hModulus (secondProduct value)
      ring

theorem partialStrongAverage_empty_eq_weightedDualProduct
    {length modulus : ℕ} [NeZero modulus] (hLength : 2 ≤ length)
    (central : Fin length) (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ) :
    partialStrongAverage central ∅ functions useMajorant majorant =
      zmodAverage (NeZero.pos modulus) (fun value =>
        (majorant value - 1) *
          dualAP (NeZero.pos modulus) central (functions 0) value *
          dualAP (NeZero.pos modulus) central (functions 1) value) := by
  unfold partialStrongAverage
  rw [show partialStrongProduct central ∅ functions useMajorant majorant =
      (fun point =>
        (majorant (initialSimplexValue central
            (selectedSimplexPoint central 0 point)) - 1) *
          ∏ copy : Fin 2,
            ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
              functions copy omitted
                (initialSimplexValue omitted
                  (selectedSimplexPoint central copy point))) by
    funext point
    exact partialStrongProduct_empty central functions useMajorant majorant point]
  rw [show (fun point : Fin length → CoordinatePair modulus =>
      (majorant (initialSimplexValue central
          (selectedSimplexPoint central 0 point)) - 1) *
        ∏ copy : Fin 2,
          ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
            functions copy omitted
              (initialSimplexValue omitted
                (selectedSimplexPoint central copy point))) =
      (fun point =>
        let first := fun index => (point index).1
        let replacement := (point central).2
        (majorant (initialSimplexValue central first) - 1) *
          (∏ index ∈ (Finset.univ : Finset (Fin length)).erase central,
            functions 0 index (initialSimplexValue index first)) *
          ∏ index ∈ (Finset.univ : Finset (Fin length)).erase central,
            functions 1 index (initialSimplexValue index
              (Function.update first central replacement))) by
    funext point
    rw [Fin.prod_univ_two, selectedSimplexPoint_zero_eq_first,
      selectedSimplexPoint_one_eq_update]
    ring]
  rw [typeAverage_pairedPoint_centralSecond central (fun first replacement =>
    (majorant (initialSimplexValue central first) - 1) *
      (∏ index ∈ (Finset.univ : Finset (Fin length)).erase central,
        functions 0 index (initialSimplexValue index first)) *
      ∏ index ∈ (Finset.univ : Finset (Fin length)).erase central,
        functions 1 index (initialSimplexValue index
          (Function.update first central replacement)))]
  exact initialSimplexAverage_eq_dualProduct hLength central
    (fun value => majorant value - 1) (functions 0) (functions 1)

end

end Submission.APStrongLinearFormsDual
