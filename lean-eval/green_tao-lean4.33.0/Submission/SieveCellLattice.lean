import Submission.SieveCellPeriodicity
import Submission.SieveLattice

open scoped BigOperators

namespace Submission.SieveCellLattice

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCellPeriodicity
open Submission.SieveCanonical
open Submission.SieveExpansion
open Submission.SieveLocal
open Submission.SieveLattice
open Submission.SieveWrap
open Submission.SieveWrapCells
open Submission.SieveWrapDecomposition

def replaceCoordinate {arity modulus : ℕ}
    (point : Fin arity → ZMod modulus) (coordinate : Fin arity) (value : ℕ) :
    Fin arity → ZMod modulus :=
  Function.update point coordinate value

def CoordinatewiseOrdConnected {arity modulus : ℕ}
    (predicate : (Fin arity → ZMod modulus) → Prop) : Prop :=
  ∀ coordinate point,
    Set.OrdConnected {value : Fin modulus |
      predicate (replaceCoordinate point coordinate value.val)}

lemma affineRepresentativeValue_replaceCoordinate_mono
    {arity modulus : ℕ}
    (form : AffineForm arity) (coordinate : Fin arity)
    (point : Fin arity → ZMod modulus) {first second : Fin modulus}
    (hCoefficient : 0 ≤ form.coefficient coordinate) (hValues : first ≤ second) :
    affineRepresentativeValue form
        (replaceCoordinate point coordinate first.val) ≤
      affineRepresentativeValue form
        (replaceCoordinate point coordinate second.val) := by
  unfold affineRepresentativeValue AffineForm.evalInt
  have hSum :
      (∑ index, form.coefficient index *
        ((replaceCoordinate point coordinate first.val index).val : ℤ)) ≤
        ∑ index, form.coefficient index *
          ((replaceCoordinate point coordinate second.val index).val : ℤ) := by
    apply Finset.sum_le_sum
    intro index hIndex
    by_cases hIndexCoordinate : index = coordinate
    · subst index
      simp [replaceCoordinate, Nat.mod_eq_of_lt first.isLt,
        Nat.mod_eq_of_lt second.isLt]
      exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hValues) hCoefficient
    · simp [replaceCoordinate, hIndexCoordinate]
  simpa only [] using Int.add_le_add_left hSum form.constant

lemma affineRepresentativeValue_replaceCoordinate_anti
    {arity modulus : ℕ}
    (form : AffineForm arity) (coordinate : Fin arity)
    (point : Fin arity → ZMod modulus) {first second : Fin modulus}
    (hCoefficient : form.coefficient coordinate ≤ 0) (hValues : first ≤ second) :
    affineRepresentativeValue form
        (replaceCoordinate point coordinate second.val) ≤
      affineRepresentativeValue form
        (replaceCoordinate point coordinate first.val) := by
  unfold affineRepresentativeValue AffineForm.evalInt
  have hSum :
      (∑ index, form.coefficient index *
        ((replaceCoordinate point coordinate second.val index).val : ℤ)) ≤
        ∑ index, form.coefficient index *
          ((replaceCoordinate point coordinate first.val index).val : ℤ) := by
    apply Finset.sum_le_sum
    intro index hIndex
    by_cases hIndexCoordinate : index = coordinate
    · subst index
      simp [replaceCoordinate, Nat.mod_eq_of_lt first.isLt,
        Nat.mod_eq_of_lt second.isLt]
      exact Int.mul_le_mul_of_nonpos_left hCoefficient (by exact_mod_cast hValues)
    · simp [replaceCoordinate, hIndexCoordinate]
  simpa only [] using Int.add_le_add_left hSum form.constant

theorem affineWrapCell_coordinatewiseOrdConnected
    {arity forms modulus : ℕ} (hModulus : 0 < modulus)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ) :
    CoordinatewiseOrdConnected fun point =>
      point ∈ affineWrapCell hModulus family pattern := by
  intro coordinate point
  rw [Set.ordConnected_iff]
  intro first hFirst last hLast hFirstLast middle hMiddle
  change replaceCoordinate point coordinate first.val ∈
    affineWrapCell hModulus family pattern at hFirst
  change replaceCoordinate point coordinate last.val ∈
    affineWrapCell hModulus family pattern at hLast
  change replaceCoordinate point coordinate middle.val ∈
    affineWrapCell hModulus family pattern
  rw [mem_affineWrapCell] at hFirst hLast ⊢
  funext index
  have hFirstIndex := congrFun hFirst index
  have hLastIndex := congrFun hLast index
  have hFirstMiddle : first ≤ middle := hMiddle.1
  have hMiddleLast : middle ≤ last := hMiddle.2
  by_cases hCoefficient : 0 ≤ (family index).coefficient coordinate
  · have hLower := Int.ediv_le_ediv (c := (modulus : ℤ)) (by exact_mod_cast hModulus)
      (affineRepresentativeValue_replaceCoordinate_mono (family index)
        coordinate point hCoefficient hFirstMiddle)
    have hUpper := Int.ediv_le_ediv (c := (modulus : ℤ)) (by exact_mod_cast hModulus)
      (affineRepresentativeValue_replaceCoordinate_mono (family index)
        coordinate point hCoefficient hMiddleLast)
    unfold affineWrapPattern affineWrapQuotient at hFirstIndex hLastIndex ⊢
    exact le_antisymm (hLastIndex ▸ hUpper) (hFirstIndex ▸ hLower)
  · have hCoefficient' : (family index).coefficient coordinate ≤ 0 := by omega
    have hUpper := Int.ediv_le_ediv (c := (modulus : ℤ)) (by exact_mod_cast hModulus)
      (affineRepresentativeValue_replaceCoordinate_anti (family index)
        coordinate point hCoefficient' hFirstMiddle)
    have hLower := Int.ediv_le_ediv (c := (modulus : ℤ)) (by exact_mod_cast hModulus)
      (affineRepresentativeValue_replaceCoordinate_anti (family index)
        coordinate point hCoefficient' hMiddleLast)
    unfold affineWrapPattern affineWrapQuotient at hFirstIndex hLastIndex ⊢
    exact le_antisymm (hFirstIndex ▸ hUpper) (hLastIndex ▸ hLower)

lemma periodicPrefix_sum_error
    {localModulus : ℕ} (hLocal : 0 < localModulus)
    (function : ZMod localModulus → ℝ)
    (hFunction : ∀ value, |function value| ≤ 1) (count : ℕ) :
    |(∑ value ∈ Finset.range count,
          function (value : ZMod localModulus)) -
        count * zmodAverage hLocal function| ≤ localModulus := by
  by_cases hCount : count = 0
  · subst count
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero,
      abs_zero, Nat.cast_nonneg]
  · have hCountPos : 0 < count := Nat.pos_of_ne_zero hCount
    have hReduction := zmodAverage_canonicalReduction_error hCountPos hLocal function hFunction
    rw [zmodAverage_val_eq_natIntervalAverage hCountPos
      (fun value => function (value : ZMod localModulus))] at hReduction
    unfold natIntervalAverage at hReduction
    have hCountReal : (0 : ℝ) < count := by positivity
    have hIdentity :
        (∑ value ∈ Finset.range count,
            function (value : ZMod localModulus)) -
              count * zmodAverage hLocal function =
          count * ((∑ value ∈ Finset.range count,
              function (value : ZMod localModulus)) / count -
                zmodAverage hLocal function) := by
      field_simp
    rw [hIdentity, abs_mul, abs_of_pos hCountReal]
    calc
      (count : ℝ) *
          |(∑ value ∈ Finset.range count,
              function (value : ZMod localModulus)) / count -
                zmodAverage hLocal function| ≤
          count * ((localModulus : ℝ) / count) :=
        mul_le_mul_of_nonneg_left hReduction hCountReal.le
      _ = localModulus := by field_simp

lemma periodicIco_sum_error
    {localModulus : ℕ} (hLocal : 0 < localModulus)
    (function : ZMod localModulus → ℝ)
    (hFunction : ∀ value, |function value| ≤ 1)
    {lower upper : ℕ} (hLowerUpper : lower ≤ upper) :
    |(∑ value ∈ Finset.Ico lower upper,
          function (value : ZMod localModulus)) -
        ((upper - lower : ℕ) : ℝ) * zmodAverage hLocal function| ≤
      2 * localModulus := by
  rw [Finset.sum_Ico_eq_sub _ hLowerUpper]
  rw [Nat.cast_sub hLowerUpper]
  have hIdentity :
      (∑ value ∈ Finset.range upper, function (value : ZMod localModulus)) -
          (∑ value ∈ Finset.range lower, function (value : ZMod localModulus)) -
          (upper - lower) * zmodAverage hLocal function =
        ((∑ value ∈ Finset.range upper, function (value : ZMod localModulus)) -
            upper * zmodAverage hLocal function) -
          ((∑ value ∈ Finset.range lower, function (value : ZMod localModulus)) -
            lower * zmodAverage hLocal function) := by ring
  rw [hIdentity]
  calc
    |((∑ value ∈ Finset.range upper, function (value : ZMod localModulus)) -
          upper * zmodAverage hLocal function) -
        ((∑ value ∈ Finset.range lower, function (value : ZMod localModulus)) -
          lower * zmodAverage hLocal function)| ≤
        |(∑ value ∈ Finset.range upper, function (value : ZMod localModulus)) -
          upper * zmodAverage hLocal function| +
        |(∑ value ∈ Finset.range lower, function (value : ZMod localModulus)) -
          lower * zmodAverage hLocal function| := abs_sub _ _
    _ ≤ localModulus + localModulus := add_le_add
      (periodicPrefix_sum_error hLocal function hFunction upper)
      (periodicPrefix_sum_error hLocal function hFunction lower)
    _ = 2 * localModulus := by ring

lemma sum_Icc_fin_eq_sum_Ico_val
    {ambient : ℕ} (function : ℕ → ℝ) (lower upper : Fin ambient) :
    (∑ value ∈ Finset.Icc lower upper, function value.val) =
      ∑ value ∈ Finset.Ico lower.val (upper.val + 1), function value := by
  apply Finset.sum_bij (fun value _ => value.val)
  · intro value hValue
    have hValue' := Finset.mem_Icc.mp hValue
    exact Finset.mem_Ico.mpr ⟨hValue'.1, by omega⟩
  · intro first hFirst second hSecond hValues
    exact Fin.ext hValues
  · intro value hValue
    have hValue' := Finset.mem_Ico.mp hValue
    have hValueLower : lower.val ≤ value := hValue'.1
    have hValueUpper : value ≤ upper.val := by omega
    have hValueAmbient : value < ambient := hValueUpper.trans_lt upper.isLt
    refine ⟨⟨value, hValueAmbient⟩, ?_, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hValueLower, hValueUpper⟩
  · intro value hValue
    rfl

lemma periodicIcc_fin_sum_error
    {ambient localModulus : ℕ} (hLocal : 0 < localModulus)
    (function : ZMod localModulus → ℝ)
    (hFunction : ∀ value, |function value| ≤ 1)
    (lower upper : Fin ambient) :
    |(∑ value ∈ Finset.Icc lower upper,
          function (value.val : ZMod localModulus)) -
        (Finset.Icc lower upper).card * zmodAverage hLocal function| ≤
      2 * localModulus := by
  by_cases hLowerUpper : lower ≤ upper
  · rw [sum_Icc_fin_eq_sum_Ico_val
      (fun value => function (value : ZMod localModulus))]
    rw [Fin.card_Icc]
    exact periodicIco_sum_error hLocal function hFunction
      (lower := lower.val) (upper := upper.val + 1) (by omega)
  · rw [Finset.Icc_eq_empty hLowerUpper]
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero,
      abs_zero]
    positivity

lemma periodicOrdConnected_sum_error
    {ambient localModulus : ℕ} (hLocal : 0 < localModulus)
    (function : ZMod localModulus → ℝ)
    (hFunction : ∀ value, |function value| ≤ 1)
    (predicate : Fin ambient → Prop) [DecidablePred predicate]
    (hPredicate : Set.OrdConnected {value | predicate value}) :
    |(∑ value ∈ Finset.univ.filter predicate,
          function (value.val : ZMod localModulus)) -
        (Finset.univ.filter predicate).card * zmodAverage hLocal function| ≤
      2 * localModulus := by
  classical
  let interval : Finset (Fin ambient) := Finset.univ.filter predicate
  by_cases hInterval : interval.Nonempty
  · obtain ⟨sample, hSample⟩ := hInterval
    have hAmbient : 0 < ambient := Nat.pos_of_ne_zero fun hZero => by
      subst ambient
      exact Fin.elim0 sample
    letI : NeZero ambient := ⟨hAmbient.ne'⟩
    have hSetNonempty : (↑interval : Set (Fin ambient)).Nonempty :=
      Finset.coe_nonempty.mpr ⟨sample, hSample⟩
    have hSet : (↑interval : Set (Fin ambient)) = {value | predicate value} := by
      ext value
      simp [interval]
    have hIntervalOrdConnected : (↑interval : Set (Fin ambient)).OrdConnected := by
      rw [hSet]
      exact hPredicate
    have hSetEq : (↑interval : Set (Fin ambient)) =
        Set.Icc (sInf (↑interval : Set (Fin ambient)))
          (sSup (↑interval : Set (Fin ambient))) :=
      (hSetNonempty.ordConnected_iff_of_bdd').mp hIntervalOrdConnected
    have hFinsetEq : interval =
        Finset.Icc (sInf (↑interval : Set (Fin ambient)))
          (sSup (↑interval : Set (Fin ambient))) := by
      ext value
      simpa only [Finset.mem_coe, Finset.mem_Icc, Set.mem_Icc] using
        Set.ext_iff.mp hSetEq value
    change |(∑ value ∈ interval, function (value.val : ZMod localModulus)) -
        interval.card * zmodAverage hLocal function| ≤ 2 * localModulus
    rw [hFinsetEq]
    exact periodicIcc_fin_sum_error hLocal function hFunction _ _
  · have hIntervalEmpty : interval = ∅ := Finset.not_nonempty_iff_eq_empty.mp hInterval
    change |(∑ value ∈ interval, function (value.val : ZMod localModulus)) -
        interval.card * zmodAverage hLocal function| ≤ 2 * localModulus
    rw [hIntervalEmpty]
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero,
      abs_zero]
    positivity

lemma periodicOrdConnected_ite_sum_error
    {ambient localModulus : ℕ} (hLocal : 0 < localModulus)
    (function : ZMod localModulus → ℝ)
    (hFunction : ∀ value, |function value| ≤ 1)
    (predicate : Fin ambient → Prop) [DecidablePred predicate]
    (hPredicate : Set.OrdConnected {value | predicate value}) :
    |(∑ value, if predicate value then
          function (value.val : ZMod localModulus) else 0) -
        (∑ value, if predicate value then 1 else 0) *
          zmodAverage hLocal function| ≤
      2 * localModulus := by
  simpa only [← Finset.sum_filter, Finset.filter_filter, Finset.filter_true_of_mem,
    Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    Nat.cast_ofNat, mul_one] using
    periodicOrdConnected_sum_error hLocal function hFunction predicate hPredicate

lemma sum_pi_succ_fubini
    {arity : ℕ} {typeFamily : Fin (arity + 1) → Type*}
    [∀ index, Fintype (typeFamily index)]
    (function : ((index : Fin (arity + 1)) → typeFamily index) → ℝ) :
    (∑ point, function point) =
      ∑ first, ∑ remaining, function (Fin.cons first remaining) := by
  have hReindex := (Fin.consEquiv typeFamily).sum_comp function
  calc
    (∑ point, function point) =
        ∑ pair, function ((Fin.consEquiv typeFamily) pair) := hReindex.symm
    _ = ∑ first, ∑ remaining, function (Fin.cons first remaining) := by
      rw [Fintype.sum_prod_type]
      rfl

lemma replaceCoordinate_cons_zero
    {arity modulus : ℕ} (first : ZMod modulus)
    (remaining : Fin arity → ZMod modulus) (value : ℕ) :
    replaceCoordinate (Fin.cons first remaining) 0 value =
      Fin.cons value remaining := by
  funext index
  refine Fin.cases ?_ (fun oldIndex => ?_) index <;>
    simp [replaceCoordinate]

lemma replaceCoordinate_cons_succ
    {arity modulus : ℕ} (first : ZMod modulus)
    (remaining : Fin arity → ZMod modulus) (coordinate : Fin arity) (value : ℕ) :
    replaceCoordinate (Fin.cons first remaining) coordinate.succ value =
      Fin.cons first (replaceCoordinate remaining coordinate value) := by
  funext index
  refine Fin.cases ?_ (fun oldIndex => ?_) index
  · simp [replaceCoordinate, (Fin.succ_ne_zero coordinate).symm]
  · by_cases hIndex : oldIndex = coordinate
    · subst oldIndex
      simp [replaceCoordinate]
    · simp [replaceCoordinate, hIndex]

lemma coordinatewiseOrdConnected_section
    {arity modulus : ℕ} {predicate : (Fin (arity + 1) → ZMod modulus) → Prop}
    (hPredicate : CoordinatewiseOrdConnected predicate) (first : ZMod modulus) :
    CoordinatewiseOrdConnected fun remaining => predicate (Fin.cons first remaining) := by
  intro coordinate remaining
  have hFiber := hPredicate coordinate.succ (Fin.cons first remaining)
  simpa only [replaceCoordinate_cons_succ] using hFiber

lemma coordinatewiseOrdConnected_firstFiber
    {arity modulus : ℕ} {predicate : (Fin (arity + 1) → ZMod modulus) → Prop}
    (hPredicate : CoordinatewiseOrdConnected predicate)
    (remaining : Fin arity → ZMod modulus) :
    Set.OrdConnected {first : Fin modulus |
      predicate (Fin.cons first.val remaining)} := by
  have hFiber := hPredicate 0 (Fin.cons 0 remaining)
  simpa only [replaceCoordinate_cons_zero] using hFiber

lemma sum_pi_zmod_succ_fubini
    {arity modulus : ℕ} [NeZero modulus]
    (function : (Fin (arity + 1) → ZMod modulus) → ℝ) :
    (∑ point, function point) =
      ∑ first : Fin modulus, ∑ remaining,
        function (Fin.cons (first.val : ZMod modulus) remaining) := by
  rw [sum_pi_succ_fubini]
  have hReindex := (ZMod.finEquiv modulus).sum_comp
    (fun first : ZMod modulus =>
      ∑ remaining, function (Fin.cons first remaining))
  have hFinEquiv (first : Fin modulus) :
      (ZMod.finEquiv modulus).toEquiv first = (first.val : ZMod modulus) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt first.isLt]
    obtain ⟨modulus, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne modulus)
    rfl
  simpa only [hFinEquiv] using hReindex.symm

lemma reduceCoordinates_cons
    {arity ambient localModulus : ℕ} [NeZero ambient]
    (first : Fin ambient) (remaining : Fin arity → ZMod ambient) :
    (fun coordinate =>
        (((Fin.cons (α := fun _ => ZMod ambient)
          (first.val : ZMod ambient) remaining) coordinate).val :
          ZMod localModulus)) =
      Fin.cons (α := fun _ => ZMod localModulus) (first.val : ZMod localModulus)
        (fun coordinate => (remaining coordinate).val) := by
  funext coordinate
  refine Fin.cases ?_ (fun oldCoordinate => ?_) coordinate
  · simp [Nat.mod_eq_of_lt first.isLt]
  · rfl

theorem coordinatewiseOrdConnected_periodic_sum_error
    {arity ambient localModulus : ℕ} [NeZero ambient] [NeZero localModulus]
    (_hAmbient : 0 < ambient)
    (hLocal : 0 < localModulus)
    (function : (Fin arity → ZMod localModulus) → ℝ)
    (hFunctionNonnegative : ∀ point, 0 ≤ function point)
    (hFunctionLeOne : ∀ point, function point ≤ 1)
    (predicate : (Fin arity → ZMod ambient) → Prop) [DecidablePred predicate]
    (hPredicate : CoordinatewiseOrdConnected predicate) :
    |(∑ point, if predicate point then
          function (fun coordinate => (point coordinate).val) else 0) -
        (∑ point, if predicate point then 1 else 0) *
          configurationAverage hLocal function| ≤
      2 * arity * localModulus * ambient ^ (arity - 1) := by
  induction arity with
  | zero =>
      have hReduction (point : Fin 0 → ZMod ambient) :
          (fun coordinate => ((point coordinate).val : ZMod localModulus)) =
            (default : Fin 0 → ZMod localModulus) :=
        Subsingleton.elim _ _
      have hLocalAverage : configurationAverage hLocal function = function default := by
        calc
          configurationAverage hLocal function =
              configurationAverage hLocal (fun _ => function default) := by
            congr 1
            funext point
            exact congrArg function (Subsingleton.elim point default)
          _ = function default := configurationAverage_const hLocal _
      rw [Fintype.sum_unique, Fintype.sum_unique, hReduction, hLocalAverage]
      split_ifs <;> norm_num
  | succ arity induction =>
      let localFiber (first : ZMod localModulus) : ℝ :=
        configurationAverage hLocal fun remaining => function (Fin.cons first remaining)
      let sectionSum (first : Fin ambient) : ℝ :=
        ∑ remaining, if predicate
            (Fin.cons (first.val : ZMod ambient) remaining) then
          function (Fin.cons (first.val : ZMod localModulus)
            (fun coordinate => (remaining coordinate).val)) else 0
      let sectionCount (first : Fin ambient) : ℝ :=
        ∑ remaining, if predicate
            (Fin.cons (first.val : ZMod ambient) remaining) then 1 else 0
      have hLocalFiberNonnegative (first : ZMod localModulus) :
          0 ≤ localFiber first := by
        exact configurationAverage_nonneg hLocal fun remaining =>
          hFunctionNonnegative (Fin.cons first remaining)
      have hLocalFiberLeOne (first : ZMod localModulus) :
          localFiber first ≤ 1 := by
        calc
          localFiber first ≤ configurationAverage hLocal (fun _ => 1) :=
            configurationAverage_mono hLocal fun remaining =>
              hFunctionLeOne (Fin.cons first remaining)
          _ = 1 := configurationAverage_const hLocal 1
      have hLocalFiberAbs (first : ZMod localModulus) :
          |localFiber first| ≤ 1 := by
        rw [abs_of_nonneg (hLocalFiberNonnegative first)]
        exact hLocalFiberLeOne first
      have hSectionError (first : Fin ambient) :
          |sectionSum first - sectionCount first *
              localFiber (first.val : ZMod localModulus)| ≤
            2 * arity * localModulus * ambient ^ (arity - 1) := by
        unfold sectionSum sectionCount localFiber
        exact induction
          (function := fun remaining =>
            function (Fin.cons (first.val : ZMod localModulus) remaining))
          (fun remaining => hFunctionNonnegative _)
          (fun remaining => hFunctionLeOne _)
          (predicate := fun remaining => predicate
            (Fin.cons (first.val : ZMod ambient) remaining))
          (coordinatewiseOrdConnected_section hPredicate _)
      have hSummedSectionError :
          |(∑ first, sectionSum first) -
              ∑ first, sectionCount first *
                localFiber (first.val : ZMod localModulus)| ≤
            ambient * (2 * arity * localModulus * ambient ^ (arity - 1)) := by
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ first, (sectionSum first - sectionCount first *
              localFiber (first.val : ZMod localModulus))| ≤
              ∑ first, |sectionSum first - sectionCount first *
                localFiber (first.val : ZMod localModulus)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _first : Fin ambient,
              (2 * arity * localModulus * ambient ^ (arity - 1) : ℝ) :=
            Finset.sum_le_sum fun first hFirst => hSectionError first
          _ = ambient *
              (2 * arity * localModulus * ambient ^ (arity - 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      have hFirstFiber (remaining : Fin arity → ZMod ambient) :
          |(∑ first : Fin ambient,
                if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                  localFiber (first.val : ZMod localModulus) else 0) -
              (∑ first : Fin ambient,
                if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                  1 else 0) * zmodAverage hLocal localFiber| ≤
            2 * localModulus := by
        exact periodicOrdConnected_ite_sum_error hLocal localFiber hLocalFiberAbs
          (fun first : Fin ambient =>
            predicate (Fin.cons (first.val : ZMod ambient) remaining))
          (coordinatewiseOrdConnected_firstFiber hPredicate remaining)
      have hSummedFirstFiber :
          |(∑ first, sectionCount first *
                localFiber (first.val : ZMod localModulus)) -
              (∑ first, sectionCount first) * zmodAverage hLocal localFiber| ≤
            ambient ^ arity * (2 * localModulus) := by
        have hRewrite :
            (∑ first, sectionCount first *
                localFiber (first.val : ZMod localModulus)) -
              (∑ first, sectionCount first) * zmodAverage hLocal localFiber =
            ∑ remaining,
              ((∑ first : Fin ambient,
                  if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                    localFiber (first.val : ZMod localModulus) else 0) -
                (∑ first : Fin ambient,
                  if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                    1 else 0) * zmodAverage hLocal localFiber) := by
          unfold sectionCount
          simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_comm]
          rw [Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_comm]
        rw [hRewrite]
        calc
          |∑ remaining,
              ((∑ first : Fin ambient,
                  if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                    localFiber (first.val : ZMod localModulus) else 0) -
                (∑ first : Fin ambient,
                  if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                    1 else 0) * zmodAverage hLocal localFiber)| ≤
              ∑ remaining,
                |(∑ first : Fin ambient,
                    if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                      localFiber (first.val : ZMod localModulus) else 0) -
                  (∑ first : Fin ambient,
                    if predicate (Fin.cons (first.val : ZMod ambient) remaining) then
                      1 else 0) * zmodAverage hLocal localFiber| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _remaining : (Fin arity → ZMod ambient),
              (2 * localModulus : ℝ) :=
            Finset.sum_le_sum fun remaining hRemaining => hFirstFiber remaining
          _ = ambient ^ arity * (2 * localModulus) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      rw [sum_pi_zmod_succ_fubini]
      rw [sum_pi_zmod_succ_fubini]
      rw [configurationAverage_succ_fubini hLocal]
      simp_rw [reduceCoordinates_cons]
      simp only [Nat.add_sub_cancel]
      change |(∑ first, sectionSum first) -
          (∑ first, sectionCount first) * zmodAverage hLocal localFiber| ≤ _
      calc
        |(∑ first, sectionSum first) -
            (∑ first, sectionCount first) * zmodAverage hLocal localFiber| ≤
            |(∑ first, sectionSum first) -
              ∑ first, sectionCount first *
                localFiber (first.val : ZMod localModulus)| +
            |(∑ first, sectionCount first *
                localFiber (first.val : ZMod localModulus)) -
              (∑ first, sectionCount first) * zmodAverage hLocal localFiber| :=
          abs_sub_le _ _ _
        _ ≤ ambient * (2 * arity * localModulus * ambient ^ (arity - 1)) +
              ambient ^ arity * (2 * localModulus) :=
          add_le_add hSummedSectionError hSummedFirstFiber
        _ ≤ 2 * ((arity + 1 : ℕ) : ℝ) * localModulus * ambient ^ arity := by
          by_cases hArity : arity = 0
          · subst arity
            norm_num
          · have hExponent : arity - 1 + 1 = arity :=
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hArity)
            have hPower : (ambient : ℝ) * ambient ^ (arity - 1) = ambient ^ arity := by
              rw [mul_comm, ← pow_succ, hExponent]
            calc
              (ambient : ℝ) *
                    (2 * arity * localModulus * ambient ^ (arity - 1)) +
                  ambient ^ arity * (2 * localModulus) =
                  2 * arity * localModulus *
                      (ambient * ambient ^ (arity - 1)) +
                    ambient ^ arity * (2 * localModulus) := by ring
              _ = 2 * ((arity + 1 : ℕ) : ℝ) * localModulus *
                    ambient ^ arity := by
                rw [hPower]
                push_cast
                ring
              _ ≤ 2 * ((arity + 1 : ℕ) : ℝ) * localModulus *
                    ambient ^ arity := le_rfl

theorem fixedPattern_wrapCell_sum_error
    {arity forms level ambient : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (family : Fin forms → AffineForm arity)
    (pattern : Fin forms → ℤ) (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    |(∑ point ∈ affineWrapCell hAmbient family pattern,
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
        (affineWrapCell hAmbient family pattern).card *
          fixedPatternLocalDensity wModulus residue ambient family pattern assignment
            hAssignment| ≤
      2 * arity * assignmentLcm assignment * ambient ^ (arity - 1) := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  letI : NeZero (assignmentLcm assignment) :=
    ⟨(assignmentLcm_pos hAssignment).ne'⟩
  let localFunction : (Fin arity → ZMod (assignmentLcm assignment)) → ℝ :=
    fun point => intAssignmentIndicator assignment
      (shiftedCoordinateFormValue wModulus residue ambient family pattern
        (fun coordinate => (point coordinate).val))
  have hPointwise (point : Fin arity → ZMod ambient) :
      localFunction (fun coordinate => ((point coordinate).val :
          ZMod (assignmentLcm assignment))) =
        intAssignmentIndicator assignment
          (shiftedRepresentativeFormValue wModulus residue family pattern point) := by
    unfold localFunction
    rw [show shiftedRepresentativeFormValue wModulus residue family pattern point =
        shiftedCoordinateFormValue wModulus residue ambient family pattern
          (fun coordinate => (point coordinate).val) from rfl]
    symm
    exact intAssignmentIndicator_reduceCoordinates assignment hAssignment wModulus residue
      ambient family pattern (fun coordinate => (point coordinate).val)
  have hGeneric := coordinatewiseOrdConnected_periodic_sum_error
    (arity := arity) hAmbient (assignmentLcm_pos hAssignment) localFunction
    (fun point => intAssignmentIndicator_nonnegative _ _)
    (fun point => intAssignmentIndicator_le_one _ _)
    (fun point => point ∈ affineWrapCell hAmbient family pattern)
    (affineWrapCell_coordinatewiseOrdConnected hAmbient family pattern)
  simp_rw [hPointwise] at hGeneric
  change |(∑ point ∈ affineWrapCell hAmbient family pattern,
      intAssignmentIndicator assignment
        (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
    (affineWrapCell hAmbient family pattern).card *
      fixedPatternLocalDensity wModulus residue ambient family pattern assignment
        hAssignment| ≤ _
  simpa only [fixedPatternLocalDensity, localFunction, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, Nat.cast_ofNat, mul_one] using hGeneric

theorem fixedPattern_wrapCell_density_error
    {arity forms level ambient : ℕ} (hAmbient : 0 < ambient)
    (wModulus residue : ℕ) (family : Fin forms → AffineForm arity)
    (pattern : Fin forms → ℤ) (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    |((∑ point ∈ affineWrapCell hAmbient family pattern,
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue family pattern point)) /
          ambient ^ arity) -
        ((affineWrapCell hAmbient family pattern).card / ambient ^ arity) *
          fixedPatternLocalDensity wModulus residue ambient family pattern assignment
            hAssignment| ≤
      2 * arity * assignmentLcm assignment / ambient := by
  have hRaw := fixedPattern_wrapCell_sum_error hAmbient wModulus residue family pattern
    assignment hAssignment
  have hAmbientReal : (0 : ℝ) < ambient := by positivity
  have hPowerReal : (0 : ℝ) < ambient ^ arity := pow_pos hAmbientReal _
  have hDivide := div_le_div_of_nonneg_right hRaw hPowerReal.le
  have hLeft :
      |((∑ point ∈ affineWrapCell hAmbient family pattern,
            intAssignmentIndicator assignment
              (shiftedRepresentativeFormValue wModulus residue family pattern point)) /
            ambient ^ arity) -
          ((affineWrapCell hAmbient family pattern).card / ambient ^ arity) *
            fixedPatternLocalDensity wModulus residue ambient family pattern assignment
              hAssignment| =
        |(∑ point ∈ affineWrapCell hAmbient family pattern,
            intAssignmentIndicator assignment
              (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
          (affineWrapCell hAmbient family pattern).card *
            fixedPatternLocalDensity wModulus residue ambient family pattern assignment
              hAssignment| / ambient ^ arity := by
    calc
      |((∑ point ∈ affineWrapCell hAmbient family pattern,
            intAssignmentIndicator assignment
              (shiftedRepresentativeFormValue wModulus residue family pattern point)) /
            ambient ^ arity) -
          ((affineWrapCell hAmbient family pattern).card / ambient ^ arity) *
            fixedPatternLocalDensity wModulus residue ambient family pattern assignment
              hAssignment| =
          |((∑ point ∈ affineWrapCell hAmbient family pattern,
              intAssignmentIndicator assignment
                (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
            (affineWrapCell hAmbient family pattern).card *
              fixedPatternLocalDensity wModulus residue ambient family pattern assignment
                hAssignment) / ambient ^ arity| := by
        congr 1
        field_simp
      _ = |(∑ point ∈ affineWrapCell hAmbient family pattern,
              intAssignmentIndicator assignment
                (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
            (affineWrapCell hAmbient family pattern).card *
              fixedPatternLocalDensity wModulus residue ambient family pattern assignment
                hAssignment| / ambient ^ arity := by
        rw [abs_div, abs_of_pos hPowerReal]
  rw [hLeft]
  calc
    |(∑ point ∈ affineWrapCell hAmbient family pattern,
          intAssignmentIndicator assignment
            (shiftedRepresentativeFormValue wModulus residue family pattern point)) -
        (affineWrapCell hAmbient family pattern).card *
          fixedPatternLocalDensity wModulus residue ambient family pattern assignment
            hAssignment| / ambient ^ arity ≤
        (2 * arity * assignmentLcm assignment * ambient ^ (arity - 1)) /
          ambient ^ arity := hDivide
    _ = 2 * arity * assignmentLcm assignment / ambient := by
      by_cases hArity : arity = 0
      · subst arity
        norm_num
      · have hExponent : arity - 1 + 1 = arity :=
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hArity)
        have hPower : (ambient : ℝ) ^ arity =
            ambient ^ (arity - 1) * ambient := by
          calc
            (ambient : ℝ) ^ arity = ambient ^ (arity - 1 + 1) := by rw [hExponent]
            _ = ambient ^ (arity - 1) * ambient := pow_succ _ _
        rw [hPower]
        field_simp

end Submission.SieveCellLattice
