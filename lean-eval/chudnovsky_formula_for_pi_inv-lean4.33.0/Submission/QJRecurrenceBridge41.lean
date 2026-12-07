import Submission.QFormalRecurrence41
import Submission.QJRecurrenceData41

namespace Submission.Helpers

open PowerSeries

set_option maxRecDepth 100000

lemma representsInt_jRecurrenceAFormula
    (hA : jRecurrenceAFormula = jRecurrenceA) :
    RepresentsInt 1765 (tsOfNatDigits 1765 jRecurrenceA)
      (e4FormalInt - 1) := by
  refine ⟨by simp only [tsOfNatDigits, Array.size_ofFn], ?_⟩
  intro i hi
  rw [tsGet_tsOfNatDigits _ hi]
  have hgetA := congrArg (fun xs : List Nat => xs.getD i 0) hA
  rw [← hgetA]
  have hgetD : jRecurrenceAFormula.getD i 0 =
      if i = 0 then 0 else 240 * ArithmeticFunction.sigma 3 i := by
    change ((List.range 1765).map fun n =>
      if n = 0 then 0 else 240 * ArithmeticFunction.sigma 3 n).getD i 0 = _
    have hlen : i < ((List.range 1765).map fun n =>
        if n = 0 then 0 else 240 * ArithmeticFunction.sigma 3 n).length := by
      simpa only [List.length_map, List.length_range] using hi
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_map]
    rw [List.getElem_range (by
      simpa only [List.length_range] using hi)]
  rw [hgetD]
  by_cases hi0 : i = 0 <;> simp [e4FormalInt, hi0]

lemma representsInt_jRecurrenceBFormula
    (hB : jRecurrenceBFormula = jRecurrenceB) :
    RepresentsInt 1765 (tsOfNatDigits 1765 jRecurrenceB)
      (1 - e6FormalInt) := by
  refine ⟨by simp only [tsOfNatDigits, Array.size_ofFn], ?_⟩
  intro i hi
  rw [tsGet_tsOfNatDigits _ hi]
  have hgetB := congrArg (fun xs : List Nat => xs.getD i 0) hB
  rw [← hgetB]
  have hgetD : jRecurrenceBFormula.getD i 0 =
      if i = 0 then 0 else 504 * ArithmeticFunction.sigma 5 i := by
    change ((List.range 1765).map fun n =>
      if n = 0 then 0 else 504 * ArithmeticFunction.sigma 5 n).getD i 0 = _
    have hlen : i < ((List.range 1765).map fun n =>
        if n = 0 then 0 else 504 * ArithmeticFunction.sigma 5 n).length := by
      simpa only [List.length_map, List.length_range] using hi
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_map]
    rw [List.getElem_range (by
      simpa only [List.length_range] using hi)]
  rw [hgetD]
  by_cases hi0 : i = 0 <;> simp [e6FormalInt, hi0]

lemma representsInt_jRecurrenceDFormula
    (hD : jRecurrenceDFormula = jRecurrenceD) :
    RepresentsInt 1765 (tsOfNatDigits 1765 jRecurrenceD)
      (auxEulerDerivInt positiveJRegularFormalInt) := by
  refine ⟨by simp only [tsOfNatDigits, Array.size_ofFn], ?_⟩
  intro i hi
  rw [tsGet_tsOfNatDigits _ hi, coeff_auxEulerDerivInt]
  have hgetDspec := congrArg (fun xs : List Nat => xs.getD i 0) hD
  rw [← hgetDspec]
  have hlen : i < (List.zipWith (fun n c => n * c)
      (List.range 1765) powerDigits1).length := by
    simp only [List.length_zipWith, List.length_range, powerDigits1_length]
    omega
  have hgetD : jRecurrenceDFormula.getD i 0 = i * powerDigits1[i] := by
    change (List.zipWith (fun n c => n * c)
      (List.range 1765) powerDigits1).getD i 0 = _
    rw [List.getD_eq_getElem _ _ hlen]
    rw [List.getElem_zipWith]
    rw [List.getElem_range (by
      simpa only [List.length_range] using hi)]
    rfl
  rw [hgetD]
  simp only [positiveJRegularFormalInt, PowerSeries.coeff_mk]
  rw [List.getD_eq_getElem powerDigits1 0
    (by simpa only [powerDigits1_length] using hi)]
  push_cast
  rfl

/-- Convert the materialized positive recurrence certificate to its formal-series form. -/
theorem positiveJRegularFormalInt_recurrence_of_tsMul
    (hA : jRecurrenceAFormula = jRecurrenceA)
    (hB : jRecurrenceBFormula = jRecurrenceB)
    (hD : jRecurrenceDFormula = jRecurrenceD)
    (hrec :
      tsAdd 1765
          (tsOfNatDigits 1765 jRecurrenceD)
          (tsMul 1765
            (tsOfNatDigits 1765 jRecurrenceA)
            (tsOfNatDigits 1765 jRecurrenceD)) =
        tsAdd 1765
          (tsMul 1765
            (tsOfNatDigits 1765 jRecurrenceA)
            (tsOfNatDigits 1765 powerDigits1))
          (tsMul 1765
            (tsOfNatDigits 1765 jRecurrenceB)
            (tsOfNatDigits 1765 powerDigits1))) :
    PrefixEqInt 1765
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt)
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt) := by
  have hArep := representsInt_jRecurrenceAFormula hA
  have hBrep := representsInt_jRecurrenceBFormula hB
  have hDrep := representsInt_jRecurrenceDFormula hD
  have hCrep := representsInt_positiveJRegularSeries 1765
  have hleftRep0 := representsInt_add hDrep
    (representsInt_mul hArep hDrep)
  have hleftRep : RepresentsInt 1765
      (tsAdd 1765
        (tsOfNatDigits 1765 jRecurrenceD)
        (tsMul 1765
          (tsOfNatDigits 1765 jRecurrenceA)
          (tsOfNatDigits 1765 jRecurrenceD)))
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt) := by
    convert hleftRep0 using 1
    ring
  have hrightRep0 := representsInt_add
    (representsInt_mul hArep hCrep)
    (representsInt_mul hBrep hCrep)
  rw [show
      (e4FormalInt - 1) * positiveJRegularFormalInt +
          (1 - e6FormalInt) * positiveJRegularFormalInt =
        (e4FormalInt - e6FormalInt) * positiveJRegularFormalInt by ring]
    at hrightRep0
  have hrightRep : RepresentsInt 1765
      (tsAdd 1765
        (tsMul 1765
          (tsOfNatDigits 1765 jRecurrenceA)
          (tsOfNatDigits 1765 powerDigits1))
        (tsMul 1765
          (tsOfNatDigits 1765 jRecurrenceB)
          (tsOfNatDigits 1765 powerDigits1)))
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt) := by
    simpa only [jRegularSeries] using hrightRep0
  intro i hi
  have hget := congrArg (fun a : TruncatedSeries => tsGet a i) hrec
  exact (hleftRep.2 i hi).trans (hget.trans (hrightRep.2 i hi).symm)

end Submission.Helpers
