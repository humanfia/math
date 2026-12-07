import Submission.QJRecurrenceData41
import Submission.QFinalCRTInjection41
import Submission.QPowerTable41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def jRecurrenceABound : Nat := 10 ^ 13
def jRecurrenceBBound : Nat := 10 ^ 19
def jRecurrenceDBound : Nat := 10 ^ 231

lemma jRecurrenceA_length : jRecurrenceA.length = 1765 := by decide
lemma jRecurrenceB_length : jRecurrenceB.length = 1765 := by decide
lemma jRecurrenceD_length : jRecurrenceD.length = 1765 := by decide

lemma jRecurrenceA_lt (x : Nat) (hx : x ∈ jRecurrenceA) :
    x < jRecurrenceABound := by
  have hall : jRecurrenceA.all (fun y => decide (y < jRecurrenceABound)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

lemma jRecurrenceB_lt (x : Nat) (hx : x ∈ jRecurrenceB) :
    x < jRecurrenceBBound := by
  have hall : jRecurrenceB.all (fun y => decide (y < jRecurrenceBBound)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

lemma jRecurrenceD_lt (x : Nat) (hx : x ∈ jRecurrenceD) :
    x < jRecurrenceDBound := by
  have hall : jRecurrenceD.all (fun y => decide (y < jRecurrenceDBound)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def jRecurrenceLeft : List Nat :=
  digitAdd jRecurrenceD (digitMul jRecurrenceA jRecurrenceD)

def jRecurrenceRight : List Nat :=
  digitAdd (digitMul jRecurrenceA powerDigits1)
    (digitMul jRecurrenceB powerDigits1)

lemma jRecurrenceLeft_lt (x : Nat) (hx : x ∈ jRecurrenceLeft) :
    x < jRecurrenceRadix := by
  have hD : ∀ z ∈ jRecurrenceD, z ≤ jRecurrenceDBound :=
    fun z hz => (jRecurrenceD_lt z hz).le
  have hA : ∀ z ∈ jRecurrenceA, z ≤ jRecurrenceABound :=
    fun z hz => (jRecurrenceA_lt z hz).le
  have hmul : ∀ z ∈ digitMul jRecurrenceA jRecurrenceD,
      z ≤ jRecurrenceA.length * jRecurrenceABound * jRecurrenceDBound :=
    fun z hz => mem_digitMul_le hA hD hz
  have hsum := mem_digitAdd_le hD hmul (by
    simpa only [jRecurrenceLeft] using hx)
  exact hsum.trans_lt (by
    norm_num [jRecurrenceA_length, jRecurrenceABound,
      jRecurrenceDBound, jRecurrenceRadix])

lemma jRecurrenceRight_lt (x : Nat) (hx : x ∈ jRecurrenceRight) :
    x < jRecurrenceRadix := by
  have hC : ∀ z ∈ powerDigits1, z ≤ 10 ^ 227 :=
    fun z hz => (powerDigits1_lt z hz).le.trans (by
      norm_num [powerBound1])
  have hA : ∀ z ∈ jRecurrenceA, z ≤ jRecurrenceABound :=
    fun z hz => (jRecurrenceA_lt z hz).le
  have hB : ∀ z ∈ jRecurrenceB, z ≤ jRecurrenceBBound :=
    fun z hz => (jRecurrenceB_lt z hz).le
  have hmulA : ∀ z ∈ digitMul jRecurrenceA powerDigits1,
      z ≤ jRecurrenceA.length * jRecurrenceABound * 10 ^ 227 :=
    fun z hz => mem_digitMul_le hA hC hz
  have hmulB : ∀ z ∈ digitMul jRecurrenceB powerDigits1,
      z ≤ jRecurrenceB.length * jRecurrenceBBound * 10 ^ 227 :=
    fun z hz => mem_digitMul_le hB hC hz
  have hsum := mem_digitAdd_le hmulA hmulB (by
    simpa only [jRecurrenceRight] using hx)
  exact hsum.trans_lt (by
    norm_num [jRecurrenceA_length, jRecurrenceB_length,
      jRecurrenceABound, jRecurrenceBBound, jRecurrenceRadix])

theorem jRecurrence_kronecker :
    let cCode := Nat.ofDigits jRecurrenceRadix powerDigits1
    let aCode := Nat.ofDigits jRecurrenceRadix jRecurrenceA
    let bCode := Nat.ofDigits jRecurrenceRadix jRecurrenceB
    let dCode := Nat.ofDigits jRecurrenceRadix jRecurrenceD
    (dCode + aCode * dCode) % jRecurrenceRadix ^ 1765 =
      (aCode * cCode + bCode * cCode) % jRecurrenceRadix ^ 1765 := by
  decide

theorem jRecurrence_pad_eq :
    padDigits 1765 jRecurrenceLeft =
      padDigits 1765 jRecurrenceRight := by
  apply padDigits_eq_of_ofDigits_mod_eq 1765 jRecurrenceRadix
  · norm_num [jRecurrenceRadix]
  · exact jRecurrenceLeft_lt
  · exact jRecurrenceRight_lt
  · rw [jRecurrenceLeft, jRecurrenceRight,
      ofDigits_digitAdd, ofDigits_digitMul,
      ofDigits_digitAdd, ofDigits_digitMul, ofDigits_digitMul]
    exact jRecurrence_kronecker

theorem jRecurrence_tsMul :
    tsAdd 1765
        (tsOfNatDigits 1765 jRecurrenceD)
        (tsMul 1765 (tsOfNatDigits 1765 jRecurrenceA)
          (tsOfNatDigits 1765 jRecurrenceD)) =
      tsAdd 1765
        (tsMul 1765 (tsOfNatDigits 1765 jRecurrenceA)
          (tsOfNatDigits 1765 powerDigits1))
        (tsMul 1765 (tsOfNatDigits 1765 jRecurrenceB)
          (tsOfNatDigits 1765 powerDigits1)) := by
  rw [tsMul_tsOfNatDigits, tsMul_tsOfNatDigits,
    tsMul_tsOfNatDigits, tsAdd_tsOfNatDigits,
    tsAdd_tsOfNatDigits]
  exact tsOfNatDigits_eq_of_padDigits_eq 1765 jRecurrence_pad_eq

end Submission.Helpers
