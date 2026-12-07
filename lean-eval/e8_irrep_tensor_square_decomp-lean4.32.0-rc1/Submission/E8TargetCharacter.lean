import Submission.E8TargetCharacterRecurrence

namespace Submission.E8TargetCharacter

open Submission.E8RecurrenceCertificate

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rowEvaluation_expectedRow (d : Fin 10) :
    rowEvaluationHom (expectedRow d) =
      ∑ n : Fin 10,
        (expectedCoefficient d n : ℂ) * (multiplicities n : ℂ) := by
  change rowEvaluation (expectedRow d) = _
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  have hget : (expectedRow d).get n = expectedCoefficient d n := by
    fin_cases n <;> rfl
  rw [hget]

theorem recurrence_expected (d : Fin 10) :
    (expectedLhsCoefficient d : ℂ) * (multiplicities d : ℂ) =
      ∑ n : Fin 10,
        (expectedCoefficient d n : ℂ) * (multiplicities n : ℂ) := by
  rw [← lhsCoefficient_eq_expected]
  calc
    (lhsCoefficient d : ℂ) * (multiplicities d : ℂ) =
        rowEvaluationHom (rhsRow d) := recurrence_row d
    _ = rowEvaluationHom (expectedRow d) := by
      rw [rhsRow_eq_expected]
    _ = _ := rowEvaluation_expectedRow d

def coefficientZero : Fin 10 → ℤ :=
  ![0, 480, 960, 1440, 0, 0, 0, 0, 0, 0]

def coefficientOne : Fin 10 → ℤ :=
  ![0, 0, 8, 12, 336, 560, 0, 0, 252, 504]

def coefficientTwo : Fin 10 → ℤ :=
  ![0, 0, 0, 12, 0, 448, 0, 0, 0, 252]

def coefficientThree : Fin 10 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def coefficientFour : Fin 10 → ℤ :=
  ![0, 0, 4, 0, 0, 28, 216, 144, 0, 324]

def coefficientFive : Fin 10 → ℤ :=
  ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0]

def coefficientSix : Fin 10 → ℤ :=
  ![0, 0, 0, 0, 0, 12, 0, 0, 0, 0]

def coefficientSeven : Fin 10 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 336, 0, 0, 112]

def coefficientEight : Fin 10 → ℤ :=
  ![0, 0, 0, 0, 168, 0, 336, 384, 0, 112]

def coefficientNine : Fin 10 → ℤ :=
  ![0, 0, 0, 0, 0, 72, 120, 0, 0, 0]

theorem expectedCoefficient_zero (n : Fin 10) :
    expectedCoefficient 0 n = coefficientZero n := by
  fin_cases n <;> decide

theorem expectedCoefficient_one (n : Fin 10) :
    expectedCoefficient 1 n = coefficientOne n := by
  fin_cases n <;> decide

theorem expectedCoefficient_two (n : Fin 10) :
    expectedCoefficient 2 n = coefficientTwo n := by
  fin_cases n <;> decide

theorem expectedCoefficient_three (n : Fin 10) :
    expectedCoefficient 3 n = coefficientThree n := by
  fin_cases n <;> decide

theorem expectedCoefficient_four (n : Fin 10) :
    expectedCoefficient 4 n = coefficientFour n := by
  fin_cases n <;> decide

theorem expectedCoefficient_five (n : Fin 10) :
    expectedCoefficient 5 n = coefficientFive n := by
  fin_cases n <;> decide

theorem expectedCoefficient_six (n : Fin 10) :
    expectedCoefficient 6 n = coefficientSix n := by
  fin_cases n <;> decide

theorem expectedCoefficient_seven (n : Fin 10) :
    expectedCoefficient 7 n = coefficientSeven n := by
  fin_cases n <;> decide

theorem expectedCoefficient_eight (n : Fin 10) :
    expectedCoefficient 8 n = coefficientEight n := by
  fin_cases n <;> decide

theorem expectedCoefficient_nine (n : Fin 10) :
    expectedCoefficient 9 n = coefficientNine n := by
  fin_cases n <;> decide

theorem expectedLhsCoefficient_zero : expectedLhsCoefficient 0 = 160 := by
  decide

theorem expectedLhsCoefficient_one : expectedLhsCoefficient 1 = 100 := by
  decide

theorem expectedLhsCoefficient_two : expectedLhsCoefficient 2 = 36 := by
  decide

theorem expectedLhsCoefficient_three : expectedLhsCoefficient 3 = -32 := by
  decide

theorem expectedLhsCoefficient_four : expectedLhsCoefficient 4 = 40 := by
  decide

theorem expectedLhsCoefficient_five : expectedLhsCoefficient 5 = -26 := by
  decide

theorem expectedLhsCoefficient_six : expectedLhsCoefficient 6 = -20 := by
  decide

theorem expectedLhsCoefficient_seven : expectedLhsCoefficient 7 = 16 := by
  decide

theorem expectedLhsCoefficient_eight : expectedLhsCoefficient 8 = 64 := by
  decide

theorem expectedLhsCoefficient_nine : expectedLhsCoefficient 9 = 0 := by
  decide

theorem recurrence_nat_zero :
    160 * multiplicities 0 =
      480 * multiplicities 1 + 960 * multiplicities 2 +
        1440 * multiplicities 3 := by
  have h := recurrence_expected 0
  rw [expectedLhsCoefficient_zero] at h
  simp_rw [expectedCoefficient_zero] at h
  norm_num [coefficientZero,
    Fin.sum_univ_succ] at h
  have h' : 160 * multiplicities 0 =
      480 * multiplicities 1 +
        (960 * multiplicities 2 + 1440 * multiplicities 3) := by
    exact_mod_cast h
  simpa only [add_assoc] using h'

theorem recurrence_nat_one :
    100 * multiplicities 1 =
      8 * multiplicities 2 + 12 * multiplicities 3 +
        336 * multiplicities 4 + 560 * multiplicities 5 +
          252 * multiplicities 8 + 504 * multiplicities 9 := by
  have h := recurrence_expected 1
  rw [expectedLhsCoefficient_one] at h
  simp_rw [expectedCoefficient_one] at h
  norm_num [coefficientOne,
    Fin.sum_univ_succ] at h
  have h' : 100 * multiplicities 1 =
      8 * multiplicities 2 +
        (12 * multiplicities 3 +
          (336 * multiplicities 4 +
            (560 * multiplicities 5 +
              (252 * multiplicities 8 + 504 * multiplicities 9)))) := by
    exact_mod_cast h
  simpa only [add_assoc] using h'

theorem recurrence_nat_two :
    36 * multiplicities 2 =
      12 * multiplicities 3 + 448 * multiplicities 5 +
        252 * multiplicities 9 := by
  have h := recurrence_expected 2
  rw [expectedLhsCoefficient_two] at h
  simp_rw [expectedCoefficient_two] at h
  norm_num [coefficientTwo,
    Fin.sum_univ_succ] at h
  have h' : 36 * multiplicities 2 =
      12 * multiplicities 3 +
        (448 * multiplicities 5 + 252 * multiplicities 9) := by
    exact_mod_cast h
  simpa only [add_assoc] using h'

theorem recurrence_nat_three : 32 * multiplicities 3 = 0 := by
  have h := recurrence_expected 3
  rw [expectedLhsCoefficient_three] at h
  simp_rw [expectedCoefficient_three] at h
  norm_num [coefficientThree,
    Fin.sum_univ_succ] at h
  omega

theorem recurrence_nat_four :
    40 * multiplicities 4 =
      4 * multiplicities 2 + 28 * multiplicities 5 +
        216 * multiplicities 6 + 144 * multiplicities 7 +
          324 * multiplicities 9 := by
  have h := recurrence_expected 4
  rw [expectedLhsCoefficient_four] at h
  simp_rw [expectedCoefficient_four] at h
  norm_num [coefficientFour,
    Fin.sum_univ_succ] at h
  have h' : 40 * multiplicities 4 =
      4 * multiplicities 2 +
        (28 * multiplicities 5 +
          (216 * multiplicities 6 +
            (144 * multiplicities 7 + 324 * multiplicities 9))) := by
    exact_mod_cast h
  simpa only [add_assoc] using h'

theorem recurrence_nat_five :
    26 * multiplicities 5 + 6 * multiplicities 3 = 0 := by
  have h := recurrence_expected 5
  rw [expectedLhsCoefficient_five] at h
  simp_rw [expectedCoefficient_five] at h
  norm_num [coefficientFive,
    Fin.sum_univ_succ] at h
  rw [show (Fin.succ (2 : Fin 9) : Fin 10) = 3 by decide] at h
  have h' : (26 : ℂ) * (multiplicities 5 : ℂ) +
      6 * (multiplicities 3 : ℂ) = 0 := by
    linear_combination -h
  exact_mod_cast h'

theorem recurrence_nat_six :
    20 * multiplicities 6 + 12 * multiplicities 5 = 0 := by
  have h := recurrence_expected 6
  rw [expectedLhsCoefficient_six] at h
  simp_rw [expectedCoefficient_six] at h
  norm_num [coefficientSix,
    Fin.sum_univ_succ] at h
  rw [show ((2 : Fin 7).succ.succ.succ : Fin 10) = 5 by decide] at h
  have h' : (20 : ℂ) * (multiplicities 6 : ℂ) +
      12 * (multiplicities 5 : ℂ) = 0 := by
    linear_combination -h
  exact_mod_cast h'

theorem recurrence_nat_seven :
    16 * multiplicities 7 =
      336 * multiplicities 6 + 112 * multiplicities 9 := by
  have h := recurrence_expected 7
  rw [expectedLhsCoefficient_seven] at h
  simp_rw [expectedCoefficient_seven] at h
  norm_num [coefficientSeven,
    Fin.sum_univ_succ] at h
  exact_mod_cast h

theorem recurrence_nat_eight :
    64 * multiplicities 8 =
      168 * multiplicities 4 + 336 * multiplicities 6 +
        384 * multiplicities 7 + 112 * multiplicities 9 := by
  have h := recurrence_expected 8
  rw [expectedLhsCoefficient_eight] at h
  simp_rw [expectedCoefficient_eight] at h
  norm_num [coefficientEight,
    Fin.sum_univ_succ] at h
  have h' : 64 * multiplicities 8 =
      168 * multiplicities 4 +
        (336 * multiplicities 6 +
          (384 * multiplicities 7 + 112 * multiplicities 9)) := by
    exact_mod_cast h
  simpa only [add_assoc] using h'

theorem recurrence_nat_nine :
    72 * multiplicities 5 + 120 * multiplicities 6 = 0 := by
  have h := recurrence_expected 9
  rw [expectedLhsCoefficient_nine] at h
  simp_rw [expectedCoefficient_nine] at h
  norm_num [coefficientNine,
    Fin.sum_univ_succ] at h
  exact_mod_cast h.symm

theorem multiplicities_values :
    multiplicities 0 = 1407 ∧ multiplicities 1 = 455 ∧
      multiplicities 2 = 7 ∧ multiplicities 3 = 0 ∧
        multiplicities 4 = 34 ∧ multiplicities 5 = 0 ∧
          multiplicities 6 = 0 ∧ multiplicities 7 = 7 ∧
            multiplicities 8 = 133 ∧ multiplicities 9 = 1 :=
  TargetCharacterData.ambient_multiplicities_of_freudenthal
    (multiplicities 0) (multiplicities 1) (multiplicities 2)
    (multiplicities 3) (multiplicities 4) (multiplicities 5)
    (multiplicities 6) (multiplicities 7) (multiplicities 8)
    (multiplicities 9) multiplicities_nine recurrence_nat_zero
    recurrence_nat_one recurrence_nat_two recurrence_nat_three
    recurrence_nat_four recurrence_nat_five recurrence_nat_six
    recurrence_nat_seven recurrence_nat_eight recurrence_nat_nine

theorem multiplicities_eq_expected :
    multiplicities = ![1407, 455, 7, 0, 34, 0, 0, 7, 133, 1] := by
  funext d
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    multiplicities_values
  fin_cases d <;> simp_all

end

end Submission.E8TargetCharacter
