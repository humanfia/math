import Submission.Escalator.TableTwoLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers
open GeometryOfNumbers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem tableTwoRowFour_represents_two_mul {m : ℕ}
    (hrep : Represents oneTwoFiveCrossTernaryForm (m : ℤ)) :
    Represents TableTwoRow.rowFour.form (2 * m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![-x 0, -x 1 - x 2, x 2], ?_⟩
  rw [evalQ_oneTwoFiveCrossTernaryForm] at hx
  simp [TableTwoRow.form, evalQ, Fin.sum_univ_three]
  nlinarith [hx]

private theorem odd_half_of_squarefree_even (u : ℕ)
    (hsquarefree : Squarefree (u + u)) : Odd u := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
  apply hsquarefree 2 Nat.prime_two
  obtain ⟨v, rfl⟩ := heven
  refine ⟨v, ?_⟩
  norm_num [pow_two]
  ring

private theorem odd_mod_eight_cases {u : ℕ} (hu : Odd u) :
    u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
  have hlt := Nat.mod_lt u (by norm_num : 0 < 8)
  have hmodTwo : (u % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd u (by norm_num : 2 ∣ 8)]
    exact Nat.odd_iff.mp hu
  omega

theorem tableTwoRowFour_even_engine :
    ∀ m : ℕ, 0 < m → Squarefree m → Even m →
      ¬ Represents TableTwoRow.rowFour.form (m : ℤ) → TableTwoRow.rowFour.bound < m →
      ∃ t : ℕ, t ∈ TableTwoRow.rowFour.subtractors ∧
        TableTwoRow.rowFour.complement * t ^ 2 < m ∧
        Represents TableTwoRow.rowFour.form
          ((m - TableTwoRow.rowFour.complement * t ^ 2 : ℕ) : ℤ) := by
  intro m _hmpos hsquarefree heven _hnotParent hbound
  obtain ⟨u, rfl⟩ := heven
  have hbound' : 3087 < u + u := by
    have : 11340 < u + u := by
      simpa [TableTwoRow.bound] using hbound
    omega
  have huodd : Odd u := odd_half_of_squarefree_even u hsquarefree
  rcases odd_mod_eight_cases huodd with hu | hu | hu | hu
  · refine ⟨2, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · simp [TableTwoRow.complement]
      omega
    · have huEq := Nat.mod_add_div u 8
      have hmod : (u - 180) % 8 = 5 := by omega
      have hnot := not_three_square_exception_of_mod_eight
        (m := u - 180) (by omega) (by omega) (by omega)
      have hrep := tableTwoRowFour_represents_two_mul
        (oneTwoFiveCrossTernaryForm_represents_of_not_exception (u - 180) hnot)
      convert hrep using 1
      norm_num [TableTwoRow.complement]
      omega
  · refine ⟨1, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · simp [TableTwoRow.complement]
      omega
    · have huEq := Nat.mod_add_div u 8
      have hmod : (u - 45) % 8 = 6 := by omega
      have hnot := not_three_square_exception_of_mod_eight
        (m := u - 45) (by omega) (by omega) (by omega)
      have hrep := tableTwoRowFour_represents_two_mul
        (oneTwoFiveCrossTernaryForm_represents_of_not_exception (u - 45) hnot)
      convert hrep using 1
      norm_num [TableTwoRow.complement]
      omega
  · refine ⟨2, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · simp [TableTwoRow.complement]
      omega
    · have huEq := Nat.mod_add_div u 8
      have hmod : (u - 180) % 8 = 1 := by omega
      have hnot := not_three_square_exception_of_mod_eight
        (m := u - 180) (by omega) (by omega) (by omega)
      have hrep := tableTwoRowFour_represents_two_mul
        (oneTwoFiveCrossTernaryForm_represents_of_not_exception (u - 180) hnot)
      convert hrep using 1
      norm_num [TableTwoRow.complement]
      omega
  · refine ⟨2, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · simp [TableTwoRow.complement]
      omega
    · have huEq := Nat.mod_add_div u 8
      have hmod : (u - 180) % 8 = 3 := by omega
      have hnot := not_three_square_exception_of_mod_eight
        (m := u - 180) (by omega) (by omega) (by omega)
      have hrep := tableTwoRowFour_represents_two_mul
        (oneTwoFiveCrossTernaryForm_represents_of_not_exception (u - 180) hnot)
      convert hrep using 1
      norm_num [TableTwoRow.complement]
      omega


def TableTwoRowFourOddEngine : Prop :=
  ∀ m : ℕ, 0 < m → Squarefree m → Odd m →
    ¬ Represents sevenAdicTernaryForm (m : ℤ) → TableTwoRow.rowFour.bound < m →
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6] ∧ 315 * t ^ 2 < m ∧
      Represents sevenAdicTernaryForm ((m - 315 * t ^ 2 : ℕ) : ℤ)


theorem tableTwoRowFour_engine_of_odd
    (hodd : TableTwoRowFourOddEngine) : TableTwoRow.rowFour.Engine := by
  exact ⟨tableTwoRowFour_even_engine, hodd⟩


theorem all_tableTwo_engines_of_reduced
    (hrowOne : TableTwoRow.rowOne.Engine)
    (hrowTwo : TableTwoRow.rowTwo.Engine)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine)
    (hrowFive : TableTwoRow.rowFive.Engine) :
    ∀ row : TableTwoRow, row.Engine := by
  intro row
  cases row with
  | rowOne => exact hrowOne
  | rowTwo => exact hrowTwo
  | rowThree => exact hrowThree
  | rowFour => exact tableTwoRowFour_engine_of_odd hrowFourOdd
  | rowFive => exact hrowFive


theorem universal_of_critical_and_reduced_engines {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdicEngine : SevenAdicTableOneEngine)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowOne : TableTwoRow.rowOne.Engine)
    (hrowTwo : TableTwoRow.rowTwo.Engine)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine)
    (hrowFive : TableTwoRow.rowFive.Engine) :
    IsUniversal Q := by
  exact universal_of_critical_and_all_engines hQ hcritical honeOneThreeRegular
    hsevenAdicEngine honeTwoFiveRegular
    (all_tableTwo_engines_of_reduced hrowOne hrowTwo hrowThree hrowFourOdd hrowFive)

end Submission.Escalator
