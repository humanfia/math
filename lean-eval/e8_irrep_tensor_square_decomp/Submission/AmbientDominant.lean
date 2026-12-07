import Submission.E8KillingData

namespace Submission.AmbientDominant

open Submission.E8RootSystem

abbrev Label := Fin 8 → ℕ

/-- The inverse E₈ Cartan matrix in the numbering used by `CartanMatrix.E₈`. -/
def inverseCartan : Matrix (Fin 8) (Fin 8) ℕ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
     5, 8, 10, 15, 12, 9, 6, 3;
     7, 10, 14, 20, 16, 12, 8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
     8, 12, 16, 24, 20, 15, 10, 5;
     6, 9, 12, 18, 15, 12, 8, 4;
     4, 6, 8, 12, 10, 8, 6, 3;
     2, 3, 4, 6, 5, 4, 3, 2]

def normForm (l : Label) : ℕ :=
  ∑ i, ∑ j, inverseCartan i j * l i * l j

/-- A coordinate bound implied by lying below three times the adjoint highest weight.
The first inverse-Cartan row already cuts out the ten possible dominant labels. -/
def BelowTripleHighest (l : Label) : Prop :=
  4 * l 0 + (5 * l 1 + (7 * l 2 + (10 * l 3 + (8 * l 4 +
      (6 * l 5 + (4 * l 6 + 2 * l 7)))))) ≤ 6

def labelTotal (l : Label) : ℕ :=
  l 0 + l 1 + l 2 + l 3 + l 4 + l 5 + l 6 + l 7

theorem labelTotal_eq_sum (l : Label) :
    labelTotal l = ∑ i, l i := by
  simp [labelTotal, Fin.sum_univ_succ]
  omega

def dominantLabels : List Label :=
  [![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 3],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1]]

theorem dominantLabels_nodup : dominantLabels.Nodup := by
  decide

theorem two_le_inverseCartan (i j : Fin 8) :
    2 ≤ inverseCartan i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem twice_sum_sq_le_normForm (l : Label) :
    2 * (∑ i, l i) * (∑ i, l i) ≤ normForm l := by
  calc
    2 * (∑ i, l i) * (∑ i, l i) =
        ∑ i, ∑ j, 2 * l i * l j := by
      symm
      calc
        (∑ i, ∑ j, 2 * l i * l j) =
            ∑ i, l i * (2 * ∑ j, l j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = (∑ i, l i) * (2 * ∑ j, l j) := by
          rw [Finset.sum_mul]
        _ = 2 * (∑ i, l i) * (∑ i, l i) := by ring
    _ ≤ normForm l := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_assoc] using
        Nat.mul_le_mul_right (l i * l j) (two_le_inverseCartan i j)

theorem sum_le_three_of_normForm_le (l : Label) (h : normForm l ≤ 18) :
    labelTotal l ≤ 3 := by
  have hlower := twice_sum_sq_le_normForm l
  rw [labelTotal_eq_sum]
  nlinarith

set_option maxHeartbeats 0 in
theorem mem_dominantLabels_of_sum_le_three (l : Label)
    (_hsum : labelTotal l ≤ 3) (_hnorm : normForm l ≤ 18)
    (hbelow : BelowTripleHighest l) :
    l ∈ dominantLabels := by
  unfold BelowTripleHighest at hbelow
  have hcases :
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 0) ∨
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 1) ∨
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 2) ∨
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 3) ∨
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 1 ∧ l 7 = 0) ∨
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 1 ∧ l 7 = 1) ∨
      (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 1 ∧ l 6 = 0 ∧ l 7 = 0) ∨
      (l 0 = 0 ∧ l 1 = 1 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 0) ∨
      (l 0 = 1 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 0) ∨
      (l 0 = 1 ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = 0 ∧
        l 4 = 0 ∧ l 5 = 0 ∧ l 6 = 0 ∧ l 7 = 1) := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · have hl : l = ![0, 0, 0, 0, 0, 0, 0, 0] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 0, 0, 0, 0, 0, 0, 1] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 0, 0, 0, 0, 0, 0, 2] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 0, 0, 0, 0, 0, 0, 3] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 0, 0, 0, 0, 0, 1, 0] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 0, 0, 0, 0, 0, 1, 1] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 0, 0, 0, 0, 1, 0, 0] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![0, 1, 0, 0, 0, 0, 0, 0] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![1, 0, 0, 0, 0, 0, 0, 0] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide
  · have hl : l = ![1, 0, 0, 0, 0, 0, 0, 1] := by
      funext i
      fin_cases i <;> simp_all
    rw [hl]
    decide

end Submission.AmbientDominant
