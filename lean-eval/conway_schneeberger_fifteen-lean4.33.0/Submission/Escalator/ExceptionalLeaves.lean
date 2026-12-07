import Submission.Escalator.RegularTernaryObstructions
import Submission.Escalator.SixScaledParentLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open GeometryOfNumbers

private theorem not_six_mul_three_square_exception_of_mod_sixtyFour_48 {m : ℕ}
    (hm : m % 64 = 48) : ¬ is_three_square_exception (6 * m) := by
  rintro ⟨a, k, heq⟩
  cases a with
  | zero => omega
  | succ a =>
      cases a with
      | zero =>
          norm_num [pow_succ] at heq
          omega
      | succ a =>
          cases a with
          | zero =>
              norm_num [pow_succ] at heq
              omega
          | succ a =>
              let q := 4 ^ a * (8 * k + 7)
              have heq' : 6 * m = 64 * q := by
                calc
                  6 * m = 4 ^ a * 4 * 4 * 4 * (8 * k + 7) := by
                    simpa [pow_succ] using heq
                  _ = 64 * q := by simp [q]; ring
              have hmod := Nat.mod_add_div m 64
              omega

private theorem six_mul_exception_cases {m : ℕ}
    (hexception : is_three_square_exception (6 * m)) :
    m % 16 = 10 ∨ m % 64 = 40 ∨ m % 16 = 0 := by
  obtain ⟨a, k, heq⟩ := hexception
  cases a with
  | zero => omega
  | succ a =>
      cases a with
      | zero =>
          norm_num [pow_succ] at heq
          left
          have hmod := Nat.mod_add_div m 16
          omega
      | succ a =>
          cases a with
          | zero =>
              norm_num [pow_succ] at heq
              right
              left
              have hmod := Nat.mod_add_div m 64
              omega
          | succ a =>
              right
              right
              let q := 4 ^ a * (8 * k + 7)
              have heq' : 6 * m = 64 * q := by
                calc
                  6 * m = 4 ^ a * 4 * 4 * 4 * (8 * k + 7) := by
                    simpa [pow_succ] using heq
                  _ = 64 * q := by simp [q]; ring
              have hdiv : 16 ∣ 3 * m := by
                refine ⟨2 * q, ?_⟩
                omega
              have hmdiv : 16 ∣ m :=
                (show Nat.Coprime 16 3 by norm_num).dvd_of_dvd_mul_left hdiv
              exact Nat.dvd_iff_mod_eq_zero.mp hmdiv

theorem evalQ_exceptionalFormOne_decomposition (x y z t : ℤ) :
    evalQ exceptionalFormOne ![x, y - t, z, 2 * t] =
      evalQ oneTwoThreeTernaryForm ![x, y, z] + 14 * t ^ 2 := by
  simp [exceptionalFormOne, oneTwoThreeTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

theorem exceptionalFormOne_represents_parent {m : ℕ}
    (hrep : Represents oneTwoThreeTernaryForm (m : ℤ)) :
    Represents exceptionalFormOne (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [show ![x 0, x 1, x 2, 0] = ![x 0, x 1 - 0, x 2, 2 * 0] by
    ext i
    fin_cases i <;> simp]
  rw [evalQ_exceptionalFormOne_decomposition]
  simp
  have heta : ![x 0, x 1, x 2] = x := by
    ext i
    fin_cases i <;> rfl
  rw [heta, hx]

theorem exceptionalFormOne_represents_of_subtract (m t : ℕ)
    (hlt : 14 * t ^ 2 < m)
    (hrep : Represents oneTwoThreeTernaryForm ((m - 14 * t ^ 2 : ℕ) : ℤ)) :
    Represents exceptionalFormOne (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![x 0, x 1 - t, x 2, 2 * t], ?_⟩
  rw [evalQ_exceptionalFormOne_decomposition]
  have heta : ![x 0, x 1, x 2] = x := by
    ext i
    fin_cases i <;> rfl
  rw [heta, hx]
  exact_mod_cast Nat.sub_add_cancel hlt.le

theorem exceptionalFormOne_represents_every_other_positive :
    ∀ m : ℕ, 0 < m → m ≠ 10 → Represents exceptionalFormOne (m : ℤ) := by
  intro m hm hne
  by_cases hparent : ¬ is_three_square_exception (6 * m)
  · exact exceptionalFormOne_represents_parent
      (oneTwoThreeTernaryForm_represents_of_not_exception m hparent)
  have hexception : is_three_square_exception (6 * m) := Classical.not_not.mp hparent
  rcases six_mul_exception_cases hexception with hmod16 | hmod64 | hmod16
  · have hlt : 14 < m := by omega
    apply exceptionalFormOne_represents_of_subtract m 1 (by simpa using hlt)
    apply oneTwoThreeTernaryForm_represents_of_not_exception
    apply not_six_mul_three_square_exception_of_mod_sixteen <;> omega
  · by_cases heq : m = 40
    · subst m
      exact ⟨![2, 0, 0, 3], by decide⟩
    · have hlt : 56 < m := by omega
      apply exceptionalFormOne_represents_of_subtract m 2 (by norm_num; omega)
      apply oneTwoThreeTernaryForm_represents_of_not_exception
      apply not_six_mul_three_square_exception_of_mod_sixtyFour_48
      omega
  · have hlt : 14 < m := by omega
    apply exceptionalFormOne_represents_of_subtract m 1 (by simpa using hlt)
    apply oneTwoThreeTernaryForm_represents_of_not_exception
    apply not_six_mul_three_square_exception_of_mod_sixteen <;> omega

theorem exceptionalFormOneCertificate_represents_every_other_positive :
    ExceptionalQuaternaryCertificate.RepresentsEveryOtherPositive
      ⟨exceptionalFormOne, 10⟩ :=
  exceptionalFormOne_represents_every_other_positive

theorem evalQ_exceptionalFormTwo_decomposition (x y z t : ℤ) :
    evalQ exceptionalFormTwo ![x, y - 5 * t, 10 * t, z - 2 * t] =
      evalQ oneTwoFiveTernaryForm ![x, y, z] + 330 * t ^ 2 := by
  simp [exceptionalFormTwo, oneTwoFiveTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_exceptionalFormThree_decomposition (x y z t : ℤ) :
    evalQ exceptionalFormThree ![x, y - 5 * t, 10 * t, z - 2 * t] =
      evalQ oneTwoFiveTernaryForm ![x, y, z] + 430 * t ^ 2 := by
  simp [exceptionalFormThree, oneTwoFiveTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_exceptionalFormFour_decomposition (x y z t : ℤ) :
    evalQ exceptionalFormFour ![x, y, z, t] =
      evalQ oneTwoFiveTernaryForm ![x, y, z] + 5 * t ^ 2 := by
  simp [exceptionalFormFour, oneTwoFiveTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_exceptionalFormFive_decomposition (x y z t : ℤ) :
    evalQ exceptionalFormFive ![x, y - 5 * t, z - 4 * t, 10 * t] =
      evalQ oneTwoFiveTernaryForm ![x, y, z] + 670 * t ^ 2 := by
  simp [exceptionalFormFive, oneTwoFiveTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

theorem evalQ_exceptionalFormSix_decomposition (x y z t : ℤ) :
    evalQ exceptionalFormSix ![x, y - 5 * t, z - 2 * t, 10 * t] =
      evalQ oneTwoFiveTernaryForm ![x, y, z] + 830 * t ^ 2 := by
  simp [exceptionalFormSix, oneTwoFiveTernaryForm, evalQ,
    Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

private theorem represents_oneTwoFive_decomposition_of_subtract
    {form : Matrix (Fin 4) (Fin 4) ℤ} (complement : ℕ)
    (embed : (Fin 3 → ℤ) → ℤ → Fin 4 → ℤ)
    (heval : ∀ x t, evalQ form (embed x t) =
      evalQ oneTwoFiveTernaryForm x + complement * t ^ 2)
    (m t : ℕ) (hlt : complement * t ^ 2 < m)
    (hrep : Represents oneTwoFiveTernaryForm
      ((m - complement * t ^ 2 : ℕ) : ℤ)) : Represents form (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨embed x t, ?_⟩
  rw [heval, hx]
  exact_mod_cast Nat.sub_add_cancel hlt.le

theorem exceptionalFormTwo_represents_of_subtract (m t : ℕ)
    (hlt : 330 * t ^ 2 < m)
    (hrep : Represents oneTwoFiveTernaryForm ((m - 330 * t ^ 2 : ℕ) : ℤ)) :
    Represents exceptionalFormTwo (m : ℤ) := by
  apply represents_oneTwoFive_decomposition_of_subtract 330
    (fun x t => ![x 0, x 1 - 5 * t, 10 * t, x 2 - 2 * t])
  · intro x t
    have heta : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [evalQ_exceptionalFormTwo_decomposition, heta]
    norm_num
  · exact hlt
  · exact hrep

theorem exceptionalFormThree_represents_of_subtract (m t : ℕ)
    (hlt : 430 * t ^ 2 < m)
    (hrep : Represents oneTwoFiveTernaryForm ((m - 430 * t ^ 2 : ℕ) : ℤ)) :
    Represents exceptionalFormThree (m : ℤ) := by
  apply represents_oneTwoFive_decomposition_of_subtract 430
    (fun x t => ![x 0, x 1 - 5 * t, 10 * t, x 2 - 2 * t])
  · intro x t
    have heta : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [evalQ_exceptionalFormThree_decomposition, heta]
    norm_num
  · exact hlt
  · exact hrep

theorem exceptionalFormFour_represents_of_subtract (m t : ℕ)
    (hlt : 5 * t ^ 2 < m)
    (hrep : Represents oneTwoFiveTernaryForm ((m - 5 * t ^ 2 : ℕ) : ℤ)) :
    Represents exceptionalFormFour (m : ℤ) := by
  apply represents_oneTwoFive_decomposition_of_subtract 5
    (fun x t => ![x 0, x 1, x 2, t])
  · intro x t
    have heta : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [evalQ_exceptionalFormFour_decomposition, heta]
    norm_num
  · exact hlt
  · exact hrep

theorem exceptionalFormFive_represents_of_subtract (m t : ℕ)
    (hlt : 670 * t ^ 2 < m)
    (hrep : Represents oneTwoFiveTernaryForm ((m - 670 * t ^ 2 : ℕ) : ℤ)) :
    Represents exceptionalFormFive (m : ℤ) := by
  apply represents_oneTwoFive_decomposition_of_subtract 670
    (fun x t => ![x 0, x 1 - 5 * t, x 2 - 4 * t, 10 * t])
  · intro x t
    have heta : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [evalQ_exceptionalFormFive_decomposition, heta]
    norm_num
  · exact hlt
  · exact hrep

theorem exceptionalFormSix_represents_of_subtract (m t : ℕ)
    (hlt : 830 * t ^ 2 < m)
    (hrep : Represents oneTwoFiveTernaryForm ((m - 830 * t ^ 2 : ℕ) : ℤ)) :
    Represents exceptionalFormSix (m : ℤ) := by
  apply represents_oneTwoFive_decomposition_of_subtract 830
    (fun x t => ![x 0, x 1 - 5 * t, x 2 - 2 * t, 10 * t])
  · intro x t
    have heta : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [evalQ_exceptionalFormSix_decomposition, heta]
    norm_num
  · exact hlt
  · exact hrep

end Submission.Escalator
