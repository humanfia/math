import Submission.Escalator.TableTwoArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem zmod_two_oneTwoFive_parity :
    ∀ a b c n : ZMod 2, a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 = 2 * n → a = c := by
  decide

theorem tableTwoRowOne_represents_of_two_mul_oneTwoFive {m : ℕ}
    (hrep : Represents oneTwoFiveTernaryForm (2 * m : ℤ)) :
    Represents TableTwoRow.rowOne.form (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  rw [evalQ_oneTwoFiveTernaryForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 2)) hx
  push_cast at hcast
  have hparity : (x 0 : ZMod 2) = (x 2 : ZMod 2) :=
    zmod_two_oneTwoFive_parity _ _ _ _ hcast
  have hdiv : (2 : ℤ) ∣ x 2 - x 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x 0) (x 2) 2).mp hparity
  obtain ⟨y, hy⟩ := hdiv
  refine ⟨![-x 1, y, -x 2], ?_⟩
  simp [TableTwoRow.form, evalQ, Fin.sum_univ_three]
  have hrelation : x 0 = x 2 - 2 * y := by omega
  rw [hrelation] at hx
  ring_nf at hx ⊢
  nlinarith [hx]

private theorem oneTwoFive_exception_mod_twentyFive_or_zero {n : ℕ}
    (hexception : IsOneTwoFiveException n) :
    n % 25 = 0 ∨ n % 25 = 10 ∨ n % 25 = 15 := by
  obtain ⟨a, k, hn | hn⟩ := hexception
  · subst n
    cases a with
    | zero => simp
    | succ a =>
        left
        apply Nat.dvd_iff_mod_eq_zero.mp
        refine ⟨25 ^ a * (25 * k + 10), ?_⟩
        simp [pow_succ]
        ring
  · subst n
    cases a with
    | zero => simp
    | succ a =>
        left
        apply Nat.dvd_iff_mod_eq_zero.mp
        refine ⟨25 ^ a * (25 * k + 15), ?_⟩
        simp [pow_succ]
        ring

private theorem two_mul_squarefree_oneTwoFive_exception_mod_twentyFive {m : ℕ}
    (hsquarefree : Squarefree m) (hexception : IsOneTwoFiveException (2 * m)) :
    (2 * m) % 25 = 10 ∨ (2 * m) % 25 = 15 := by
  rcases oneTwoFive_exception_mod_twentyFive_or_zero hexception with hzero | hten | hfifteen
  · exfalso
    rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
    apply hsquarefree 5 (by norm_num)
    have hdiv25 : 25 ∣ 2 * m := Nat.dvd_iff_mod_eq_zero.mpr hzero
    have hcoprime : Nat.Coprime 25 2 := by norm_num
    exact hcoprime.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hdiv25)
  · exact Or.inl hten
  · exact Or.inr hfifteen

private theorem not_oneTwoFive_exception_of_mod_twentyFive {n : ℕ}
    (hzero : n % 25 ≠ 0) (hten : n % 25 ≠ 10) (hfifteen : n % 25 ≠ 15) :
    ¬ IsOneTwoFiveException n := by
  intro hexception
  rcases oneTwoFive_exception_mod_twentyFive_or_zero hexception with h | h | h
  · exact hzero h
  · exact hten h
  · exact hfifteen h

theorem tableTwoRowOne_engine
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    TableTwoRow.rowOne.Engine := by
  intro m _hmpos hsquarefree hnotParent hbound
  have hbound' : 160 < m := by
    simpa [TableTwoRow.bound] using hbound
  have hexception : IsOneTwoFiveException (2 * m) := by
    by_contra hnotException
    apply hnotParent
    exact tableTwoRowOne_represents_of_two_mul_oneTwoFive
      (hregular (2 * m) (by simpa [RegularTernaryKind.IsException] using hnotException))
  rcases two_mul_squarefree_oneTwoFive_exception_mod_twentyFive
      hsquarefree hexception with hten | hfifteen
  · refine ⟨1, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · norm_num [TableTwoRow.complement]
      omega
    · have htotal := Nat.mod_add_div (2 * m) 25
      have hmod : (2 * (m - 40)) % 25 = 5 := by omega
      have hnotException := not_oneTwoFive_exception_of_mod_twentyFive
        (n := 2 * (m - 40)) (by omega) (by omega) (by omega)
      have hrep := tableTwoRowOne_represents_of_two_mul_oneTwoFive
        (hregular (2 * (m - 40)) (by
          simpa [RegularTernaryKind.IsException] using hnotException))
      convert hrep using 1
      norm_num [TableTwoRow.complement]
  · refine ⟨2, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · simpa [TableTwoRow.complement] using hbound'
    · have htotal := Nat.mod_add_div (2 * m) 25
      have hmod : (2 * (m - 160)) % 25 = 20 := by omega
      have hnotException := not_oneTwoFive_exception_of_mod_twentyFive
        (n := 2 * (m - 160)) (by omega) (by omega) (by omega)
      have hrep := tableTwoRowOne_represents_of_two_mul_oneTwoFive
        (hregular (2 * (m - 160)) (by
          simpa [RegularTernaryKind.IsException] using hnotException))
      convert hrep using 1
      norm_num [TableTwoRow.complement]


theorem all_tableTwo_engines_of_more_reduced
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowTwo : TableTwoRow.rowTwo.Engine)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine)
    (hrowFive : TableTwoRow.rowFive.Engine) :
    ∀ row : TableTwoRow, row.Engine :=
  all_tableTwo_engines_of_reduced (tableTwoRowOne_engine honeTwoFiveRegular)
    hrowTwo hrowThree hrowFourOdd hrowFive


theorem universal_of_critical_and_more_reduced_engines {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdicEngine : SevenAdicTableOneEngine)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowTwo : TableTwoRow.rowTwo.Engine)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine)
    (hrowFive : TableTwoRow.rowFive.Engine) :
    IsUniversal Q := by
  exact universal_of_critical_and_all_engines hQ hcritical honeOneThreeRegular
    hsevenAdicEngine honeTwoFiveRegular
    (all_tableTwo_engines_of_more_reduced honeTwoFiveRegular hrowTwo hrowThree
      hrowFourOdd hrowFive)

end Submission.Escalator
