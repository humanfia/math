import Submission.Escalator.SevenAdicOddSelector
import Submission.Escalator.SevenAdicTableOneEngineArithmetic
import Submission.Escalator.TableTwoRowThreeArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem sevenAdic_sub_mod_eq (modulus m subtrahend : ℕ)
    (hmodulus : 0 < modulus) (hlt : subtrahend ≤ m) :
    (m - subtrahend) % modulus =
      (m % modulus + modulus - subtrahend % modulus) % modulus := by
  have hm : m ≡ m % modulus + modulus [MOD modulus] := by
    simp [Nat.ModEq]
  have hs : subtrahend ≡ subtrahend % modulus [MOD modulus] := by
    simp [Nat.ModEq]
  have hresidue : subtrahend % modulus ≤ m % modulus + modulus := by
    have hle := (Nat.mod_lt subtrahend hmodulus).le
    omega
  exact Nat.ModEq.sub hlt hresidue hm hs


private theorem sevenAdicLocalException_bad_mod_fortyNine {m : ℕ}
    (hm : IsSevenAdicLocalException m) :
    m % 49 = 0 ∨ m % 49 = 21 ∨ m % 49 = 35 ∨ m % 49 = 42 := by
  obtain ⟨a, k, hm | hm | hm⟩ := hm
  all_goals subst m
  all_goals cases a with
  | zero => simp
  | succ a =>
      left
      apply Nat.dvd_iff_mod_eq_zero.mp
      apply dvd_mul_of_dvd_left
      simp [pow_succ]


private theorem sevenAdic_not_local_of_good_mod_fortyNine {m : ℕ}
    (hzero : m % 49 ≠ 0) (htwentyOne : m % 49 ≠ 21)
    (hthirtyFive : m % 49 ≠ 35) (hfortyTwo : m % 49 ≠ 42) :
    ¬ IsSevenAdicLocalException m := by
  intro hexception
  rcases sevenAdicLocalException_bad_mod_fortyNine hexception with
    hbad | hbad | hbad | hbad
  all_goals contradiction


private theorem squarefree_mod_fortyNine_ne_zero {m : ℕ}
    (hsquarefree : Squarefree m) : m % 49 ≠ 0 := by
  intro hmod
  rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
  apply hsquarefree 7 (by norm_num)
  exact Nat.dvd_of_mod_eq_zero hmod


theorem sevenAdicTableOne_engine : SevenAdicTableOneEngine :=
  sevenAdic_tableOne_engine


theorem tableTwoRowFour_odd_engine
    (hcriterion : SevenAdicKaplanskyCriterion) : TableTwoRowFourOddEngine := by
  intro m _hmpos hsquarefree hodd _hnotParent hbound
  have hbound' : 11340 < m := by
    simpa [TableTwoRow.bound] using hbound
  have hoddResidue : Odd (m % 588) := by
    apply Nat.odd_iff.mpr
    rw [Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 588)]
    exact Nat.odd_iff.mp hodd
  have hmodFortyNine : (m % 588) % 49 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd m (by norm_num : 49 ∣ 588)]
    exact squarefree_mod_fortyNine_ne_zero hsquarefree
  obtain ⟨t, ht, hgood⟩ := sevenAdic_odd_subtractor_selector
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hoddResidue hmodFortyNine
  have htSix : t ≤ 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  have hlt : 315 * t ^ 2 < m := by
    nlinarith
  have hmod : (m - 315 * t ^ 2) % 588 =
      (m % 588 + 588 - (315 * t ^ 2) % 588) % 588 :=
    sevenAdic_sub_mod_eq 588 m (315 * t ^ 2) (by norm_num) hlt.le
  have hlocalGood :
      (m - 315 * t ^ 2) % 49 ≠ 0 ∧
        (m - 315 * t ^ 2) % 49 ≠ 21 ∧
        (m - 315 * t ^ 2) % 49 ≠ 35 ∧
        (m - 315 * t ^ 2) % 49 ≠ 42 := by
    rw [← Nat.mod_mod_of_dvd (m - 315 * t ^ 2) (by norm_num : 49 ∣ 588), hmod]
    exact ⟨hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2.1⟩
  have htwelveGood :
      (m - 315 * t ^ 2) % 12 ≠ 7 ∧ (m - 315 * t ^ 2) % 12 ≠ 10 := by
    rw [← Nat.mod_mod_of_dvd (m - 315 * t ^ 2) (by norm_num : 12 ∣ 588), hmod]
    exact ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2⟩
  refine ⟨t, ht, hlt, hcriterion _ ?_ htwelveGood.1 htwelveGood.2⟩
  exact sevenAdic_not_local_of_good_mod_fortyNine
    hlocalGood.1 hlocalGood.2.1 hlocalGood.2.2.1 hlocalGood.2.2.2


theorem universal_of_critical_and_kaplansky_criterion {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k : ℤ, k ∈ criticalValues → Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdicEngine : SevenAdicTableOneEngine)
    (hsevenAdicCriterion : SevenAdicKaplanskyCriterion)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    IsUniversal Q := by
  exact universal_of_critical_and_rowThree_reduced_engines hQ hcritical
    honeOneThreeRegular hsevenAdicEngine honeTwoFiveRegular
    (tableTwoRowFour_odd_engine hsevenAdicCriterion)

end Submission.Escalator
