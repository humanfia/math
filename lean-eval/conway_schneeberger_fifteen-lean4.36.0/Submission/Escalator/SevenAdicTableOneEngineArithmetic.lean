import Submission.Escalator.SevenAdicFallbackCompleteness

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

private theorem sevenAdic_local_exception_bad_mod_fortyNine {m : ℕ}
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

private theorem sevenAdic_not_local_of_good_residues {m : ℕ}
    (hzero : m % 49 ≠ 0) (htwentyOne : m % 49 ≠ 21)
    (hthirtyFive : m % 49 ≠ 35) (hfortyTwo : m % 49 ≠ 42) :
    ¬ IsSevenAdicLocalException m := by
  intro hexception
  rcases sevenAdic_local_exception_bad_mod_fortyNine hexception with
    hbad | hbad | hbad | hbad
  all_goals contradiction

private theorem sevenAdic_squarefree_mod_fortyNine_ne_zero {m : ℕ}
    (hsquarefree : Squarefree m) : m % 49 ≠ 0 := by
  intro hmod
  rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
  apply hsquarefree 7 (by norm_num)
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem sevenAdic_represents_of_good_for_criterion {m : ℕ}
    (hgood : sevenAdicGoodForCriterion m) :
    Represents sevenAdicTernaryForm (m : ℤ) := by
  exact sevenAdic_kaplansky_criterion m
    (sevenAdic_not_local_of_good_residues
      hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2.1)
    hgood.2.2.2.2.1 hgood.2.2.2.2.2

theorem sevenAdic_tableOne_engine : SevenAdicTableOneEngine := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hsquarefree hnotrepresented
    by_contra hnotbad
    apply hnotrepresented
    apply sevenAdic_kaplansky_criterion m
    · apply sevenAdic_not_local_of_good_residues
      · exact sevenAdic_squarefree_mod_fortyNine_ne_zero hsquarefree
      · intro htwentyOne
        exact hnotbad (Or.inl htwentyOne)
      · intro hthirtyFive
        exact hnotbad (Or.inr (Or.inl hthirtyFive))
      · intro hfortyTwo
        exact hnotbad (Or.inr (Or.inr (Or.inl hfortyTwo)))
    · intro hseven
      exact hnotbad (Or.inr (Or.inr (Or.inr (Or.inl hseven))))
    · intro hten
      exact hnotbad (Or.inr (Or.inr (Or.inr (Or.inr hten))))
  · intro m complement hbound hshift
    obtain ⟨t, ht, hgood⟩ := hshift
    have hlt : complement * t ^ 2 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num at hbound ⊢ <;> omega
    exact ⟨t, ht, hlt, sevenAdic_represents_of_good_for_criterion hgood⟩
  · intro m complement _hmpos hsquarefree _hnotrepresented
      _htwelveZero _htwelveThree _htwelveNine _hfortyNine hcomplement hbound
    obtain ⟨t, ht, hlt, hgood⟩ := sevenAdic_large_subtractor_selector
      m complement (sevenAdic_squarefree_mod_fortyNine_ne_zero hsquarefree)
      hcomplement hbound
    exact ⟨t, ht, hlt, sevenAdic_represents_of_good_for_criterion hgood⟩
  · exact sevenAdic_fallback_complete

end Submission.Escalator
