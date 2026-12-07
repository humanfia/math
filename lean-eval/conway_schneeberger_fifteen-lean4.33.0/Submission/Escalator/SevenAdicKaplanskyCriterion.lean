import Submission.Escalator.SevenAdicTransferArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

def SevenAdicKaplanskyCriterion : Prop :=
  ∀ m : ℕ, ¬ IsSevenAdicLocalException m → m % 12 ≠ 7 → m % 12 ≠ 10 →
    Represents sevenAdicTernaryForm (m : ℤ)

private theorem mod_four_good_of_mod_three_one {m : ℕ}
    (hthree : m % 3 = 1) (hseven : m % 12 ≠ 7) (hten : m % 12 ≠ 10) :
    m % 4 = 0 ∨ m % 4 = 1 := by
  have hlt := Nat.mod_lt m (by norm_num : 0 < 12)
  have hthree' : (m % 12) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd m (by norm_num : 3 ∣ 12)]
    exact hthree
  have hfour : (m % 12) % 4 = m % 4 := by
    exact Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 12)
  rw [← hfour]
  interval_cases hm : m % 12
  all_goals omega

theorem sevenAdic_kaplansky_criterion : SevenAdicKaplanskyCriterion := by
  intro m hnot hseven hten
  by_cases hmZero : m = 0
  · subst m
    refine ⟨fun _ => 0, ?_⟩
    rw [evalQ_sevenAdicTernaryForm]
    norm_num
  have hmPos : 0 < m := Nat.pos_of_ne_zero hmZero
  rcases determinantSeven_genus_represents_nonexception hmPos hnot with hG | hF
  · exact hG
  have hthreeLt := Nat.mod_lt m (by norm_num : 0 < 3)
  interval_cases hthree : m % 3
  · exact sevenAdic_represents_of_F_of_mod_three hF (Or.inl hthree)
  · exact sevenAdic_represents_of_F_of_mod_four hF
      (mod_four_good_of_mod_three_one hthree hseven hten)
  · exact sevenAdic_represents_of_F_of_mod_three hF (Or.inr hthree)

end Submission.Escalator
