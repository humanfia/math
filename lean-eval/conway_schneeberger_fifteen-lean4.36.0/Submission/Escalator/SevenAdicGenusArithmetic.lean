import Submission.Escalator.DeterminantSevenMultipleArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

def IsSevenAdicLocalException (m : ℕ) : Prop :=
  ∃ a k : ℕ,
    m = 49 ^ a * (49 * k + 21) ∨
      m = 49 ^ a * (49 * k + 35) ∨
      m = 49 ^ a * (49 * k + 42)

private theorem localException_mul_fortyNine {m : ℕ}
    (hm : IsSevenAdicLocalException m) :
    IsSevenAdicLocalException (49 * m) := by
  obtain ⟨a, k, hm | hm | hm⟩ := hm
  · refine ⟨a + 1, k, Or.inl ?_⟩
    rw [hm, pow_succ]
    ring
  · refine ⟨a + 1, k, Or.inr (Or.inl ?_)⟩
    rw [hm, pow_succ]
    ring
  · refine ⟨a + 1, k, Or.inr (Or.inr ?_)⟩
    rw [hm, pow_succ]
    ring

private theorem sevenSquareResidue_of_not_local {a : ℕ}
    (haSeven : ¬7 ∣ a) (hnot : ¬IsSevenAdicLocalException (7 * a)) :
    IsSevenSquareResidue a := by
  have haLt := Nat.mod_lt a (by norm_num : 0 < 7)
  have hdecomposition := Nat.mod_add_div a 7
  interval_cases ha : a % 7
  · exfalso
    exact haSeven (Nat.dvd_of_mod_eq_zero ha)
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · exfalso
    apply hnot
    refine ⟨0, a / 7, Or.inl ?_⟩
    simp only [pow_zero, one_mul]
    omega
  · exact Or.inr (Or.inr ha)
  · exfalso
    apply hnot
    refine ⟨0, a / 7, Or.inr (Or.inl ?_)⟩
    simp only [pow_zero, one_mul]
    omega
  · exfalso
    apply hnot
    refine ⟨0, a / 7, Or.inr (Or.inr ?_)⟩
    simp only [pow_zero, one_mul]
    omega

theorem determinantSeven_genus_represents_nonexception {m : ℕ}
    (hm : 0 < m) (hnot : ¬IsSevenAdicLocalException m) :
    Represents sevenAdicTernaryForm (m : ℤ) ∨
      Represents determinantSevenFForm (m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      by_cases hfortyNine : 49 ∣ m
      · obtain ⟨q, hmq⟩ := hfortyNine
        have hqPos : 0 < q := by
          rw [hmq] at hm
          omega
        have hqLt : q < m := by
          rw [hmq]
          nlinarith
        have hqNot : ¬IsSevenAdicLocalException q := by
          intro hqException
          apply hnot
          rw [hmq]
          exact localException_mul_fortyNine hqException
        rcases ih q hqLt hqPos hqNot with hG | hF
        · left
          have hscaled := represents_mul_sq hG (7 : ℤ)
          rw [hmq]
          norm_num at hscaled ⊢
          exact hscaled
        · right
          have hscaled := represents_mul_sq hF (7 : ℤ)
          rw [hmq]
          norm_num at hscaled ⊢
          exact hscaled
      · by_cases hseven : 7 ∣ m
        · obtain ⟨a, hma⟩ := hseven
          have haPos : 0 < a := by
            rw [hma] at hm
            omega
          have haSeven : ¬7 ∣ a := by
            intro haDiv
            obtain ⟨b, hab⟩ := haDiv
            apply hfortyNine
            refine ⟨b, ?_⟩
            rw [hma, hab]
            ring
          have haResidue : IsSevenSquareResidue a := by
            apply sevenSquareResidue_of_not_local haSeven
            simpa [hma] using hnot
          simpa [hma] using
            determinantSeven_genus_represents_valuation_one haPos haResidue
        · have hmCoprime : Nat.Coprime m 7 := by
            rw [Nat.coprime_comm, Nat.prime_seven.coprime_iff_not_dvd]
            exact hseven
          exact determinantSeven_genus_represents_primitive hm hmCoprime

end Submission.Escalator
