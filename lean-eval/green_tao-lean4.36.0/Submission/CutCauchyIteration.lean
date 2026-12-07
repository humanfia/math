import Submission.CutCauchySchwarz

noncomputable section

namespace Submission.CutCauchyIteration

open Submission.FiniteAverage
open Submission.CutCauchySchwarz

def IterationEnvironment (modulus rounds : ℕ) (environment : Type*) : Type _ :=
  match rounds with
  | 0 => environment
  | rounds + 1 =>
      IterationEnvironment modulus rounds
        (environment × (ZMod modulus × ZMod modulus))

noncomputable instance iterationEnvironmentFintype
    {modulus rounds : ℕ} [NeZero modulus]
    {environment : Type*} [Fintype environment] :
    Fintype (IterationEnvironment modulus rounds environment) := by
  induction rounds generalizing environment with
  | zero => simpa [IterationEnvironment]
  | succ rounds induction =>
      rw [IterationEnvironment]
      exact induction

lemma iterationEnvironment_card_pos
    {modulus rounds : ℕ} [NeZero modulus]
    {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment) :
    0 < Fintype.card (IterationEnvironment modulus rounds environment) := by
  induction rounds generalizing environment with
  | zero =>
      change 0 < Fintype.card environment
      exact hEnvironment
  | succ rounds induction =>
      change 0 < Fintype.card (IterationEnvironment modulus rounds
        (environment × (ZMod modulus × ZMod modulus)))
      apply induction
      rw [Fintype.card_prod, Fintype.card_prod]
      exact Nat.mul_pos hEnvironment (Nat.mul_pos Fintype.card_pos Fintype.card_pos)

def iteratedCentral {remaining modulus : ℕ} {environment : Type*} :
    (rounds : ℕ) →
      (environment → (Fin (remaining + rounds) → ZMod modulus) → ℝ) →
      IterationEnvironment modulus rounds environment →
        (Fin remaining → ZMod modulus) → ℝ
  | 0, central => central
  | rounds + 1, central => iteratedCentral rounds (duplicatedCentral central)

def iteratedFactors {remaining modulus : ℕ} {environment : Type*} :
    (rounds : ℕ) →
      CutFactorSystem (remaining + rounds) environment modulus →
      CutFactorSystem remaining (IterationEnvironment modulus rounds environment) modulus
  | 0, factors => factors
  | rounds + 1, factors => iteratedFactors rounds (duplicatedFactors factors)

lemma iteratedFactors_abs_le_one {remaining rounds modulus : ℕ}
    {environment : Type*}
    {factors : CutFactorSystem (remaining + rounds) environment modulus}
    (hBound : ∀ coordinate environmentValue point,
      |factors coordinate environmentValue point| ≤ 1) :
    ∀ coordinate environmentValue point,
      |iteratedFactors rounds factors coordinate environmentValue point| ≤ 1 := by
  induction rounds generalizing environment with
  | zero =>
      change ∀ coordinate environmentValue point,
        |factors coordinate environmentValue point| ≤ 1
      exact hBound
  | succ rounds induction =>
      simp only [iteratedFactors]
      exact induction (duplicatedFactors_abs_le_one hBound)

lemma iteratedFactors_independent {remaining rounds modulus : ℕ}
    {environment : Type*}
    {factors : CutFactorSystem (remaining + rounds) environment modulus}
    (hIndependent : CoordinateIndependent factors) :
    CoordinateIndependent (iteratedFactors rounds factors) := by
  induction rounds generalizing environment with
  | zero =>
      change CoordinateIndependent factors
      exact hIndependent
  | succ rounds induction =>
      simp only [iteratedFactors]
      exact induction (duplicatedFactors_independent hIndependent)

theorem cutConfigurationAverage_cauchy_iterate
    {remaining rounds modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) {environment : Type*} [Fintype environment]
    (hEnvironment : 0 < Fintype.card environment)
    (central : environment → (Fin (remaining + rounds) → ZMod modulus) → ℝ)
    (factors : CutFactorSystem (remaining + rounds) environment modulus)
    (hBound : ∀ coordinate environmentValue point,
      |factors coordinate environmentValue point| ≤ 1)
    (hIndependent : CoordinateIndependent factors) :
    cutConfigurationAverage hModulus hEnvironment central factors ^ (2 ^ rounds) ≤
      cutConfigurationAverage hModulus
        (iterationEnvironment_card_pos hEnvironment)
        (iteratedCentral rounds central) (iteratedFactors rounds factors) := by
  induction rounds generalizing environment with
  | zero =>
      rw [show 2 ^ (0 : ℕ) = 1 by norm_num, pow_one]
      have hTerminal :
          cutConfigurationAverage hModulus hEnvironment central factors =
            cutConfigurationAverage hModulus
              (iterationEnvironment_card_pos hEnvironment)
              (iteratedCentral 0 central) (iteratedFactors 0 factors) := by
        rfl
      exact hTerminal.le
  | succ rounds induction =>
      let hNextEnvironment : 0 < Fintype.card
          (environment × (ZMod modulus × ZMod modulus)) := by
        rw [Fintype.card_prod, Fintype.card_prod]
        exact Nat.mul_pos hEnvironment (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
      have hSuccessor := cutConfigurationAverage_cauchy_succ hModulus hEnvironment
        central factors hBound hIndependent
      have hRaised :
          cutConfigurationAverage hModulus hEnvironment central factors ^
              (2 ^ (rounds + 1)) ≤
            cutConfigurationAverage hModulus hNextEnvironment
              (duplicatedCentral central) (duplicatedFactors factors) ^
                (2 ^ rounds) := by
        rw [show 2 ^ (rounds + 1) = 2 * 2 ^ rounds by
          rw [pow_succ]
          omega, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hSuccessor _
      have hInduction := induction hNextEnvironment
        (duplicatedCentral central) (duplicatedFactors factors)
        (duplicatedFactors_abs_le_one hBound)
        (duplicatedFactors_independent hIndependent)
      have hTerminal :
          cutConfigurationAverage hModulus
              (iterationEnvironment_card_pos hEnvironment)
              (iteratedCentral (rounds + 1) central)
              (iteratedFactors (rounds + 1) factors) =
            cutConfigurationAverage hModulus
              (iterationEnvironment_card_pos hNextEnvironment)
              (iteratedCentral rounds (duplicatedCentral central))
              (iteratedFactors rounds (duplicatedFactors factors)) := by
        rfl
      rw [hTerminal]
      exact hRaised.trans hInduction

end Submission.CutCauchyIteration
