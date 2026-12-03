/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.PartialMinimax

namespace Submission.Lib.ForrelationSupport

/-- Acceptance probability, used here also for partial Boolean functions. -/
def randomizedAcceptance {n : ℕ} (A : QueryComplexity.RandomizedAlgorithm n)
    (a : Fin n → Bool) : ℝ :=
  ∑ j, if (A.tree j).eval a then A.weight j else 0

private theorem randomizedAcceptance_bounds {n : ℕ}
    (A : QueryComplexity.RandomizedAlgorithm n) (a : Fin n → Bool) :
    0 ≤ randomizedAcceptance A a ∧ randomizedAcceptance A a ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split_ifs <;> first | exact A.weight_nonneg j | exact le_rfl
  · calc
      _ ≤ ∑ j, A.weight j := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> first | exact A.weight_nonneg j | exact le_rfl
      _ = 1 := A.weight_sum

private theorem expectation_randomizedAcceptance {n : ℕ}
    (A : QueryComplexity.RandomizedAlgorithm n) (ν : (Fin n → Bool) → ℝ) :
    (∑ a, ν a * randomizedAcceptance A a) =
      ∑ j, A.weight j * ∑ a, if (A.tree j).eval a then ν a else 0 := by
  simp only [randomizedAcceptance, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  cases (A.tree j).eval a <;> simp [mul_comm]

private theorem promise_mass_le_expectation {X : Type*} [Fintype X]
    (ν f : X → ℝ) (q : X → Prop) [DecidablePred q] (β : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hf : ∀ x, 0 ≤ f x)
    (hq : ∀ x, q x → β ≤ f x) :
    β * (∑ x, if q x then ν x else 0) ≤ ∑ x, ν x * f x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q x
  · simp only [if_pos hx]
    simpa only [mul_comm β] using mul_le_mul_of_nonneg_left (hq x hx) (hν x)
  · simp only [if_neg hx, mul_zero]
    exact mul_nonneg (hν x) (hf x)

/-- Two distributions that mostly satisfy opposite promises and are difficult to
distinguish by depth-`L` trees rule out uniformly successful randomized algorithms.
The distributions need not be supported on the promise. -/
theorem no_uniform_success_of_fooling_pair {n L : ℕ}
    (P : (Fin n → Bool) → Option Bool) (ν₀ ν₁ : (Fin n → Bool) → ℝ)
    (β p₀ p₁ δ : ℝ) (hβ : 0 ≤ β)
    (hν₀ : ∀ a, 0 ≤ ν₀ a) (hν₁ : ∀ a, 0 ≤ ν₁ a)
    (hs₀ : (∑ a, ν₀ a) = 1) (_hs₁ : (∑ a, ν₁ a) = 1)
    (hp₀ : p₀ ≤ ∑ a, if P a = some false then ν₀ a else 0)
    (hp₁ : p₁ ≤ ∑ a, if P a = some true then ν₁ a else 0)
    (hgap : δ < β * (p₀ + p₁) - 1)
    (hfool : ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
      (∑ a, if T.eval a then ν₁ a else 0) -
        (∑ a, if T.eval a then ν₀ a else 0) ≤ δ) :
    ¬ ∃ A : QueryComplexity.RandomizedAlgorithm n, A.cost ≤ L ∧
      ∀ a : Fin n → Bool, P a ≠ none →
        β < ∑ j, if P a = some ((A.tree j).eval a) then A.weight j else 0 := by
  classical
  rintro ⟨A, hcost, hsucc⟩
  have htrue : ∀ a, P a = some true → β ≤ randomizedAcceptance A a := by
    intro a ha
    have hh := hsucc a (by simp [ha])
    have heq : (∑ j, if P a = some ((A.tree j).eval a) then A.weight j else 0) =
        randomizedAcceptance A a := by
      apply Finset.sum_congr rfl
      intro j _
      cases (A.tree j).eval a <;> simp [ha]
    exact (heq ▸ hh).le
  have hfalse : ∀ a, P a = some false → β ≤ 1 - randomizedAcceptance A a := by
    intro a ha
    have hh := hsucc a (by simp [ha])
    have heq : (∑ j, if P a = some ((A.tree j).eval a) then A.weight j else 0) +
        randomizedAcceptance A a = 1 := by
      rw [randomizedAcceptance, ← Finset.sum_add_distrib]
      calc
        _ = ∑ j, A.weight j := by
          apply Finset.sum_congr rfl
          intro j _
          cases (A.tree j).eval a <;> simp [ha]
        _ = 1 := A.weight_sum
    linarith
  have hlo₁ : β * p₁ ≤ ∑ a, ν₁ a * randomizedAcceptance A a := by
    exact (mul_le_mul_of_nonneg_left hp₁ hβ).trans
      (promise_mass_le_expectation ν₁ (randomizedAcceptance A)
        (fun a => P a = some true) β hν₁ (fun a => (randomizedAcceptance_bounds A a).1) htrue)
  have hlo₀ : β * p₀ ≤ 1 - ∑ a, ν₀ a * randomizedAcceptance A a := by
    have hh := (mul_le_mul_of_nonneg_left hp₀ hβ).trans
      (promise_mass_le_expectation ν₀ (fun a => 1 - randomizedAcceptance A a)
        (fun a => P a = some false) β hν₀
        (fun a => sub_nonneg.mpr (randomizedAcceptance_bounds A a).2) hfalse)
    simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, hs₀] using hh
  have hdist : (∑ a, ν₁ a * randomizedAcceptance A a) -
      (∑ a, ν₀ a * randomizedAcceptance A a) ≤ δ := by
    rw [expectation_randomizedAcceptance, expectation_randomizedAcceptance,
      ← Finset.sum_sub_distrib]
    calc
      _ = ∑ j, A.weight j * ((∑ a, if (A.tree j).eval a then ν₁ a else 0) -
            ∑ a, if (A.tree j).eval a then ν₀ a else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j, A.weight j * δ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (hfool (A.tree j) ((Finset.le_sup (Finset.mem_univ j)).trans hcost))
          (A.weight_nonneg j)
      _ = δ := by rw [← Finset.sum_mul, A.weight_sum, one_mul]
  linarith

/-- Combine a finite fooling pair with minimax to obtain a distribution supported
on the promise. -/
theorem hard_distribution_of_fooling_pair {n L : ℕ}
    (P : (Fin n → Bool) → Option Bool) (ν₀ ν₁ : (Fin n → Bool) → ℝ)
    (β p₀ p₁ δ : ℝ) (hβ : 0 ≤ β)
    (hν₀ : ∀ a, 0 ≤ ν₀ a) (hν₁ : ∀ a, 0 ≤ ν₁ a)
    (hs₀ : (∑ a, ν₀ a) = 1) (hs₁ : (∑ a, ν₁ a) = 1)
    (hp₀ : p₀ ≤ ∑ a, if P a = some false then ν₀ a else 0)
    (hp₁ : p₁ ≤ ∑ a, if P a = some true then ν₁ a else 0)
    (hgap : δ < β * (p₀ + p₁) - 1)
    (hfool : ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
      (∑ a, if T.eval a then ν₁ a else 0) -
        (∑ a, if T.eval a then ν₀ a else 0) ≤ δ) :
    ∃ μ : (Fin n → Bool) → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
      (∀ a, P a = none → μ a = 0) ∧
      ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
        (∑ a, if P a = some (T.eval a) then μ a else 0) ≤ β :=
  hard_distribution_of_no_uniform_success P β
    (no_uniform_success_of_fooling_pair P ν₀ ν₁ β p₀ p₁ δ hβ hν₀ hν₁ hs₀ hs₁ hp₀ hp₁ hgap hfool)

/-- A convenient quantitative version: promise masses at least `99/100` and
acceptance-distance at most `1/10` suffice for the target success bound `2/3`. -/
theorem hard_distribution_of_approximate_fooling_pair {n L : ℕ}
    (P : (Fin n → Bool) → Option Bool) (U ν : (Fin n → Bool) → ℝ)
    (hU : ∀ a, 0 ≤ U a) (hν : ∀ a, 0 ≤ ν a)
    (hsU : (∑ a, U a) = 1) (hsν : (∑ a, ν a) = 1)
    (hpU : (99 / 100 : ℝ) ≤ ∑ a, if P a = some false then U a else 0)
    (hpν : (99 / 100 : ℝ) ≤ ∑ a, if P a = some true then ν a else 0)
    (hfool : ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
      |(∑ a, if T.eval a then ν a else 0) -
        (∑ a, if T.eval a then U a else 0)| ≤ (1 / 10 : ℝ)) :
    ∃ μ : (Fin n → Bool) → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
      (∀ a, P a = none → μ a = 0) ∧
      ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
        (∑ a, if P a = some (T.eval a) then μ a else 0) ≤ (2 / 3 : ℝ) := by
  apply hard_distribution_of_fooling_pair P U ν (2 / 3) (99 / 100) (99 / 100)
    (1 / 10) (by norm_num) hU hν hsU hsν hpU hpν (by norm_num)
  intro T hT
  exact (le_abs_self _).trans (hfool T hT)

end Submission.Lib.ForrelationSupport
