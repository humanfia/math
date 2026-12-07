/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Minimax
import ChallengeDeps

namespace Submission.Lib.ForrelationSupport

/-- Extend a distribution from a finite subtype by zero outside the subtype. -/
theorem sum_extend_subtype {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]
    (w : Subtype p → ℝ) :
    (∑ x, if h : p x then w ⟨x, h⟩ else 0) = ∑ x, w x := by
  classical
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x hx
    have hpx : ¬p x := by
      intro hp
      exact hx ⟨⟨x, hp⟩, rfl⟩
    simp [hpx]
  · intro x
    simp [x.property]

/-- The finite minimax bridge for a partial Boolean function.  The hypothesis
says that each randomized depth-`L` algorithm has a promised input on which its
success probability is at most `β`. -/
theorem hard_distribution_of_randomized_lower_bound {n L : ℕ}
    (P : (Fin n → Bool) → Option Bool) (β : ℝ)
    (h : ∀ A : QueryComplexity.RandomizedAlgorithm n, A.cost ≤ L →
      ∃ a : Fin n → Bool, P a ≠ none ∧
        (∑ j, if P a = some ((A.tree j).eval a) then A.weight j else 0) ≤ β) :
    ∃ μ : (Fin n → Bool) → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
      (∀ a, P a = none → μ a = 0) ∧
      ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
        (∑ a, if P a = some (T.eval a) then μ a else 0) ≤ β := by
  classical
  let D : QueryComplexity.RandomizedAlgorithm n :=
    { k := 1
      tree := fun _ => .leaf false
      weight := fun _ => 1
      weight_nonneg := fun _ => zero_le_one
      weight_sum := by simp }
  have hD : D.cost ≤ L := by
    simp [D, QueryComplexity.RandomizedAlgorithm.cost, QueryComplexity.DecisionTree.depth]
  obtain ⟨a₀, ha₀, _⟩ := h D hD
  let X := {a : Fin n → Bool // P a ≠ none}
  let S := {T : QueryComplexity.DecisionTree n // T.depth ≤ L}
  have : Nonempty X := ⟨⟨a₀, ha₀⟩⟩
  have : Nonempty S := ⟨⟨.leaf false, Nat.zero_le L⟩⟩
  let A : S → X → ℝ := fun T a => if P a.val = some (T.val.eval a.val) then 1 else 0
  have hmix : ∀ (m : ℕ) (s : Fin m → S) (w : Fin m → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 → ∃ x, (∑ j, w j * A (s j) x) ≤ β := by
    intro m s w hw hws
    let B : QueryComplexity.RandomizedAlgorithm n :=
      { k := m
        tree := fun j => (s j).val
        weight := w
        weight_nonneg := hw
        weight_sum := hws }
    have hB : B.cost ≤ L := Finset.sup_le fun j _ => (s j).property
    obtain ⟨a, ha, hsucc⟩ := h B hB
    refine ⟨⟨a, ha⟩, ?_⟩
    simpa [A, B, mul_ite] using hsucc
  obtain ⟨w, hw, hws, hwA⟩ := hard_weights_of_finite_mixtures A β hmix
  let μ : (Fin n → Bool) → ℝ := fun a => if h : P a ≠ none then w ⟨a, h⟩ else 0
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : P a ≠ none
    · simpa only [μ, dif_pos ha] using hw ⟨a, ha⟩
    · simpa only [μ, dif_neg ha] using (le_rfl : (0 : ℝ) ≤ 0)
  · exact (sum_extend_subtype (fun a => P a ≠ none) w).trans hws
  · intro a ha
    simp [μ, ha]
  · intro T hT
    have hTw := hwA ⟨T, hT⟩
    have heq : (∑ a, if P a = some (T.eval a) then μ a else 0) =
        ∑ a : X, w a * A ⟨T, hT⟩ a := by
      calc
        _ = ∑ a, if ha : P a ≠ none then
              (if P a = some (T.eval a) then w ⟨a, ha⟩ else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : P a = none
          · simp [ha, μ]
          · simp [ha, μ]
        _ = ∑ a : X, if P a.val = some (T.eval a.val) then w a else 0 :=
          sum_extend_subtype (fun a => P a ≠ none)
            (fun a : X => if P a.val = some (T.eval a.val) then w a else 0)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          simp [A, mul_ite]
    rw [heq]
    exact hTw

/-- In particular, the absence of a depth-`L` randomized algorithm succeeding
strictly above `β` at every promised input gives a hard input distribution. -/
theorem hard_distribution_of_no_uniform_success {n L : ℕ}
    (P : (Fin n → Bool) → Option Bool) (β : ℝ)
    (h : ¬ ∃ A : QueryComplexity.RandomizedAlgorithm n, A.cost ≤ L ∧
      ∀ a : Fin n → Bool, P a ≠ none →
        β < ∑ j, if P a = some ((A.tree j).eval a) then A.weight j else 0) :
    ∃ μ : (Fin n → Bool) → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
      (∀ a, P a = none → μ a = 0) ∧
      ∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L →
        (∑ a, if P a = some (T.eval a) then μ a else 0) ≤ β := by
  apply hard_distribution_of_randomized_lower_bound P β
  intro A hA
  have hn : ¬ ∀ a : Fin n → Bool, P a ≠ none →
      β < ∑ j, if P a = some ((A.tree j).eval a) then A.weight j else 0 :=
    fun hs => h ⟨A, hA, hs⟩
  push Not at hn
  exact hn

end Submission.Lib.ForrelationSupport
