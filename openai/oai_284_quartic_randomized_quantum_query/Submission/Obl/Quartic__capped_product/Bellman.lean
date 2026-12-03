import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.SplitIfs
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__capped_product

open QueryComplexity

variable {n : ℕ}

def score (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (T : DecisionTree n) : ℝ :=
  ∑ a, if P a = some (T.eval a) then w a else 0

noncomputable def value (P : (Fin n → Bool) → Option Bool) (d : ℕ)
    (w : (Fin n → Bool) → ℝ) : ℝ :=
  sSup {x | ∃ T : DecisionTree n, T.depth ≤ d ∧ x = score P w T}

def restrict (w : (Fin n → Bool) → ℝ) (j : Fin n) (b : Bool) :
    (Fin n → Bool) → ℝ := fun a => if a j = b then w a else 0

lemma score_nonneg (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (T : DecisionTree n) : 0 ≤ score P w T := by
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp_all

lemma score_le_mass (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (T : DecisionTree n) : score P w T ≤ ∑ a, w a := by
  exact Finset.sum_le_sum fun a _ => by split_ifs <;> simp_all

lemma values_nonempty (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (d : ℕ) : Set.Nonempty {x | ∃ T : DecisionTree n, T.depth ≤ d ∧ x = score P w T} :=
  ⟨score P w (.leaf false), .leaf false, Nat.zero_le _, rfl⟩

lemma values_bdd (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (d : ℕ) :
    BddAbove {x | ∃ T : DecisionTree n, T.depth ≤ d ∧ x = score P w T} := by
  refine ⟨∑ a, w a, ?_⟩
  rintro x ⟨T, _, rfl⟩
  exact score_le_mass P w hw T

lemma score_le_value (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (d : ℕ) (T : DecisionTree n) (hd : T.depth ≤ d) :
    score P w T ≤ value P d w :=
  le_csSup (values_bdd P w hw d) ⟨T, hd, rfl⟩

lemma value_le (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (d : ℕ) (c : ℝ) (hc : ∀ T : DecisionTree n, T.depth ≤ d → score P w T ≤ c) :
    value P d w ≤ c := by
  apply csSup_le (values_nonempty P w d)
  rintro x ⟨T, hd, rfl⟩
  exact hc T hd

lemma value_nonneg (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (d : ℕ) : 0 ≤ value P d w :=
  (score_nonneg P w hw (.leaf false)).trans
    (score_le_value P w hw d (.leaf false) (Nat.zero_le _))

lemma restrict_nonneg (w : (Fin n → Bool) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (j : Fin n) (b : Bool) : ∀ a, 0 ≤ restrict w j b a := by
  intro a
  simp only [restrict]
  split_ifs <;> simp_all

lemma score_node (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (j : Fin n) (T₀ T₁ : DecisionTree n) :
    score P w (.node j T₀ T₁) =
      score P (restrict w j false) T₀ + score P (restrict w j true) T₁ := by
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases h : a j <;> simp [DecisionTree.eval, restrict, h]

lemma value_query (P : (Fin n → Bool) → Option Bool) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (d : ℕ) (j : Fin n) :
    value P d (restrict w j false) + value P d (restrict w j true) ≤ value P (d + 1) w := by
  apply (le_sub_iff_add_le).mp
  apply value_le
  intro T₀ hd₀
  apply (le_sub_iff_add_le).mpr
  rw [add_comm]
  apply (le_sub_iff_add_le).mp
  apply value_le
  intro T₁ hd₁
  apply (le_sub_iff_add_le).mpr
  rw [add_comm, ← score_node]
  apply score_le_value P w hw
  simp only [DecisionTree.depth]
  omega

end Submission.Obl.Quartic__capped_product
