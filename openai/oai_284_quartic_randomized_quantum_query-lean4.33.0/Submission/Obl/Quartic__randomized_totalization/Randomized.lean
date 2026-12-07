import Submission.Obl.Quartic__randomized_totalization.FiniteLaw
import Submission.Obl.Quartic__randomized_totalization.Tree

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open QueryComplexity

/-- Exact exhaustive querying, used to justify the minimum in R. -/
def fullTree {n : ℕ} (f : BoolFun n) : List (Fin n) → (Fin n → Bool) → DecisionTree n
  | [], a => .leaf (f a)
  | i :: is, a => .node i (fullTree f is (Function.update a i false))
      (fullTree f is (Function.update a i true))

theorem eval_fullTree {n : ℕ} (f : BoolFun n) (is : List (Fin n))
    (a x : Fin n → Bool) (h : ∀ i, i ∉ is → a i = x i) :
    (fullTree f is a).eval x = f x := by
  induction is generalizing a with
  | nil =>
    have ha : a = x := funext (fun i => h i (by simp))
    simp [fullTree, DecisionTree.eval, ha]
  | cons i is ih =>
    cases hx : x i <;> simp only [fullTree, DecisionTree.eval, hx, Bool.false_eq_true, if_false, if_true]
    · apply ih
      intro j hj
      by_cases hji : j = i
      · subst j; simp [hx]
      · simp [hji, h j (by simp [hj, hji])]
    · apply ih
      intro j hj
      by_cases hji : j = i
      · subst j; simp [hx]
      · simp [hji, h j (by simp [hj, hji])]

theorem exists_computing_algorithm {n : ℕ} (f : BoolFun n) :
    ∃ A : RandomizedAlgorithm n, A.Computes f := by
  classical
  let T := fullTree f (Finset.univ.toList) (fun _ => false)
  have hT : ∀ x, T.eval x = f x := fun x => eval_fullTree f _ _ x (by simp)
  refine ⟨{ k := 1
            tree := fun _ => T
            weight := fun _ => 1
            weight_nonneg := by intro j; norm_num
            weight_sum := by simp }, ?_⟩
  intro x
  simp [RandomizedAlgorithm.errorProb, hT]

theorem exists_optimal_algorithm {n : ℕ} (f : BoolFun n) :
    ∃ A : RandomizedAlgorithm n, A.Computes f ∧ A.cost ≤ R f := by
  have hn : {d : ℕ | ∃ A : RandomizedAlgorithm n, A.Computes f ∧ A.cost ≤ d}.Nonempty := by
    obtain ⟨A, hA⟩ := exists_computing_algorithm f
    exact ⟨A.cost, A, hA, le_rfl⟩
  exact Nat.sInf_mem hn

def coinLaw {n : ℕ} (A : RandomizedAlgorithm n) : Law (Fin A.k) where
  weight := A.weight
  nonneg := A.weight_nonneg
  total := A.weight_sum

noncomputable def acceptance {n : ℕ} (A : RandomizedAlgorithm n) (x : Fin n → Bool) : ℝ :=
  (coinLaw A).expect (fun j => indicator ((A.tree j).eval x = true))

theorem acceptance_eq_of_zero {n : ℕ} (A : RandomizedAlgorithm n) (f : BoolFun n)
    (x : Fin n → Bool) (hx : f x = false) : A.errorProb f x = acceptance A x := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  cases ht : (A.tree j).eval x <;> simp [hx, ht, indicator, coinLaw]

theorem acceptance_eq_of_one {n : ℕ} (A : RandomizedAlgorithm n) (f : BoolFun n)
    (x : Fin n → Bool) (hx : f x = true) : A.errorProb f x = 1 - acceptance A x := by
  classical
  unfold acceptance
  rw [show (1 : ℝ) = (coinLaw A).expect (fun _ => 1) by simp, ← Law.expect_sub]
  apply Finset.sum_congr rfl
  intro j _
  cases ht : (A.tree j).eval x <;> simp [hx, ht, indicator, coinLaw]

theorem tree_depth_le_cost {n : ℕ} (A : RandomizedAlgorithm n) (j : Fin A.k) :
    (A.tree j).depth ≤ A.cost := by
  unfold RandomizedAlgorithm.cost
  exact Finset.le_sup (f := fun k : Fin A.k => (A.tree k).depth) (Finset.mem_univ j)

/-- A coupling whose average acceptance gap is small rules out bounded error. -/
theorem lower_bound_of_coupling {n G : ℕ} (f : BoolFun n)
    {Ω : Type*} [Fintype Ω] (μ : Law Ω) (x₀ x₁ : Ω → (Fin n → Bool))
    (h₀ : ∀ z, μ.weight z ≠ 0 → f (x₀ z) = false)
    (h₁ : ∀ z, μ.weight z ≠ 0 → f (x₁ z) = true)
    {c : ℝ} (hc : c < 1 / 3)
    (hgap : ∀ T : DecisionTree n, T.depth ≤ G →
      μ.expect (fun z => indicator (T.eval (x₁ z) = true) -
        indicator (T.eval (x₀ z) = true)) ≤ c) : G < R f := by
  classical
  by_contra h
  have hR : R f ≤ G := Nat.le_of_not_gt h
  obtain ⟨A, hA, hcost⟩ := exists_optimal_algorithm f
  have hpoint (z : Ω) (hz : μ.weight z ≠ 0) :
      (1 / 3 : ℝ) ≤ acceptance A (x₁ z) - acceptance A (x₀ z) := by
    have hzero := hA (x₀ z)
    have hone := hA (x₁ z)
    rw [acceptance_eq_of_zero A f _ (h₀ z hz)] at hzero
    rw [acceptance_eq_of_one A f _ (h₁ z hz)] at hone
    linarith
  have hlo : (1 / 3 : ℝ) ≤ μ.expect
      (fun z => acceptance A (x₁ z) - acceptance A (x₀ z)) := by
    rw [← μ.expect_const (1 / 3)]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : μ.weight z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hpoint z hz) (μ.nonneg z)
  have hhi : μ.expect (fun z => acceptance A (x₁ z) - acceptance A (x₀ z)) ≤ c := by
    simp only [acceptance, ← Law.expect_sub]
    rw [Law.expect_comm]
    apply (coinLaw A).expect_le_const
    intro j
    exact hgap (A.tree j) ((tree_depth_le_cost A j).trans (hcost.trans hR))
  linarith

end Submission.Obl.Quartic__randomized_totalization
