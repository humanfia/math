import Submission.Obl.Forrelation__tree_fourier_decay.Cube

namespace Submission.Obl.Forrelation__tree_fourier_decay

open scoped BigOperators

variable {n : ℕ}

theorem sum_subsets_split (i : Fin n) (f : Finset (Fin n) → ℝ) :
    (∑ S, f S) = ∑ S ∈ (Finset.univ.erase i).powerset, (f S + f (insert i S)) := by
  classical
  have hu : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by ext; simp
  rw [hu]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i _), Finset.sum_add_distrib]

/-- Coefficients after fixing one coordinate. -/
noncomputable def restrictCoeff (i : Fin n) (b : Bool)
    (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  if i ∈ S then 0 else c S + bitSign b * c (insert i S)

theorem polynomial_restrict (i : Fin n) (b : Bool) (c : Finset (Fin n) → ℝ)
    (a : Fin n → Bool) :
    polynomial (restrictCoeff i b c) a = polynomial c (Function.update a i b) := by
  classical
  unfold polynomial
  rw [sum_subsets_split i, sum_subsets_split i]
  apply Finset.sum_congr rfl
  intro S hS
  have hi : i ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS (Finset.notMem_erase i _)
  simp only [restrictCoeff, hi, if_false, Finset.mem_insert_self, if_true, zero_mul,
    add_zero, character_insert _ _ hi, Function.update_self,
    character_update_of_not_mem _ _ hi]
  ring

def fixTree (i : Fin n) (b : Bool) (T : QueryComplexity.DecisionTree n) :
    QueryComplexity.DecisionTree n :=
  restrictTree (fun j => if j = i then some b else none) T

theorem fixTree_depth (i : Fin n) (b : Bool) (T : QueryComplexity.DecisionTree n) :
    (fixTree i b T).depth ≤ T.depth := restrictTree_depth _ _

theorem fixTree_eval (i : Fin n) (b : Bool) (T : QueryComplexity.DecisionTree n)
    (a : Fin n → Bool) :
    (fixTree i b T).eval a = T.eval (Function.update a i b) := by
  rw [fixTree, restrictTree_eval]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h, Function.update_of_ne]

noncomputable def pairing (T : QueryComplexity.DecisionTree n)
    (c : Finset (Fin n) → ℝ) : ℝ :=
  mean (fun a => (if T.eval a then (1 : ℝ) else 0) * polynomial c a)

theorem pairing_leaf (b : Bool) (c : Finset (Fin n) → ℝ) :
    pairing (.leaf b) c = if b then c ∅ else 0 := by
  cases b <;> simp [pairing, QueryComplexity.DecisionTree.eval, mean_polynomial, mean_const]

theorem pairing_node (i : Fin n) (T₀ T₁ : QueryComplexity.DecisionTree n)
    (c : Finset (Fin n) → ℝ) :
    pairing (.node i T₀ T₁) c =
      (pairing (fixTree i false T₀) (restrictCoeff i false c) +
       pairing (fixTree i true T₁) (restrictCoeff i true c)) / 2 := by
  unfold pairing
  rw [mean_split i]
  congr 2
  · apply congrArg mean
    funext a
    rw [fixTree_eval, polynomial_restrict]
    simp [QueryComplexity.DecisionTree.eval]
  · apply congrArg mean
    funext a
    rw [fixTree_eval, polynomial_restrict]
    simp [QueryComplexity.DecisionTree.eval]

end Submission.Obl.Forrelation__tree_fourier_decay
