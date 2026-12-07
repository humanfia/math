import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_comparisons

def LiftStatement : Prop :=
  ∀ (n N w q : ℕ) (J : Type) [Fintype J] (A : QueryComplexity.QuantumAlgorithm N w q) (addr : J → Fin N → Fin n), 1 ≤ n → 1 ≤ N → ∃ (W : ℕ) (B : J → QueryComplexity.QuantumAlgorithm n W q), (∀ (j : J) (x : Fin n → Bool), (B j).acceptProb x = A.acceptProb (fun i => x (addr j i))) ∧ (∀ (j : J) (x : Fin n → Bool), (∑ z, Complex.normSq ((B j).finalState x z)) = 1)

def ProductStatement : Prop :=
  ∀ (n w q : ℕ) (I J L : Type) [Fintype I] [DecidableEq I] [Fintype J] [Fintype L] [DecidableEq L] (A : J → I → QueryComplexity.QuantumAlgorithm n w q) (label : J → I → QueryComplexity.QBasis n w → L), 1 ≤ n → ∃ (W : ℕ) (B : J → QueryComplexity.QuantumAlgorithm n W (Fintype.card I * q)) (out : J → QueryComplexity.QBasis n W → I → L), (∀ (j : J) (x : Fin n → Bool), (∑ v : I → L, ∑ z, if out j z = v then Complex.normSq ((B j).finalState x z) else 0) = 1) ∧ (∀ (j : J) (x : Fin n → Bool) (v : I → L), (∑ z, if out j z = v then Complex.normSq ((B j).finalState x z) else 0) = ∏ i : I, (∑ z, if label j i z = v i then Complex.normSq ((A j i).finalState x z) else 0))

def ContinuationStatement : Prop :=
  ∀ (n w q d : ℕ) (J L : Type) [Fintype J] [Fintype L] (A : J → QueryComplexity.QuantumAlgorithm n w q) (out : J → QueryComplexity.QBasis n w → L) (tree : J → L → QueryComplexity.DecisionTree n), 1 ≤ n → (∀ (j : J) (v : L), (tree j v).depth ≤ d) → ∃ (W : ℕ) (B : J → QueryComplexity.QuantumAlgorithm n W (q + 2 * d + 1)), ∀ (j : J) (x : Fin n → Bool), (B j).acceptProb x = ∑ z, if (tree j (out j z)).eval x then Complex.normSq ((A j).finalState x z) else 0

end Submission.Obl.Quartic__addressed_comparisons
