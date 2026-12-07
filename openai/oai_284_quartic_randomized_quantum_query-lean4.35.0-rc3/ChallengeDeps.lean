import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Lake.Toml
import Lake.Util.Message
import Lean

/-!
# Randomized and quantum query complexity of total Boolean functions

Trusted definitions for the statement of (the lower-bound half of) Theorem 1.1 of
OpenAI, *A Nearly Quartic Separation Between Randomized and Quantum Query Complexity*
(October 5, 2026).

The paper: "Let `f : {0,1}^n → {0,1}`. We write `R(f)` and `Q(f)` for the minimum worst-case
numbers of bit queries made by randomized and quantum algorithms that compute `f` with error at
most `1/3` on every input. Quantum queries use the standard oracle
`O_x |i, b, z⟩ = |i, b ⊕ x_i, z⟩`. Computation between queries is unrestricted. [...] all query
bounds in this paper are worst-case bounds, including over internal randomness and measurement
outcomes."

* `R f`: minimum, over finitely supported probability distributions on deterministic decision
  trees that err with probability `≤ 1/3` on every input, of the maximum depth of a tree in the
  distribution.
* `Q f`: minimum `T` such that some quantum query algorithm in the standard (unitary, deferred
  measurement) model with exactly `T` applications of the standard bit oracle `O_x` accepts every
  input `x` with probability within `1/3` of `f x`.

Bits are modelled by `Bool` (`true = 1`).
-/

set_option autoImplicit false

namespace QueryComplexity

/-- A total Boolean function on `n` bits. -/
abbrev BoolFun (n : ℕ) : Type := (Fin n → Bool) → Bool

/-! ## Deterministic decision trees and randomized query complexity -/

/-- A deterministic decision tree on `n` input bits: either output a bit, or query input bit `i`
and continue in the left subtree if `x i = false` and in the right subtree if `x i = true`. -/
inductive DecisionTree (n : ℕ) : Type
  | leaf : Bool → DecisionTree n
  | node : Fin n → DecisionTree n → DecisionTree n → DecisionTree n
  deriving DecidableEq

namespace DecisionTree

variable {n : ℕ}

/-- The output of a decision tree on input `x`. -/
def eval : DecisionTree n → (Fin n → Bool) → Bool
  | leaf b, _ => b
  | node i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- The depth of a decision tree = the worst-case number of queries it makes. -/
def depth : DecisionTree n → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

end DecisionTree

/-- A randomized query algorithm (randomized decision tree): a finitely supported probability
distribution over deterministic decision trees, given by `k` trees `tree j` chosen with
probabilities `weight j ≥ 0` summing to `1`. -/
structure RandomizedAlgorithm (n : ℕ) where
  /-- Number of trees in the support. -/
  k : ℕ
  /-- The deterministic decision trees. -/
  tree : Fin k → DecisionTree n
  /-- The probability of running each tree. -/
  weight : Fin k → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j
  weight_sum : ∑ j, weight j = 1

namespace RandomizedAlgorithm

variable {n : ℕ}

/-- The probability that the randomized algorithm outputs a value different from `f x` on `x`. -/
def errorProb (A : RandomizedAlgorithm n) (f : BoolFun n) (x : Fin n → Bool) : ℝ :=
  ∑ j, if (A.tree j).eval x = f x then 0 else A.weight j

/-- `A` computes `f` with bounded error: error probability at most `1/3` on every input. -/
def Computes (A : RandomizedAlgorithm n) (f : BoolFun n) : Prop :=
  ∀ x : Fin n → Bool, A.errorProb f x ≤ 1 / 3

/-- Worst-case number of queries: the maximum depth of a tree in the distribution
(worst case over inputs and internal randomness). -/
def cost (A : RandomizedAlgorithm n) : ℕ :=
  Finset.univ.sup fun j => (A.tree j).depth

end RandomizedAlgorithm

/-- Bounded-error randomized query complexity `R(f)`: the least worst-case query cost of a
randomized algorithm computing `f` with error at most `1/3` on every input.
(The set is nonempty: the complete decision tree of depth `n` computes `f` exactly.) -/
noncomputable def R {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {d : ℕ | ∃ A : RandomizedAlgorithm n, A.Computes f ∧ A.cost ≤ d}

/-! ## Quantum query algorithms and quantum query complexity -/

/-- Computational basis states of a quantum query algorithm on `n` input bits with a workspace of
dimension `w`: `|i, b, z⟩` with query index `i ∈ [n]`, answer bit `b`, workspace state `z ∈ [w]`.
The state space is `ℂ^(QBasis n w)`. -/
abbrev QBasis (n w : ℕ) : Type := Fin n × Bool × Fin w

/-- The standard bit oracle `O_x |i, b, z⟩ = |i, b ⊕ x_i, z⟩`, as a (permutation) matrix:
the entry at row `s'`, column `s` is `1` iff `s' = (i, b ⊕ x_i, z)` where `s = (i, b, z)`. -/
def oracle {n w : ℕ} (x : Fin n → Bool) : Matrix (QBasis n w) (QBasis n w) ℂ :=
  fun s' s => if s' = (s.1, xor s.2.1 (x s.1), s.2.2) then 1 else 0

/-- A quantum query algorithm making exactly `T` queries, with workspace dimension `w`.
It starts in the fixed basis state `|init⟩`, applies `U 0, O_x, U 1, O_x, …, O_x, U T`
(i.e. `U T · O_x · U (T-1) ⋯ O_x · U 0 |init⟩`, with `T` oracle calls), and then measures in the
computational basis, accepting (outputting `1`) iff the outcome `s` has `accept s = true`.
The unitaries, the initial state and the measurement do not depend on the input `x`, which is
accessed only through `oracle x`. Only `U 0, …, U T` are used. -/
structure QuantumAlgorithm (n w T : ℕ) where
  /-- The input-independent unitaries applied between queries (only `U 0, …, U T` are used). -/
  U : ℕ → Matrix.unitaryGroup (QBasis n w) ℂ
  /-- The initial basis state. -/
  init : QBasis n w
  /-- The accepting set of measurement outcomes. -/
  accept : QBasis n w → Bool

namespace QuantumAlgorithm

variable {n w T : ℕ}

/-- The state after `U t · O_x ⋯ O_x · U 0 |init⟩` (`t` oracle calls). -/
def stateAfter (A : QuantumAlgorithm n w T) (x : Fin n → Bool) : ℕ → (QBasis n w → ℂ)
  | 0 => Matrix.mulVec (A.U 0 : Matrix (QBasis n w) (QBasis n w) ℂ) (Pi.single A.init 1)
  | t + 1 =>
      Matrix.mulVec (A.U (t + 1) : Matrix (QBasis n w) (QBasis n w) ℂ)
        (Matrix.mulVec (oracle x) (A.stateAfter x t))

/-- The final state on input `x`, after exactly `T` oracle calls. -/
def finalState (A : QuantumAlgorithm n w T) (x : Fin n → Bool) : QBasis n w → ℂ :=
  A.stateAfter x T

/-- The probability that the final computational-basis measurement accepts on input `x`. -/
noncomputable def acceptProb (A : QuantumAlgorithm n w T) (x : Fin n → Bool) : ℝ :=
  ∑ s, if A.accept s then Complex.normSq (A.finalState x s) else 0

/-- `A` computes `f` with bounded error: on every input the output differs from `f x` with
probability at most `1/3`. -/
def Computes (A : QuantumAlgorithm n w T) (f : BoolFun n) : Prop :=
  ∀ x : Fin n → Bool,
    if f x then 1 - A.acceptProb x ≤ 1 / 3 else A.acceptProb x ≤ 1 / 3

end QuantumAlgorithm

/-- Bounded-error quantum query complexity `Q(f)`: the least `T` such that some quantum query
algorithm (with any finite workspace) making `T` queries to the standard oracle computes `f`
with error at most `1/3` on every input.
(For `n ≥ 1` the set is nonempty: `n` queries suffice to copy `x` into the workspace.) -/
noncomputable def Q {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {T : ℕ | ∃ (w : ℕ) (A : QuantumAlgorithm n w T), A.Computes f}

end QueryComplexity
