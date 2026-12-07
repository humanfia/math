import Mathlib

/-!
# Metric Markov cotype two of `ℓ₁`: definitions

We formalise the definitions needed to state the main result (Theorem 1.2) of
OpenAI, `Metric Markov Cotype Two of ℓ₁` (October 5, 2026), namely that the real
Banach space `ℓ₁` has metric Markov cotype two in the sense of Mendel--Naor
(Definition 1.1 of the paper = [Mendel--Naor 2013, Definition 1.2]) with constant
`C = 12 √21`, i.e. `C² = 3024`.

Conventions of the paper (Section 1):
* `[n] = {1, …, n}`; we use `Fin n` instead.
* A *stochastic matrix* `A = (a_ij)` has nonnegative entries and row sums equal to one
  (Mathlib: `Matrix.rowStochastic`).
* A *probability vector* `π` has nonnegative entries summing to one
  (Mathlib: `stdSimplex`). Zero coordinates of `π` are allowed.
* `A` is *reversible* with respect to `π` if `π_i a_ij = π_j a_ji` for all `i, j`.
-/

set_option autoImplicit false

namespace MetricMarkovCotype

open Matrix Finset

/-- The real Banach space
`ℓ₁ = {x = (x(k))_k : ∑_k |x(k)| < ∞}`, `‖x‖₁ = ∑_k |x(k)|` (paper, Section 1),
realised as Mathlib's `lp` space with exponent `1` over the index set `ℕ`.
Its metric is `dist x y = ‖x - y‖₁`. -/
abbrev L1 : Type := lp (fun _ : ℕ => ℝ) 1

/-- Detailed balance (paper, Section 1): the matrix `A` is *reversible* with respect to
the vector `π` if `π_i a_ij = π_j a_ji` for all `i, j`. -/
def IsReversible {n : Type*} (π : n → ℝ) (A : Matrix n n ℝ) : Prop :=
  ∀ i j, π i * A i j = π j * A j i

/-- The Cesàro average `(1/t) ∑_{s=1}^{t} A^s` appearing on the right-hand side of
the metric Markov cotype inequality (paper, equation (1.1)). -/
noncomputable def cesaroAverage {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℕ) : Matrix n n ℝ :=
  (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, A ^ s

/-- The metric Markov cotype two inequality (paper, equation (1.1)) with constant `C`,
time `t`, probability vector `π`, matrix `A`, data points `x` and modified points `y`:
```
∑_i π_i d(x_i, y_i)² + t ∑_{i,j} π_i a_ij d(y_i, y_j)²
  ≤ C² ∑_{i,j} π_i ((1/t) ∑_{s=1}^t A^s)_ij d(x_i, x_j)².
```
-/
def CotypeInequality {X : Type*} [PseudoMetricSpace X] {n : ℕ} (C : ℝ) (t : ℕ)
    (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → X) : Prop :=
  ∑ i, π i * dist (x i) (y i) ^ 2
      + (t : ℝ) * ∑ i, ∑ j, π i * A i j * dist (y i) (y j) ^ 2
    ≤ C ^ 2 * ∑ i, ∑ j, π i * cesaroAverage A t i j * dist (x i) (x j) ^ 2

/-- Definition 1.1 of the paper (Mendel--Naor, [MN13, Definition 1.2]).
A metric space `(X, d)` has *metric Markov cotype two with constant `C`* if, for every
`n, t ∈ ℕ = {1, 2, …}`, every probability vector `π` on `[n]`, every stochastic matrix `A`
reversible with respect to `π`, and every `x_1, …, x_n ∈ X`, there exist
`y_1, …, y_n ∈ X` satisfying the inequality (1.1) (`CotypeInequality`).

(`n = 0` is harmless: there is no probability vector on `Fin 0`.) -/
def HasMetricMarkovCotypeTwo (X : Type*) [PseudoMetricSpace X] (C : ℝ) : Prop :=
  ∀ (n t : ℕ), 1 ≤ t →
    ∀ π ∈ stdSimplex ℝ (Fin n),
    ∀ A ∈ rowStochastic ℝ (Fin n),
    IsReversible π A →
    ∀ x : Fin n → X, ∃ y : Fin n → X, CotypeInequality C t π A x y

end MetricMarkovCotype
