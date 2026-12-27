/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- The $y$-smooth prime-power prefix $\prod_{p \mid n,\, p \le y} p^{v_p(n)}$ of $n$
(equal to $1$ if $n \le 1$ or $y$ is smaller than the least prime factor of $n$). -/
def shiuSmoothPart (n y : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ y), p ^ n.factorization p

/-- The largest prime factor $p$ of $n$ such that $\prod_{q \mid n,\, q \le p} q^{v_q(n)} \le z$,
or $0$ if no prime factor of $n$ satisfies this bound (corresponding to $j = 0$). -/
def shiuSplitCutoff (z : ℝ) (n : ℕ) : ℕ :=
  Finset.max' (insert 0 (n.primeFactors.filter (fun p => shiuSmoothPart n p ≤ Nat.floor z)))
    (by simp)

/-- Shiu's prime-power prefix $a_n(z) := \prod_{i=1}^j p_i^{e_i}$, where $p_1 < \dots < p_r$ are
the distinct prime factors of $n = \prod_{i=1}^r p_i^{e_i}$ and $j \in \{0, \dots, r\}$ is maximal
such that $\prod_{i=1}^j p_i^{e_i} \le z$ (with $a_n(z) := 1$ when $j = 0$). -/
def shiuSplitA (z : ℝ) (n : ℕ) : ℕ :=
  shiuSmoothPart n (shiuSplitCutoff z n)

/-- Shiu's complementary prime-power suffix $b_n(z) := n / a_n(z) = \prod_{i=j+1}^r p_i^{e_i}$. -/
def shiuSplitB (z : ℝ) (n : ℕ) : ℕ :=
  n / shiuSplitA z n

/-- The exponential prime sum $E_f(z, q) := \exp\bigl(\sum_{p \le z,\, p \nmid q} \frac{f(p)}{p}\bigr)$
over primes $p \le z$ not dividing $q$. -/
def shiuEulerExp (f : ℕ → ℝ) (z : ℝ) (q : ℕ) : ℝ :=
  Real.exp (∑ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
    f p / (p : ℝ))

/-- Hypothesis bundle for a Shiu multiplicative function: $f : \mathbb{N} \to \mathbb{R}$ is
nonnegative, multiplicative ($f(1) = 1$, $f(mn) = f(m)f(n)$ for $\gcd(m, n) = 1$), satisfies
$0 \le f(p) \le 3$ for all primes $p$ (with $0 \le f(p)$ given by `nonneg`), and satisfies
$f(p^\ell) = 1$ for all primes $p$ and all $\ell \ge 2$. -/
structure IsShiuMult (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n : ℕ, 0 ≤ f n
  map_one : f 1 = 1
  map_mul_of_coprime : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n
  prime_le_three : ∀ {p : ℕ}, Nat.Prime p → f p ≤ 3
  prime_pow_eq_one : ∀ {p ℓ : ℕ}, Nat.Prime p → 2 ≤ ℓ → f (p ^ ℓ) = 1

end Cl3SecondMoment
end
