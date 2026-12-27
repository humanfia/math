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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- Number of distinct prime divisors $\omega(m) := \sum_{p \mid m} 1$, with $\omega(0) = 0$. -/
def smallOmega (m : ℕ) : ℕ :=
  m.primeFactors.card

/-- Number of prime divisors with multiplicity $\Omega(m) := \sum_{p \mid m} v_p(m)$. -/
def bigOmega (m : ℕ) : ℕ :=
  m.primeFactorsList.length

/-- Number of positive divisors $\tau(m) := \sum_{d \mid m} 1$. -/
def tau (m : ℕ) : ℕ :=
  m.divisors.card

/-- The $k$-fold divisor function $\tau_k(m) := \#\{(d_1, \dots, d_k) \in \mathbb{Z}_{\ge 1}^k : d_1 \cdots d_k = m\}$
for $k \ge 1$, with $\tau_0(1) = 1$ and $\tau_0(m) = 0$ for $m \ne 1$. -/
def tauK : ℕ → ℕ → ℕ
  | 0, m => if m = 1 then 1 else 0
  | k + 1, m => ∑ d ∈ m.divisors, tauK k (m / d)

/-- Radical $\mathrm{rad}(m) := \prod_{p \mid m} p$, with $\mathrm{rad}(1) = 1$. -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- Largest prime factor $P^+(m) := \max(\{1\} \cup \{p : p \mid m\})$, with $P^+(1) = 1$. -/
def maxPrimeFac (m : ℕ) : ℕ :=
  Finset.max' (insert 1 m.primeFactors) (by simp)

/-- Smallest prime factor $P^-(m) := \min\{p : p \mid m\} \in \mathbb{N} \cup \{+\infty\}$,
with $P^-(1) = +\infty$. -/
def minPrimeFac (m : ℕ) : WithTop ℕ :=
  if m = 1 then ⊤ else (m.minFac : WithTop ℕ)

/-- Median of three elements in a linearly ordered type. -/
def median3 {α : Type*} [LinearOrder α] (x y z : α) : α :=
  max (min x y) (min (max x y) z)

/-- Predicate for primitive integer vectors
$\mathbb{Z}^d_{\mathrm{prim}} := \{x \in \mathbb{Z}^d \setminus \{0\} : \gcd(|x_1|, \dots, |x_d|) = 1\}$. -/
def IsPrimVec {d : ℕ} (x : Fin d → ℤ) : Prop :=
  Finset.gcd Finset.univ (fun i => (x i).natAbs) = 1

end Cl3SecondMoment
end
